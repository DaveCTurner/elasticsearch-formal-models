# M3.4: reading of the Java for the blob-free SIP machine

Pinned commit `305a80f1d289cbe341f93bd2719ffbc873b6b5ce` (README.md header). Line numbers are at that commit.
`SS` = `snapshots/SnapshotsService.java`, `SSU` = `snapshots/SnapshotsServiceUtils.java`, `SIP` =
`cluster/SnapshotsInProgress.java`, `SDIP` = `cluster/SnapshotDeletionsInProgress.java`, `SDSB` =
`snapshots/SnapshotDeletionStartBatcher.java`, `BSR` = `repositories/blobstore/BlobStoreRepository.java`,
`CLEAN` = `action/admin/cluster/repositories/cleanup/TransportCleanupRepositoryAction.java`, `RS` =
`snapshots/RestoreService.java`. MS = master-service task: it runs `execute(currentState)` atomically, and its
`clusterStateProcessed` callback runs afterwards, with other tasks possibly in between.

## 1. Shard statuses and the queueing rule

- `ShardState` (SIP 628-660): `INIT`, `SUCCESS`, `FAILED`, `ABORTED`, `MISSING`, `WAITING`, `QUEUED`,
  `PAUSED_FOR_NODE_REMOVAL`. `ShardSnapshotStatus.isActive()` (SIP 851) is true for `INIT`, `ABORTED`, `WAITING` and
  `PAUSED_FOR_NODE_REMOVAL`: "may write to the repository, or about to". `QUEUED` is not active.
  `UNASSIGNED_QUEUED` (SIP 741) has no node and a `null` generation.
- `WAITING` is a shard whose primary is initializing or relocating (SSU `initShardSnapshotStatus` 1081-1160), `INIT`
  one whose primary is started. Both are active. The happy path takes only `INIT`.
- Creation (MS, `SnapshotTaskExecutor.createSnapshot`, SS 2119-2318, calls `SSU.shards` 999-1060). Per shard of the new
  snapshot: if `deletionsInProgress.hasExecutingDeletion` (a `STARTED` delete, SDIP 151) is true, or some entry of the
  repository has this shard active (`InFlightShardSnapshotStates.isActive`, InFlight 115), the status is `QUEUED`.
  Otherwise it is `initShardSnapshotStatus(generation, ...)`, with `generation` = the latest `SUCCESS` generation of
  that shard among the entries (`generationForShard`, InFlight 130-137, entries iterated in order, later overwrite
  earlier), else the generation of the repository data (`NEW_SHARD_GEN` for a new index). The entry is appended
  (`withAddedEntry`, SIP 177), so the list is in start order.
- Hand-over (MS, `SnapshotShardsUpdateContext`, SS 1496-1900). A `ShardSnapshotUpdate` (the data node's report) is
  applied to the entry it names (`applyShardSnapshotUpdate`, SS 1750ff), then falls through to the entries after it, in
  order. The first later entry whose status for that shard is `QUEUED` is started
  (`tryStartNextTaskAfterSnapshotUpdated` 1842, `startShardSnapshot` 1872), with the generation of the update
  (`updatedState.generation()`, the reported one for a success), and the update is removed from the iteration
  (`startShardOperation` 1732, `updatesIterator.remove()`), so no later entry is started. The status update and the
  hand-over are one task. A completed entry is skipped (`applyUpdatesToEntry` 1633). Entries before the updated one are
  untouched.
- Finalized entries rewrite earlier entries: `stateWithoutSnapshot` (SSU 695-810), run inside the cluster-state update
  of the commit (item 6), removes the entry and, for every **earlier** entry whose status for a shard of the removed
  one is `SUCCESS` with a different generation, replaces that generation by the removed entry's
  (`maybeAddUpdatedAssignment` 844). Reason (SSU 686-693): a later snapshot Y may finalize before X, but its shard
  generation blob includes X. Later entries are untouched.
- Entries have no stored invariant on the order of shard statuses; the invariants are assertions
  (`InFlightShardSnapshotStates.addStateInformation` 63-77: "Can't have a successful operation queued after an
  in-progress operation"). The shape per shard, in start order, is `SUCCESS* INIT? QUEUED*`, except that
  during an executing delete it is `SUCCESS* QUEUED*` (item 3).

## 2. Deletion states and when a delete starts

- `SnapshotDeletionsInProgress.State` (SDIP 358-391) has **two** states, `WAITING` and `STARTED`. There is no
  `META_DATA` state. The contract's `META_DATA` does not exist at this commit.
- A delete request is a task of `SDSB.Executor.execute` (SDSB 516-660). After resolving the target ids
  (`resolveSnapshotIdsAndItemCompletionHandlers` 301-476), refusing a name that is not found, a snapshot being cloned
  or restored (item 7), and checking `ensureNotReadOnly` and `ensureNoCleanupInProgress` (item 5), it:
  1. aborts target snapshots that are in progress (`abortRunningSnapshots` 661, not in the happy path);
  2. if a `STARTED` delete already covers all targets, does nothing (a deliberate no-op);
  3. else, if a `WAITING` delete exists, adds the targets to it (`withAddedSnapshots`, the first `WAITING` entry,
     whatever the other entries are);
  4. else creates a new entry, `STARTED` iff **no entry of the repository `isWritingToRepository` and no delete is
     executing**, otherwise `WAITING`.
- `isWritingToRepository(entry)` (SSU 266-278): the entry is completed (it is finalizing on the master) or has an
  active shard.
- A delete in `WAITING` starts in `startReadyDeletions` (SSU 635-690), which `stateWithoutSnapshot` (end of a snapshot)
  and `RemoveSnapshotDeletionAndContinueTask.execute` (end of a delete) call. It looks at the **first** delete entry
  of the repository only; if that is `WAITING` and no entry `isWritingToRepository`, it becomes `STARTED`. So a
  `WAITING` entry is first only when no `STARTED` entry exists, and in practice the list per repository is `[]`,
  `[STARTED]`, `[WAITING]` or `[STARTED, WAITING]`: new `STARTED` entries are made only when none is `WAITING` (step 3
  merges) and none is executing.
- A delete runs in the repository-data write slot (item 4). `STARTED` in the cluster state does not by itself run
  anything: the slot picks it up.
- A delete that finishes (`RemoveSnapshotDeletionAndContinueTask`, SS 1115-1330) removes its entry
  (`withRemovedEntry`), removes the deleted ids from the other delete entries (`deletionsWithoutSnapshots` SSU 874,
  entries with no ids left stay), starts queued shard snapshots (`updatedSnapshotsInProgress` 1202-1318), then calls
  `startReadyDeletions`. A delete whose id set is empty (all ids deleted by an earlier delete) skips the repository and
  goes straight to this task (SS 997-1008).

## 3. A snapshot created while a delete exists

Only a `STARTED` (executing) delete delays shard work: `readyToExecute = hasExecutingDeletion == false` (SSU 1012).
**A `WAITING` delete does not.** A snapshot created while a delete is `WAITING` starts its shards at once (it is then
`isWritingToRepository`, so the `WAITING` delete keeps waiting until the snapshot is done). The contract's SIP-G3
("a snapshot that arrives while a delete exists does no shard work until the delete has run") is true only for a delete
that has started.

When an executing delete finishes, `updatedSnapshotsInProgress` (SS 1202-1318) walks the entries in order and, for
every `QUEUED` shard whose key is not yet reassigned in this pass, recomputes the status with `SSU.shards` against the
**new** repository data (so the generation is the new repository generation for that shard), starts it, and records
the key as reassigned (`markShardReassigned`): the first queued entry per shard starts, the others stay queued.
Because no entry has an active shard while a delete is executing, no `INIT` exists, and no `SUCCESS` either (shards
are `QUEUED` from creation), so the generation is the new repository one.

## 4. The repository-data write slot

`repositoriesRunningRepositoryDataWriteTasks` (SS 2766-2815) is a master-local set, one slot per repository, that
serialises finalizations and deletes. `ensureRepositoryDataWriteTaskRunning` takes the slot if free;
`runNextRepositoryDataWriteTask` (2783-2815) picks the next task from the current cluster state: first a `STARTED`
delete, otherwise the first completed snapshot entry (`state().completed()`), otherwise it frees the slot
(`endRepositoryDataWriteTask`). A finalization or delete calls `runNext` when it is done. Triggers for `ensure...` are
callbacks after a cluster-state task: creation of a completed entry (SS 2304), a shard update that completes an entry
(`handleShardSnapshotUpdateCompletion` 1933), a delete that became `STARTED` (`SDSB.BatchCompletionHandler.run`).
Because `ensure` and `runNext` read the cluster state when they run, and not when the trigger fired, the model lets
the pick happen at any later time.

The pick for a finalization is `beginFinalizeSnapshot` (2840) then `finalizeSnapshotEntry` and
`SnapshotFinalization.doRun` (2339-2600), on the SNAPSHOT pool; for a delete `beginDeleteSnapshots` (2868) then
`deleteSnapshotsFromRepository` (989-1075). The expected generation is `repositoryData.getGenId()` of the
repository data in hand (the safe generation), not the entry's `repositoryStateId` (that field is read only by an
assertion, SS 2878).

## 5. Repository cleanup

`CLEAN.cleanupRepo` (156-300): an MS task that **throws** (the request fails, no state change) if a cleanup is
already in progress, if **any** snapshot deletion exists (`hasDeletionsInProgress`, whatever its state), or if **any**
snapshot entry exists (`snapshots.isEmpty() == false`; this is cluster wide and includes a completed entry whose
finalization is running). It does not look at the write slot. Otherwise it adds the cleanup entry
(`RepositoryCleanupInProgress`, with the repository generation read before the task) and, after publication, runs
`blobStoreRepository.cleanup(repositoryStateId, ...)`. When that ends, a second task removes the entry. Meanwhile
`SSU.ensureNoCleanupInProgress` (SSU 104-124) makes a snapshot creation (SS 2136) and a delete request (SDSB 569)
fail. Cleanup is therefore rejected, not queued, and so are snapshots and deletes during a cleanup. A master failover
removes a leftover entry (CLEAN 98-120, not modelled). Cleanup writes a root generation through `writeIndexGen` only
when there is something to clean (BSR `runCleanup` 1274-1293).

## 6. The commit and the re-basing of `repositoryStateId`

`BSR.writeIndexGen` (3025-3290) has three steps: set the pending generation (a task), write `index-<gen>` (SNAPSHOT
pool), and "update CS to reflect new repository generation" (a task, 3221-3283). The last task applies the caller's
`stateFilter` and then `updateRepositoryGenerationsIfNecessary(state, oldGen, newGen)` (3388-3425), which sets
`repositoryStateId := newGen` on every snapshot entry and every delete entry of the repository whose id is `oldGen`.
So the contract is right that the expected generation of every queued operation is re-based at each commit, and it
happens in the same task as the safe-generation update.

- Finalize: `stateFilter` = `FinalizeSnapshotContext.updatedClusterState` (`FinalizeSnapshotContext` 111-130), which is
  `stateWithoutSnapshot` plus `startReadyDeletions`. So the snapshot entry is removed, earlier entries are rewritten,
  a ready delete is started and the ids are re-based **in the one task that commits the generation**.
- Delete: `stateFilter` is the identity (BSR 1589): the commit task only sets the safe generation and re-bases.
  The delete's own entry is removed later by a **separate** task (`removeSnapshotDeletionFromClusterState`, SS 1077),
  submitted from the `deleteSnapshots` response (`doneFuture`), before the blob removals run.
- Cleanup writes the root with the same function (BSR 1589); with no entries or deletes there is nothing to re-base.

## 7. Restore and delete

- Delete versus restore: `SDSB.checkConcurrentClonesAndRestores` (441-471) fails a delete item whose completed
  snapshot ids include a snapshot that has a `RestoreInProgress` entry in this repository (`activeRestoreSources`,
  SDSB 304-310), a snapshot being cloned, or a snapshot protected by `restoreSourceProtection`. It runs in the
  delete MS task against the current state. Snapshots that are only in progress are not checked.
- Restore versus delete: `RestoreService.RestoreSnapshotTask`'s `ensureSnapshotNotDeleted` (RS 2712-2723, called at
  2452 in `execute`) throws if **any** delete entry (`WAITING` or `STARTED`) of the project contains the snapshot id.
  The restore entry is added by the same task (RS 2648).
- Both checks are in MS tasks that read the same cluster state, so they are serialised: at most one of the two can
  succeed for a snapshot. The restore entry is removed when the restore completes (`RestoreInProgress`, not modelled).
  Several restores of one snapshot can exist, since `RestoreInProgress` has one entry per restore uuid.

## 8. Finalization done: `onResponse` or `onDone`

`FinalizeSnapshotContext` (FinalizeSnapshotContext 36-200) has two callbacks. `onResponse(newRepositoryData)` runs
after the commit task (BSR 2128, `l.onResponse(...)` before `cleanupOldMetadata`); in `SnapshotFinalization` it runs
the master's response code: complete the snapshot listeners hold, `runNextRepositoryDataWriteTask` (SS 2538). `onDone` runs after `cleanupOldMetadata` (BSR 2276-2280), and the master passes it as the last argument
(SS 2571): it only completes the user's listeners with the `SnapshotInfo` (the `wait_for_completion` answer). So
"finalization done" for scheduling is `onResponse`, the cleanup tail is not awaited by the next write task, and the
snapshot entry is removed even earlier, in the commit task. SIP-G10 is right.

## Differences from the contract

1. `META_DATA` does not exist (`SDIP.State` has `WAITING` and `STARTED`).
2. SIP-G3, second sentence: only an **executing** delete queues new snapshots; a `WAITING` delete does not.
3. A delete is never "rejected while another runs": it is merged into the `WAITING` entry, or made `WAITING` behind a
   `STARTED` one. It is `STARTED` at once only when nothing at all is writing to the repository.
4. Repository cleanup is rejected, not queued, and rejects creation and deletes while it runs. It checks "no snapshot
   entry at all, no delete entry at all", not "nothing writing". It does not check the write slot.
5. The expected generation of a finalize or delete is the repository data's generation when the write task begins; the
   entry's `repositoryStateId` is re-based (BSR 3388) but read only by an assertion. Both are the safe generation.
6. The contract lists the delete's removal task as part of "delete_done"; the Java has the commit task and the removal
   task as two master tasks. The model merges them (see `Snapshots_In_Progress.thy`).
7. SIP-G5's "the expected generation of every queued operation is re-based" is implemented by the repository (BSR), in
   the commit task, writing into SIP's entries. The model gives it to SIP's commit steps.
8. A snapshot may be created with no shard at all (all indices missing and `partial`, or no index); it is completed on
   creation and is finalized without any shard work. This matters for SIP-G3: a completed entry may appear while a
   delete is executing, and the next write task still picks the delete first (SS 2793-2808).
