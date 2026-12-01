# M11.1 Java notes: what a newly elected master does

Read at the pinned commit `0fe71f7576f302c7f66259efcbbf91cc71c7f7f0` (`/Users/davidturner/src/elasticsearch-main`, branch `main`).
Files: `SnapshotsService.java`, `SnapshotExternalChangesBatcher.java`, `TransportCleanupRepositoryAction.java`,
`BlobStoreRepository.java` (`updateState`), `RepositoryData.addSnapshot`.

## applyClusterState on the new master (`SnapshotsService.java:1347-1385`)

- `event.localNodeIsNewMaster()` only submits two things: `externalChangesBatcher.processExternalChanges(true, ...)` (one cluster-state task,
  `SnapshotExternalChangesBatcher.Executor`) and `UpdateNodeIdsForRemovalTask`. Nothing is re-run directly.
- The batcher task (a) fails shards on removed nodes (`processWaitingShardsAndRemovedNodes`), (b) **removes a clone entry that has no shard
  statuses and is not initializing on this node** ("removing not yet started clone operation"), (c) starts ready deletions (BwC path only).
  After the task, `clusterStateProcessed` calls `ensureRepositoryDataWriteTaskRunning` for every repository with a completed entry or a STARTED
  deletion and `clonesStarter.startClones` for clones.
- On a node that is not master, `failAllListenersOnMasterFailOver(NotMasterException)` fails the local listeners only. **In-flight repository
  writes are not forgotten** (`SnapshotsService.java:2985-2995`): the set `repositoriesRunningRepositoryDataWriteTasks` keeps its entry until the
  write ends or fails on its own with `NotMasterException`/`FailedToCommitClusterStateException`, which releases only that repository.

## What is re-run, per kind of entry

- **Finalization, entry state SUCCESS/FAILED (`completed()`)**: `runNextRepositoryDataWriteTask` (`SnapshotsService.java:2775-2807`) looks at the
  cluster state: a STARTED deletion first (`beginDeleteSnapshots`), else the first `completed()` entry (`beginFinalizeSnapshot`), else it ends the
  slot. It re-reads the repository data (`getSafeRepositoryData`: the cached data is used only if its generation equals both the register's
  generation and pending generation, else `null` and it is loaded), then runs the whole finalization again from the entry. The finalization
  reads the entry's shard generations from the cluster state, so it needs nothing from the old master.
- **Failed finalization on the old master** (`handleFinalizationFailure`, 2651-2668): for `NotMasterException`/`FailedToCommitClusterStateException`
  the entry is NOT removed (the next master ends the snapshot again); any other failure removes it (`removeFailedSnapshotFromClusterState`).
- **Delete entry STARTED**: `beginDeleteSnapshots` with the entry's `repositoryStateId` as the expected generation. When the data must be loaded it
  asserts `loadedRepositoryData.getGenId() == expectedRepoGen` ("repository generation should not change as long as a ready delete is found"). A
  WAITING deletion is started by `startReadyDeletions` when its predecessors end.
- **Cleanup entry**: `TransportCleanupRepositoryAction.addClusterStateApplier` (`:101-124`): on `localNodeIsNewMaster` with a cleanup entry present it
  submits a task that **removes the cleanup entry** (`removeInProgressCleanup`). The cleanup is not resumed.
- **Clone**: see (b) above. A clone entry with shard statuses is continued by `clonesStarter.startClones`.
- **Shard snapshots on data nodes** carry on and report to the master of the day (the report is a cluster-state task).

## Idempotence

- `RepositoryData.addSnapshot` (`RepositoryData.java:358-363`): an id already in the data returns the data unchanged. The comment names this case
  (an old blocked master finalizing concurrently with the new one). Everything else the finalization writes (`snap-`/`meta-` blobs, the index
  metadata blobs, shard generation blobs) is written again: `snap-<uuid>.dat`, `meta-<uuid>.dat` with `failIfAlreadyExists=false` (A9).
- Not idempotent: a delete re-run rewrites shard generations under fresh UUIDs and removes blobs by its list; the entry's data is the data of the
  generation it read, so a second run after a first run that published reads the new data (the assertion above fires, in tests only).

## The repository object's local state (`BlobStoreRepository.updateState`, 797-833)

`latestKnownRepoGen` and `bestEffortConsistency` are node-local. On a fresh node `uncleanStart = pending > EMPTY_REPO_GEN` (line 606) and clears when
`generation == pendingGeneration`; while set, the generation is taken from the listing and from the entries' `repositoryStateId` (a hint), not from the
register alone. That is JAVA-6 (the resolution): the model assumes it fixed (`root_resolve_adopt`; a write needs `pending = generation`).

## What the model takes from this

1. The master-local state that a new master lacks is exactly: the write slot (`repositoriesRunningRepositoryDataWriteTasks`, the model's
   `write_task`), the finalize and delete positions, the root protocol's write in flight, the master's own clone writes (`Clone_write_*`), and the
   repository object's view. Entries, deletions and the register are cluster state and stay.
2. A same-node re-election (ABA) keeps the slot and the in-flight write: the operation just continues. That is the model's ordinary step (JAVA-11).
3. A different node starts with an empty slot set and re-runs the entries by the same rules as a fresh operation (`begin_finalize_snapshot`,
   `begin_delete_snapshots`); the old master's in-flight operation, if any, is a zombie (blob writes only).
4. The cleanup entry is removed by the new master. The model's `Cleanup_done` with the safe generation is a local master step that removes the
   entry without changing the safe generation, which covers it (over-approximation: any time, not at the takeover).
5. Open Java questions: none that threatens safety found. The assertion in `beginDeleteSnapshots` is the Java's own statement of the fence for
   JAVA-11; the model has no counterpart because a delete reads at its entry's expected generation.

## Re-verification: takeover with a finalize in flight and an earlier entry (Java at 305a80f; `snapshots/` and `RepositoryData.java` unchanged since)

Read in `SnapshotsService.java`, `SnapshotsServiceUtils.java`, `RepositoryData.java`:

- `SnapshotsService.runNextRepositoryDataWriteTask` (2783-2820): after the deletion check, the loop `for (entry : SnapshotsInProgress.get(clusterState).forRepo(...))`
  finalizes the FIRST entry in list order with `entry.state().completed()` (2810-2815).
- `finalizeSnapshotEntry` (about 2384): `UpdatedShardGenerations updatedShardGenerations = SnapshotsServiceUtils.buildGenerations(entry, metadata)`
  (`SnapshotsServiceUtils.java:284-310`) is built from the finalized entry's OWN `shardSnapshotStatusByRepoShardId` only.
- `RepositoryData.addSnapshot` (358-399): returns `this` when the id is present (366-371); otherwise the new data has
  `ShardGenerations.builder().putAll(this.shardGenerations).update(updatedShardGenerations).build()` (about 396), so each shard of the finalized
  snapshot is overwritten by that snapshot's generation, whatever generation `this` holds.
- The equivalent of the model's `rewrite_generations` is `SnapshotsServiceUtils.stateWithoutSnapshot` (693-810), run only by the cluster-state update
  after the root write (`clusterStateProcessed` / `removeFailedSnapshotFromClusterState`, `SnapshotsService.java` about 2685-2745): for the entries
  BEFORE the removed one (`for (int i = 0; i < indexOfEntry; i++)`, 716-) every shard that is SUCCESS in the removed entry replaces the previous
  entry's status (`maybeAddUpdatedAssignment`, 748-753, 786-795). It exists only in that cluster-state update.

CONFIRMED. Sequence: entries E0 < E, E0 has SUCCESS s0 at a shard, E has SUCCESS u at it (built on s0). E completes first and is finalized; its root
write (data now holds u) lands, then the master is lost before `stateWithoutSnapshot` is published. The new master's cluster state has E0 (s0) and E (u).
E0 completes; the new master picks the first completed entry E0 (it precedes E), loads the data (E listed, shard generation u), and finalizes E0
with `buildGenerations(E0)` = s0: `addSnapshot` sets the shard to s0, the generation u becomes obsolete (cleanup list), and E's re-finalization is a no-op
(`addSnapshot` returns `this`). No guard prevents it (the generations of E0 were never rewritten). Model: guard A21 on `master_takeover`.
