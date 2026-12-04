# M0: reading of the Java

Pinned commit `305a80f1d289cbe341f93bd2719ffbc873b6b5ce` (see README.md header). All line numbers
are at that commit. Unless stated, files are under
`server/src/main/java/org/elasticsearch/` and `BlobStoreRepository` means
`repositories/blobstore/BlobStoreRepository.java`. The snapshot, repositories, cluster, common/blobstore
and index/snapshots directories are identical in HEAD and the working tree.

Blob-write vocabulary used below: `writeMetadataBlob(purpose, name, failIfAlreadyExists, atomic, writer)`
(`common/blobstore/BlobContainer.java:140`). Every format-class write
(`ChecksumBlobStoreFormat.write`, `repositories/blobstore/ChecksumBlobStoreFormat.java:356-366`) uses
`failIfAlreadyExists=false, atomic=false`. `writeAtomic` (BlobStoreRepository 3506-3514) passes
`atomic=true` and a caller-chosen `failIfAlreadyExists`. Data blobs use `writeBlob(..., false)` (4445).

Thread names: SNAPSHOT = snapshot thread pool. MS = master-service task (`submitUnbatchedTask`,
atomic `execute(currentState)`, then `clusterStateProcessed` as a callback after publication).

## 1. `snapshotShard` (data node)

`snapshotShard` (3518-3522) only enqueues the context on `ShardSnapshotTaskRunner`. The work is
`doSnapshotShard` (3546-3836), run on SNAPSHOT. Caller: `SnapshotShardsService` (668-675), result
listener 571-640.

Ordered effects (the container is `indices/<index id>/<shard id>/`, written `shard/`):

1. 3547-3552: metrics, readonly check (fails with `RepositoryException`, no blob effect).
2. 3563-3570: `generation = snapshotStatus.generation()`, supplied by the master in the cluster-state
   `ShardSnapshotStatus`. If `null` (legacy/unknown): LIST `shard/` by prefix `index-` (3567).
   Otherwise no list: the blob set is just `{index-<generation>}` (3572).
3. 3577-3583 -> `buildBlobStoreIndexShardSnapshots` (4250-4358): if generation is `_new`
   (`NEW_SHARD_GEN`) the history is empty and nothing is read. Otherwise READ
   `shard/index-<generation>` (4262-4266). Outcomes: success, `NoSuchFileException`, `IOException`.
   On `NoSuchFileException` there is a recovery path (4267-4350): READ the root generation
   (`latestIndexBlobId()`, which LISTs root `index-` blobs, then `getRepositoryData`), and if the shard
   generation named there equals `generation`, LIST `shard/` for `snap-` blobs and READ each to rebuild
   the history. Logged as an error and an assertion failure in tests.
4. 3585-3590: abort if `snapshots` already holds a snapshot with the same *name* (local check).
5. 3591-3659: local diff of the commit's files against the history (deduplication by name, size,
   checksum, `findPhysicalIndexFile`, 3622). New files get a fresh blob name
   `__<UUID>` (uploaded) or `v__<UUID>` (virtual, content in the metadata, never written; 3643). Local,
   no shared effect.
6. 3670-3676: status moves to STARTED (local).
7. 3687-3716 (shard generations in use): `indexGeneration = ShardGeneration.newGeneration()` (3690,
   a random UUID, picked by the data node, not the master). WRITE `shard/index-<indexGeneration>`
   (`INDEX_SHARD_SNAPSHOTS_FORMAT.write`, 3697, `failIfAlreadyExists=false, atomic=false`) containing
   history plus this snapshot. **This is written before any data blob is uploaded.** Failure -> 
   `IndexShardSnapshotFailedException`, the shard snapshot fails.
8. 3835 `snapshotFiles` (3876-3887) -> per-file tasks on SNAPSHOT, concurrent, each `snapshotFile`
   (4399-4468): for each part, WRITE `shard/__<UUID>[.partN]` with `writeBlob(..., false)` (4445), then
   verify (4465). Skipped if there are no new uploaded files (3829-3832). Outcomes per file: success,
   exception, abort (`AbortedSnapshotException`, `PausedSnapshotException` thrown by `ensureNotAborted`
   3858-3871 / `checkAborted`). First failure fails the group (`fileQueueListener`).
9. 3775-3817 `allFilesUploadedListener.onResponse`, on whichever SNAPSHOT thread finished the last
   file: `moveToFinalize` (3777), then WRITE `shard/snap-<snapshot UUID>.dat` (`INDEX_SHARD_SNAPSHOT_FORMAT.write`,
   3799, `failIfAlreadyExists=false, atomic=false`). From this point `fileToCleanUp` is cleared (3796) so
   no cleanup of data blobs on later failure. Then `afterWriteSnapBlob.run()` (3809): a no-op with shard
   generations (3733), otherwise the legacy `index-<N>` write and delete (not modelled).
10. 3811-3817: `moveToDone`, then `context.onResponse(ShardSnapshotResult(indexGeneration, size, segmentCount))`.
    Report to the master happens in `SnapshotShardsService.notifySuccessfulSnapshotShard` (836-848):
    `ShardSnapshotStatus.success(localNodeId, result)` sent as `UpdateIndexShardSnapshotStatusRequest`
    (a transport request to the master, then a master-service task, outside `snapshotShard`).
11. Failure of any of 3-9 (3775 `e ->` handler, 3819-3833; and the outer catch 3836-3838): on a failure
    in the file-upload phase the handler DELETEs the data blobs this shard snapshot chose to upload
    (`deleteBlobsIgnoringIfNotExists`, 3821, only blobs in `fileToCleanUp`, i.e. fresh `__` names it
    just created), ignoring failure of the delete, then `context.onFailure`. The new `index-<uuid>` of
    step 7 is **not** deleted (an orphan). A failure reaches the master as
    `notifyUnsuccessfulSnapshotShard` (`SnapshotShardsService` 849-870) carrying
    `snapshotStatus.generation()`, which is the generation the master gave in step 2 (the old one),
    because `moveToDone` is what installs the new generation in the status.

Atomicity: steps 2, 3, 7, each upload, 9 are separate effects on SNAPSHOT pool tasks; the file uploads
run concurrently and in any order. There is no master-service task inside `snapshotShard`.

Chosen generation: random UUID by the data node at 3690. The master learns it only from the success
report (step 10), then records it in the `SnapshotsInProgress` shard status.

### Differences from the plan

- DESIGN.md section 7 lists the order: read generation blob, diff, write data blobs, write shard
  `snap-`, write shard `index-<gen>`. The Java writes the shard `index-<newgen>` blob **first** (step
  7, line 3697), before any data blob, and the shard `snap-` last (3799). The comment at 3686-3689 says
  why: the blob is simply not referenced if anything fails. The model must follow the Java order. The
  invariant "a shard generation blob only lists data blobs that exist" then holds only for *referenced*
  generations, not for every generation blob in the store. Section 7's property must be stated that
  way.
- DESIGN.md section 7 starts with "read the current shard generation blob". In the Java a null
  generation means a LIST instead of a READ; `_new` means no read at all (step 2/3). First snapshot of
  a shard is the `_new` case.
- The new shard generation is chosen by the data node (3690), not allocated through the cluster state.
  Fine for the plan, but the master has no claim step: uniqueness is by UUID freshness only.
- Data-blob uploads and their failure cleanup (step 11) are not in section 7. The cleanup deletes only
  freshly named blobs, so it should not hurt integrity, but it is a DELETE effect inside
  `snapshotShard`. Deduplicated (reused) blobs are never deleted there.
- Data blobs are written with `failIfAlreadyExists=false` and not atomically (4445): JAVA-4 stands.
  The shard `snap-<uuid>.dat` is not atomic either.
- A shard snapshot with the same snapshot *name* in the history fails (3585). The plan keys by
  `snapshot_id`; names are not modelled yet.
- The recovery path in step 3 (rebuilding a missing shard generation blob from `snap-` blobs) is a
  repair of an unreachable state in the plan. Not modelled.

## 2. `finalizeSnapshot` (master, SNAPSHOT thread)

`finalizeSnapshot` (1942-2133). Asserted on SNAPSHOT (1943). Called from `SnapshotsService`; the context
carries `repositoryStateId` (the root generation the master believes is current), the updated shard
generations, the `SnapshotInfo`, and `updatedClusterState` (the state filter for the last step).

Ordered effects:

1. 1974: `getRepositoryData(executor, listener)` (2557): see item 4. Result is the *existing*
   `RepositoryData`, normally the cached copy for `latestKnownRepoGen`. Local when cached, otherwise
   a READ of the root `index-<gen>`.
2. 1977-1984: fail with `RepositoryException` if the repository already holds `maxSnapshotCount`
   snapshots.
3. 1996-2094: **concurrently, each forked on SNAPSHOT** (`RefCountingListener`, no ordering between
   them):
   a. WRITE root `meta-<snapshot UUID>.dat` (global or project metadata; 2005-2012).
   b. For each index in `updatedShardGenerations.liveIndices()`: either
      - (index-metadata generations in use, the normal case) compute the identifier
        (`IndexMetaDataGenerations.buildUniqueIdentifier`); if the *existing* repository data already
        maps it to a blob UUID, reuse it and write nothing (2070-2072: **deduplicated, no write**);
        otherwise WRITE `indices/<index id>/meta-<fresh UUID>.dat` (2067-2077). A resharding-adjusted
        metadata always gets a fresh blob (2041-2059).
      - (legacy) WRITE `indices/<index id>/meta-<snapshot UUID>.dat` (2083-2088).
   c. On the current thread: WRITE root `snap-<snapshot UUID>.dat` (the `SnapshotInfo`, 2099-2102).
   Each write is a format write: `failIfAlreadyExists=false, atomic=false`. Failure of any one fails
   the group. Nothing is cleaned up on failure (TODO at 2105-2106).
4. 2109-2133: build `existingRepositoryData.addSnapshot(snapshotId, details, updatedShardGenerations,
   indexMetas, indexMetaIdentifiers)` (local) and call `writeIndexGen(..., repositoryStateId, ...)`
   (item 3). The comment at 2132 says failure of `writeIndexGen` does not imply the update failed, so
   nothing is cleaned up on failure.
5. 2135-2147: on success: `l.onResponse(newRepositoryData)` (reports finalization done to the
   master), then `cleanupOldMetadata` (2224-2288):
   - computes (local) the set of root `index-<gen>` blobs from `max(existing.genId - 1, 0, new - 1000)` up
     to `new - 1`, i.e. normally only the previous generation (2231-2240);
   - computes obsolete shard `index-<uuid>` blobs: those the old repository data referenced and the new
     one does not (`obsoleteShardGenerations`, 2243-2255), plus those in
     `finalizeSnapshotContext.obsoleteShardGenerations()` (2256-2262);
   - then, on SNAPSHOT in a separate task (2263-2285), bulk DELETE of all of them
     (`deleteFromContainer` -> `deleteBlobsIgnoringIfNotExists`), failures only logged.
   `finalizeSnapshotContext.onDone()` runs afterwards.
   `onResponse` runs *before* the cleanup, so `finalized` (README section 4) is observed before the
   delete of the previous root generation and of the obsolete shard generations.

New `RepositoryData` (`RepositoryData.addSnapshot`, `repositories/RepositoryData.java:351-402`):
if the snapshot UUID is already present it returns `this` unchanged (idempotent, 358-363), still at the
old `genId`, and `writeIndexGen` then writes a new generation anyway; otherwise adds the id, details, the
snapshot to `indexSnapshots` of each live index, merges the new shard generations
(`ShardGenerations.Builder.putAll(old).update(updated)`, 396) and the index-metadata generations
(`withAddedSnapshot`, `IndexMetaDataGenerations.java:106-131`). `withGenId(newGen)` is applied inside
`writeIndexGen`.

### Differences from the plan

- DESIGN.md section 9 orders the writes: root `meta-`, per-index `meta-`, root `snap-`, then the root
  protocol. The Java does the three kinds of writes **concurrently, in any order**, then the root
  protocol. As blobs written before the reference, the order among them does not matter, but the
  model's steps must allow any interleaving, not the listed order.
- Index metadata blobs are **deduplicated across snapshots** by identifier (2067-2077), so a snapshot
  can reference a `meta-` blob written by an earlier snapshot. The plan (README section 3) says "the
  `meta-` blobs hang off the snapshot id". In reality: `indices/<index id>/meta-<identifier blob UUID>.dat`
  is shared. This matters for restore (item 5) and for delete (out of scope here).
- `meta-<snapshot UUID>.dat` and root `snap-<snapshot UUID>.dat` (names derived from the snapshot id, not
  fresh) are written non-atomically with `failIfAlreadyExists=false`: they can be overwritten by a
  second finalizer for the same snapshot (comment 1991-1994 even assumes it, "We ignore all
  FileAlreadyExistsException"). See JAVA-5.
- The existing `RepositoryData` is read at the start (1974) and `repositoryStateId` is passed in
  separately. `writeIndexGen` fails if `existingRepositoryData.getGenId() != repositoryStateId`
  (3033-3047). The plan has no such comparison; it is a pure local check at the start of
  `writeIndexGen`.
- Cleanup after finalization (2224-2288) deletes the *previous* root generation and obsolete shard
  generations. The plan says finalization has no deletes (M1 has none). JAVA-3 concerns the retention
  window. For M1 this is simply not modelled; its absence only makes the model more permissive about
  what exists, never less safe, but the report of M1 must say so.
- `addSnapshot` idempotency (358-363) means a duplicate finalize still advances the generation. The
  plan does not mention it.
- The maximum snapshot count check (1977) is not modelled.

## 3. `writeIndexGen` and helpers (master)

`writeIndexGen` (3025-3265); all of it runs on behalf of one `finalizeSnapshot` (or delete, clone,
cleanup, later).

Ordered effects:

0. 3036-3048: local check: `repositoryData.getGenId() != expectedGen` -> fail
   (`RepositoryException`, "concurrent modification"), no effect.
1. **Step 1, MS task** (3051-3135) `set pending repository generation`. Atomic `execute(currentState)`:
   - 3056-3065 throws if the repository is read-only.
   - `genInState = meta.generation()`; `uninitializedMeta = meta.generation() == UNKNOWN_REPO_GEN ||
     bestEffortConsistency` (3068). If not uninitialized and pending != safe, only logs (3069-3076).
   - `safeGeneration = EMPTY_REPO_GEN if expectedGen == EMPTY_REPO_GEN, else (expectedGen if uninitialized
     else genInState)` (3082-3084).
   - `nextPendingGen = metadata.pendingGeneration() + 1` (3093). **`metadata` here is the repository
     object's field, not `meta` read from `currentState`.** `newGen = nextPendingGen`, or
     `max(expectedGen + 1, nextPendingGen)` if uninitialized (3094).
   - writes `RepositoryMetadata(generation = safeGeneration, pendingGeneration = newGen)` (3103-3112).
   - `clusterStateProcessed` (3123-3126): `setPendingStep.onResponse(newGen)`. Failure: listener fails.
2. **Between steps**: on `setPendingStep` the work is forked to SNAPSHOT (3140-3141). On SNAPSHOT: if the
   repository data lacks snapshot details (BwC) READ `snap-` blobs to fill them in (3142-3180); not
   modelled.
3. **Step 2, SNAPSHOT thread** (3181-3219), in order:
   a. local: `newRepositoryData = repositoryData.withGenId(newGen)` (plus cluster UUID).
   b. 3182-3189: `latestKnownRepoGen.get() >= newGen` -> throw `IllegalArgumentException`.
   c. 3193: `ensureSafeGenerationExists(expectedGen)` (3335-3369): if `expectedGen != EMPTY_REPO_GEN`,
      `blobExists(index-<expectedGen>)` (a read-like effect). If absent: READ-LIST root to find the last
      writer (3342-3349, errors ignored, listing + read), then an MS task `markRepoCorrupted`
      (2900-2950): requires `generation == expectedGen`, sets `generation = CORRUPTED_REPO_GEN` (-3) and
      keeps pending; then fails the listener. If it exists, continue.
   d. 3196-3202: WRITE `index-<newGen>` with `writeAtomic(..., failIfAlreadyExists=true)`. Outcomes:
      success, `FileAlreadyExistsException` or other IOException (fails the whole `writeIndexGen`
      listener, exception propagates through `delegateFailureAndWrap`), ambiguous (write may have
      landed). Content: `snapshotsToXContent` (JSON).
   e. 3203 `maybeWriteIndexLatest(newGen)` (3301-3322): only if `supportURLRepo` (setting, default true;
      `SUPPORT_URL_REPO`, 559). WRITE `index.latest` = 8 bytes `newGen` (`writeAtomic`, atomic,
      `failIfAlreadyExists=false`, so it overwrites). All exceptions are caught and logged (3300-3303).
      So: best effort, may fail, may succeed with no report.
   f. 3205-3219: local logging and UUID assertions.
4. **Step 3, MS task** `set safe repository generation` (3221-3263), submitted from SNAPSHOT after the
   writes. Atomic:
   - throws `IllegalStateException` if `meta.generation() != expectedGen` (3228-3232) or
     `meta.pendingGeneration() != newGen` (3233-3240). (Either means a newer writer, such as a new master,
     moved the cluster state.)
   - sets `generation = newGen, pendingGeneration = newGen`, sets repository UUID if changed (3241-3245).
   - applies `stateFilter` (this is `finalizeSnapshotContext.updatedClusterState`, which removes the
     snapshot from `SnapshotsInProgress` and so on, in the **same** cluster-state update, 3246-3250).
   - `updateRepositoryGenerationsIfNecessary(state, expectedGen, newGen)` (3251, helper at 3395-3425):
     every snapshot or delete entry for this repository whose `repositoryStateId == expectedGen` is
     rewritten to `newGen` (same update).
   - callbacks (3265-3270): `cacheRepositoryData(newRepositoryData)` then `delegate.onResponse`. Failure
     of this task fails the listener with "Failed to execute cluster state update" **even if the
     root blob was written**.

`getRepoMetadata` (3427-3432) reads the `RepositoriesMetadata` entry. `RepositoryMetadata` fields used:
`generation` (safe), `pendingGeneration`, `uuid`. Constants: `EMPTY_REPO_GEN = -1`, `UNKNOWN_REPO_GEN = -2`,
`CORRUPTED_REPO_GEN = -3` (`RepositoryData.java:58-68`).

### Differences from the plan

- DESIGN.md section 6 has four steps. The Java has the same four with extra effects: the
  `blobExists(index-<expectedGen>)` check before the write (3193), which can fire `markRepoCorrupted`
  (the fault detector of README section 3), and a local check `genId == expectedGen` before step 1. The
  existence check is a **separate read effect after step 1 and before the write**, so a delete of
  `index-<expectedGen>` by someone else can land between the check and the write.
- `nextPendingGen` uses the repository object's cached `metadata.pendingGeneration()` (3093), not the
  `meta` read from `currentState` inside the same task. The plan's "pending := pending + 1" is atomic
  over the cluster state. If the cached field lags the state this would claim a generation that is not
  fresh. I think `updateState` (800-835) keeps the field current on the master because tasks are
  unbatched and applied in sequence, but this is not obvious. JAVA-6 (candidate).
- The plan's step 4 "generation := new_generation" is, in the Java, also the step that applies the
  caller's `stateFilter` (the snapshot completes in `SnapshotsInProgress`) and re-bases other operations'
  `repositoryStateId` (3395-3425). So the cluster-state field `generation` and the "snapshot finished"
  event are **one atomic step**. The plan's `finalized` ghost predicate should be set in that step, as
  the reply to the caller comes after its `clusterStateProcessed`.
- The checks in step 4 (generation must still equal `expectedGen` and pending must still equal `newGen`)
  are what makes a zombie master's late step 4 fail. Not in section 6's list. Also note `safe` is
  *not* required to be below `newGen` in step 3 beyond those equalities.
- Step 1 also writes `generation = safeGeneration`, which is normally unchanged but is *reset* to
  `EMPTY_REPO_GEN` when `expectedGen == EMPTY_REPO_GEN`, and to `expectedGen` when the metadata is
  uninitialised (unknown) or the repository is in best-effort mode (3068-3084). First write to a fresh
  repository goes through this path.
- `index-<newGen>` is written with `failIfAlreadyExists=true` through the atomic path (3196), so write-once
  rests on the blob store's conditional create. The plan's `write_blob` abstraction must carry that. A
  failure after the write is ambiguous.
- `index.latest` is overwritten in place (`failIfAlreadyExists=false`) and not atomic with the root blob.
  For the master in consistent mode it is never read (item 4), so only readers of a read-only registration
  matter.
- The failure of step 4 reports the whole operation as failed while the blob exists: matches the
  package doc and the plan's "ambiguous" outcome.
- Cleanup of blobs after a failed write is deliberately not done (3010-3013). Matches.

## 4. `getRepositoryData` and finding the latest generation

`getRepositoryData(Executor, listener)` (2557-2597). Main path (consistent mode, i.e. the normal case),
no blob effect when cached:

1. 2559-2594 loop: not started -> fail; `latestKnownRepoGen == CORRUPTED_REPO_GEN` (-3) -> fail
   `corruptedStateException` (2572-2574).
2. If `bestEffortConsistency == false` and `latestKnownRepositoryData.getGenId() == latestKnownRepoGen`
   -> return the cached value (2579-2582).
3. If `metadata.generation() == UNKNOWN_REPO_GEN` and not read-only -> `initializeRepoGenerationTracking`
   (2623-2713): LIST-load the repository data (item below), then MS task "set initial safe repository
   generation" (`generation = pending = loaded genId`, 2658-2689 / 2715-2732, fails if the generation is
   not UNKNOWN any more).
4. Otherwise `repoDataLoadDeduplicator.execute` -> `doGetRepositoryData` (2723-2860).

`doGetRepositoryData` (2740-2860):
- consistent mode (`bestEffortConsistency == false`): `genToLoad = latestKnownRepoGen.get()` (2770). This
  value is **exclusively the safe `generation` from the cluster state**, installed by `updateState`
  (800-835, line 830 `latestKnownRepoGen.getAndSet(metadata.generation())`). **No LIST and no
  `index.latest` are read.** It does not see a pending but uncommitted `index-<gen>`.
- best-effort mode (`bestEffortConsistency = uncleanStart || isReadOnly() || generation == UNKNOWN`, 811):
  LIST root by prefix `index-` and take the highest parseable `N` (`latestIndexBlobId`, 3442-3466,
  `latestGeneration` 3488-3506), then `max(latestKnownRepoGen, listed)` (2760).
  For a read-only repository (e.g. a URL repository) listing is `UnsupportedOperationException` and it
  READs `index.latest` (8 bytes, 3468-3483); `NoSuchFileException` -> `EMPTY_REPO_GEN`.
- Then `getRepositoryData(long)` (2952-2976): `EMPTY_REPO_GEN` -> `RepositoryData.EMPTY`, else READ
  root `index-<gen>` (2961), parse. `IOException` -> `RepositoryException`; in best-effort mode this also
  resets `latestKnownRepoGen` to `EMPTY` (2968-2975).
- On failure with `NoSuchFileException` in consistent mode: LIST/READ for diagnostics
  (`readLastWriterInfo`, 3379-3384) then MS task `markRepoCorrupted` (2815-2834): the **corruption
  detector** the plan names.
- After loading, `loaded.getUuid().equals(metadata.uuid())` else it updates the repository UUID in the
  cluster state (2789-2797, out of scope).

`finalizeSnapshot` uses this method (1974). `SnapshotsService` also calls it and compares generations
against cluster-state `repositoryStateId` (out of scope here).

### Differences from the plan

- README section 3 and DESIGN.md section 6 ("Reader correctness: the highest `index-<generation>` that
  `list_blobs_by_prefix` finds, or the one named in `index.latest`...") describe the *best-effort and
  read-only* reader. The elected master in normal (consistent) mode reads exactly the safe `generation`
  from the cluster state and never lists or reads `index.latest`. The reader theorem therefore has two
  readers with different obligations: (a) master: `intact` for the cluster-state safe generation;
  (b) outside readers and best-effort mode: `intact` for the highest listed generation, including a
  written-but-uncommitted pending one. The plan's `readable_generations` (safe plus pending) covers both.
- `index.latest` is never read by the master. It is only for read-only registrations.
- The module-level state `latestKnownRepoGen` (an in-memory tracker updated from cluster-state
  application) and the cached `RepositoryData` are not in the plan. The plan can treat "master reads
  `index-<safe generation>`" as the specification and the cache as an optimisation, **provided** the
  cache is keyed by generation (`cached.getGenId() == latestKnownRepoGen`, 2579, 2775), which it is.
- Listing in best-effort mode can miss the latest blob on an eventually consistent store (comment at
  965-974). The plan's blob store with strong consistency does not model that (DESIGN.md section 4).

## 5. Restore reads

Master side, `RestoreService.restoreSnapshot` (`snapshots/RestoreService.java:354` ff.), on a
`snapshotMetaExecutor` thread, in order:

1. 402: `repository.getRepositoryData(...)` (item 4). Choose the `SnapshotId` by *name* from
   `repositoryData.getSnapshotIds()` (410-413); fail if absent; check optional UUID (416-422).
2. 425: `repository.getSnapshotInfo(snapshotId)` (`BlobStoreRepository.getSnapshotInfo`, read at 2328): READ
   root `snap-<snapshot UUID>.dat`; `NoSuchFileException` -> `SnapshotMissingException`.
3. 472-497 `startRestore`: `validateSnapshotRestorable` (local, state/version checks), then if
   `includeGlobalState`: READ root `meta-<snapshot UUID>.dat` (`getSnapshotGlobalMetadata`,
   `BlobStoreRepository.java:2352-2370`, 496 in `RestoreService`).
4. 639: for each requested index id from `repositoryData.resolveIndices`: READ
   `indices/<index id>/meta-<blob id>.dat` (`getSnapshotIndexMetaData`, `BlobStoreRepository.java:2373-2384`)
   where the blob id is `repositoryData.indexMetaDataGenerations().indexMetaBlobId(snapshotId, indexId)`
   (identifier lookup, falling back to the snapshot UUID for the legacy layout,
   `IndexMetaDataGenerations.java:80-88`).
5. The restore then submits cluster-state tasks that add `RestoreInProgress` (out of scope).

Data-node side, per shard, `BlobStoreRepository.restoreShard` (3889-4010) on SNAPSHOT:

6. 3925-3926: READ `indices/<index id>/<snapshot shard id>/snap-<snapshot UUID>.dat`
   (`loadShardSnapshot`, 4207-4218). `NoSuchFileException` -> `SnapshotMissingException`.
   **The shard-level `index-<generation>` blob is not read by restore.** Note restore uses
   the shard id of the *snapshot* and the index id; `repositoryData.shardGenerations()` is not consulted.
7. `FileRestoreContext.restore` (`repositories/blobstore/FileRestoreContext.java:70-165`): local diff
   against the target store (`recoveryDiff`), requires a segments file in the snapshot (110-113).
8. 3930-4010 `restoreFiles`: per file needing recovery, concurrent on SNAPSHOT: if its name starts with `v__`
   (virtual) there is no read, the bytes are in the shard snapshot's metadata (3983-3986); otherwise READ
   each part `shard/__<UUID>[.partN]` (`container.readBlob(SNAPSHOT_DATA, partName)`, 3987).
   Files that are identical to local ones are not read.

Reads are at-most-once per blob, and any failed read fails the restore (`IndexShardRestoreFailedException`).

### Differences from the plan

- `restorable` in README section 3 requires the shard generation blob to be present. The shard restore
  never reads it. It still belongs to `intact` (reference graph from the root), but is not on the restore
  read path. The theorem "restorable implies every read succeeds" is true with a weaker requirement, so
  the model's restore reads should follow the Java: shard `snap-<uuid>.dat`, then the data blobs that
  file names (not those the generation blob lists).
- The restorable data-blob set is those named in the **shard-level `snap-` blob**, minus virtual
  `v__` blobs, which are never stored. The plan lists "every referenced data blob"; virtual ones must be
  excluded or the `restorable` definition demands blobs that do not exist.
- Restore looks up the snapshot by **name** from the repository data (410-413), then uses the
  snapshot id. Names are unique within a repository data in the Java, but the plan has only ids.
- Index metadata blobs are looked up through `indexMetaDataGenerations` (deduplicated, shared across
  snapshots), see item 2.
- Which generation restore reads: `getRepositoryData` (402) returns the safe generation's data (consistent
  mode). The plan's `restorable ... (latest_generation state)` is consistent with that if `latest_generation`
  is the safe generation. A pending-but-uncommitted generation is never used for restore on the master.
- The shard snapshot's `snap-<uuid>.dat` is read through the *index id and shard id of the snapshot*;
  if resharding changed the shard count, `ShardGenerations` carries one slot per shard of the
  snapshot (`calculateNumberOfShardsAccordingToSnapshot`, 2211-2218). Not modelled.
- Failed shards (README section 3 and `partial` snapshots) record `null` generation: `ShardGenerations`
  stores `null` for failed shards (`Builder.put(..., status)`, `ShardGenerations.java:244-246`) and
  `putAll` skips nulls (`:224-233`). The shard `snap-` blob may not exist for such shards.

## 6. `RepositoryData` fields

`repositories/RepositoryData.java:93-133`:

- `uuid` (repository UUID), `clusterUUID` (writer cluster), `genId` (the generation the data was read
  from or will be written as; set by `withGenId`, 409-425).
- `snapshotIds: Map<String(uuid), SnapshotId>`, `snapshotsDetails: Map<String, SnapshotDetails>`
  (state, version, times, SLM policy; `SnapshotDetails` 1090-1215).
- `indices: Map<String(name), IndexId>`, `indexSnapshots: Map<IndexId, List<SnapshotId>>`: the snapshots
  containing each index.
- `indexMetaDataGenerations`: `lookup: Map<SnapshotId, Map<IndexId, String(identifier)>>` and
  `identifiers: Map<String, String(blob uuid)>` (`IndexMetaDataGenerations.java:41-53`).
- `shardGenerations`: per index a list of `ShardGeneration` indexed by shard id, with `null` for a shard
  with no valid generation (`ShardGenerations.java:36-80`, `164-166`). Special values `_new` and
  `_deleted` (46, 52) are computation-only.

Pure methods that matter for M1: `addSnapshot` (351-402, above), `withGenId` (409-425), `withClusterUuid`,
`resolveIndices` / `resolveIndexId` (554-575, used by restore), `getSnapshotIds`, `getSnapshots(indexId)`
(515).
`ShardGenerations.Builder.update` (236-242): live indices set every shard's generation (skipping nulls);
deleted indices are updated only if they are already present.
`IndexMetaDataGenerations.withAddedSnapshot` (106-131): `assert existing == null` if the snapshot already
has a lookup entry, so the idempotence check in `addSnapshot` is what prevents that.

### Differences from the plan

- The plan's `repository_data` names "the snapshots and their indices, the `shard_generations`, the
  `index_meta_data_generations`". It omits `uuid`, `clusterUUID`, `snapshotsDetails` and the
  `index -> snapshots` map; `genId` is a field of the data and is rewritten on write. For M1 only the
  first three matter. `genId` should not be a field of the model's `repository_data` unless needed; the
  blob name carries it.
- A snapshot in `snapshotIds` can have `indexSnapshots` entries only for its *live* indices
  (`liveIndexIds`, 366-376). An index deleted while the snapshot ran appears in `deletedIndices` and only
  updates shard generations if still referenced.
- `shardGenerations` is cumulative across snapshots: the new `ShardGenerations` replaces each updated
  shard's generation with the latest one and keeps all others (396). So the reachable shard generation
  blob per shard is exactly one, the latest, and each shard generation blob lists *all* snapshots of that
  shard. The plan's "a shard generation blob (`BlobStoreIndexShardSnapshots`) lists the shard snapshots"
  matches this.
- `RepositoryData` is serialised as JSON (`snapshotsToXContent`, 619-800). The model's `repository_data`
  is the parsed value. Writing it twice with the same `genId` would give identical bytes; not an issue
  here.

## Summary of the points M1 must carry

1. Shard order in the Java: new `index-<uuid>` blob, then data blobs (concurrent, any order), then shard
   `snap-<snapshot UUID>.dat`, then report (item 1). Not the order in DESIGN.md section 7.
2. Root finalization writes (global meta, index metas, `snap-`) are unordered with respect to each other
   and all precede the root protocol (item 2).
3. The root protocol has steps 1 (MS), `blobExists` check, write `index-<gen>` with fail-if-exists,
   best-effort `index.latest`, then step 4 (MS) that also carries the finalize state filter (item 3).
4. The master reads the safe generation from the cluster state, not by listing (item 4).
5. Restore reads shard `snap-` and data blobs it names, not the shard generation blob; virtual data blobs
   are not stored (item 5).
