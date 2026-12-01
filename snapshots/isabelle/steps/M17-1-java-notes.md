# M17.1 Java notes: the repository object's local view

Pinned commit `305a80f1d28`. Checked: `SnapshotsService`, `SnapshotsServiceUtils`, `RestoreService`,
`BlobStoreRepository`, `RepositoryData` are identical at that commit and at the working tree's HEAD.
`BSR` = `repositories/blobstore/BlobStoreRepository.java`, `SS` = `snapshots/SnapshotsService.java`,
`RepS` = `repositories/RepositoriesService.java`, `RS` = `snapshots/RestoreService.java`.

## The view (what the repository object holds)

- `BSR:208` `protected volatile RepositoryMetadata metadata` (the last metadata `updateState` applied).
- `BSR:2551` `latestKnownRepoGen` (AtomicLong, initially `UNKNOWN_REPO_GEN`), `BSR:2554`
  `latestKnownRepositoryData` (AtomicReference, initially `EMPTY`): the cache.
- `BSR:506` `uncleanStart` (plain boolean), `BSR:520` `bestEffortConsistency` (volatile).
- `BSR:605-607` `doStart` (called by `RepS:1124` `createRepository`): `uncleanStart = pending > EMPTY_REPO_GEN &&
  generation != pending` of the metadata the repository was created with. So `uncleanStart` is decided once, when the
  repository object is created on this node (node start, or a registration), never by a later state.

## How the view is updated

- `BSR:800-835` `updateState(ClusterState)`: (1) `metadata = ...` (802); (2) `uncleanStart = uncleanStart &&
  generation != pending` (809: cleared once the register is clean, never set again); (3) `bestEffortConsistency =
  uncleanStart || isReadOnly() || generation == UNKNOWN_REPO_GEN` (811); (4) read-only returns (814); (5) in best-effort
  mode `latestKnownRepoGen = max(latestKnownRepoGen, max(generation, best generation named by an entry/deletion/cleanup))`
  (816-828); otherwise `latestKnownRepoGen.getAndSet(generation)` (830) with an assert that it never moves back
  (831-835, except from best-effort mode or to `CORRUPTED_REPO_GEN`). The gap between (1) and (5) is JAVA-12 case (a).
- Callers: `RepS:754` `applyClusterState` runs on every node on every applied state (`RepS:819-821` and `RepS:875-877`),
  so every node's object tracks the register; the data is loaded on first use, not on application.
- Order of the applier: `ClusterApplierService` runs appliers before `state.set` (M5-6 notes G2), so the state that
  `clusterService.state()` returns never has a generation above `latestKnownRepoGen`.
- `BSR:2845-2870` `cacheRepositoryData`: keeps the larger-generation data. Called from `doGetRepositoryData` (2783) after a
  load of a generation above the cached one, and from `writeIndexGen`'s commit task `clusterStateProcessed` (3269) with
  the data the master itself wrote (the master's own write advances the cache only; `latestKnownRepoGen` moves by the
  applier when the commit state is applied).

## How the data is read

- `BSR:2557-2600` `getRepositoryData`: not-started, `CORRUPTED_REPO_GEN`: fail. Fast path (2579): not best-effort and
  `cached.getGenId() == latestKnownRepoGen`: the cache. `generation == UNKNOWN_REPO_GEN` and not read-only (2582):
  `initializeRepoGenerationTracking` (lists, writes the generation into the register: out of scope). Otherwise
  `repoDataLoadDeduplicator` (568) runs `doGetRepositoryData`.
- `BSR:2740-2842` `doGetRepositoryData`: best-effort: `latestKnownRepoGen = max(latestKnownRepoGen, latestIndexBlobId())`,
  i.e. the highest root blob LISTED (2748-2760), which may be a written but uncommitted generation; normal mode
  (2769-2770): `genToLoad = latestKnownRepoGen.get()`, a generation that was the register's safe generation at some
  applied state. `getRepositoryData(long)` (2952-2976) reads `index-<gen>` (the blob is never rewritten: written with
  `failIfAlreadyExists`, 3196-3204); on `IOException` in best-effort mode resets the generation to EMPTY (2972).
  A missing `index-N` in normal mode marks the repository corrupted (2813-2832).
- The data of a view is therefore a function of the store at generation `latestKnownRepoGen`; the view is never ahead
  of the store (the generation comes from a committed register value, or in best-effort mode from a listed blob).

## Who reads the view

- Create: `SS:358-363` captures `repository.getMetadata()` (the local `metadata` field), THEN `SS:379`
  `getRepositoryData` (local `latestKnownRepoGen`), submits `CreateSnapshotTask` (382-386). `SS:2075` the executor runs
  the task only if `Objects.equals(task.initialRepositoryMetadata, repoMeta)` (the register at execution: name, uuid,
  type, settings, generation, pending); otherwise resubmits with the register's metadata (2077-2088). `SS:2244`
  `resolveNewIndices` against the captured data. Nothing compares `repositoryData.getGenId()` with the metadata.
  Clone start and delete start: `SS:735-790` `executeConsistentStateUpdate`, same pattern (741 capture, 742 read, 758-761
  compare, 783 retry).
- Finalize/delete: `SS:2783-2820` `runNextRepositoryDataWriteTask` (on the master-service thread, 2785 assert) takes
  `lastKnownRepositoryData` only if `getSafeRepositoryData` (2822-2838) finds it at `generation == pending` of the
  current state; otherwise null and `beginFinalizeSnapshot` (2840-2863) / `beginDeleteSnapshots` (2868-2892) call
  `getRepositoryData` (the view). The delete only asserts `getGenId() == deleteEntry.repositoryStateId()` (2878).
  `writeIndexGen` (BSR 3060-3275): its first task does not check `expectedGen` (assert only, 3082); the commit task
  (3228-3236) throws if `meta.generation() != expectedGen` or `meta.pending != newGen`. So a finalize or delete that
  read data of a generation other than the register's safe generation fails at the commit, after writing
  `index-(pending+1)` (the written-but-failed shape the resolution handles), it never commits stale data.
  BSR 3093 `nextPendingGen = metadata.pendingGeneration() + 1` reads the LOCAL metadata (JAVA-6).
- Restore start: `RS:402` `getRepositoryData` on the restoring node's (the master's) object; the snapshot is looked up
  in it (415) with no check against the register.
- Read-only repository (the remote reader): `isReadOnly` forces `bestEffortConsistency` (811) and `updateState` returns
  early (814): no cache; each read lists the root (`latestIndexBlobId`, 2748) and loads the highest root listed.

## What the view holds after a takeover and a restart

- A takeover changes no object: every node's object already holds `metadata` and `latestKnownRepoGen` from the applied
  states; the new master's first `getRepositoryData` loads `index-<latestKnownRepoGen>` (normal mode), so a node that
  was running with `pending > generation` reads the SAFE data (not the pending one). `uncleanStart` is false on such a
  node (set only in `doStart`).
- A restart or a registration creates the object (`RepS:1110-1126`): `latestKnownRepoGen = UNKNOWN`, cache EMPTY,
  `uncleanStart` from the metadata at creation. If `generation != pending` then, best-effort mode: the load lists the
  root and takes the highest `index-N` (maybe the uncommitted pending one) until the register is clean again
  (809). With `generation == pending` the first load reads `index-<generation>` (normal mode).

## Findings against the brief

- JAVA-12 case (a): confirmed by reading (metadata at 802, generation at 830; `getRepositoryData` reads only the
  generation, `getMetadata` returns only the metadata; the create captures the metadata first). The mirror order (data newer
  than the captured metadata) is caught by the comparison and resubmits. The generation of the view is never below the
  register's generation of the state `clusterService.state()` returns.
- Stale data in finalize/delete: not possible from the view except by the same window, and then the commit refuses it.
- No new Java issue candidate found.
