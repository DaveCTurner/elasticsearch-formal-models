# Which RepositoryData does a create task run against? (Java reading, M5.6)

Read at `~/src/elasticsearch` commit `0fe71f7576f3` (not the pinned `305a80f`; line numbers may differ slightly). Question from the maintainer: what do we guarantee about the version of the
`RepositoryData` against which the create task runs? Model assumption (A11, D38): the safe data current when the cluster-state task runs.

## The path
1. `SnapshotsService.createSnapshot` (l.324-377) calls `submitCreateSnapshotTask(..., repository.getMetadata())`. The argument is evaluated **first**: it is the repository's in-memory
   `RepositoryMetadata` at that time (the last one applied by `BlobStoreRepository.updateState`).
2. `submitCreateSnapshotTask` (l.~377-392) then calls `repository.getRepositoryData(...)` and submits `CreateSnapshotTask(repository, repositoryData, ..., initialRepositoryMetadata)`.
3. `BlobStoreRepository.getRepositoryData` (l.2557) in the normal mode (`bestEffortConsistency == false`) returns the cached data if `cached.getGenId() == latestKnownRepoGen`, else loads that generation
   (`doGetRepositoryData`, l.2740: `genToLoad = latestKnownRepoGen.get()`). `latestKnownRepoGen` is set **only** from the applied cluster state, to `metadata.generation()` (`updateState`, l.829-831).
4. `SnapshotTaskExecutor.execute` (l.2043-2100), run by the master service on the latest state: if `Objects.equals(task.initialRepositoryMetadata, repoMeta)` it runs `createSnapshot`, with
   `repositoryData.resolveNewIndices(...)` (l.2244) on the **captured** data; otherwise it completes and **resubmits** the task after publication (the comment: "Repository data changed in between").
   `RepositoryMetadata.equals` (RepositoryMetadata.java:179) compares name, uuid, type, settings, `generation` and `pendingGeneration`.
5. `ClusterApplierService.applyChanges` runs the appliers (`updateState`) at l.564 and `state.set(newClusterState)` at l.569: a task never sees a state whose repository metadata the repository object
   has not already absorbed (single applier thread).

## What is guaranteed (normal mode)
- G1 The data is generation `latestKnownRepoGen` = the applied `metadata.generation()`, the safe generation, at some time before the task.
- G2 The task runs only if neither the safe generation nor the pending generation changed between the capture of the metadata and the execution. Any commit (or even any claim of a pending
  generation) in between forces a resubmission with fresh data. So when `createSnapshot` runs, the captured data is the data of the safe generation of the state it runs on. This is the model's
  assumption, and D40's reading (no create between the register commit and the safe-generation update) follows: after the commit task the cluster state's generation differs from any earlier capture.
- G3 `SnapshotsService.executeConsistentStateUpdate` (l.742-775, used by clone and delete start) has the same check and comment.

## Gaps (candidates, not confirmed, not added to JAVA_ISSUES.md)
- C1 Narrow race in `updateState`: it assigns `metadata` (l.~795) and only later `latestKnownRepoGen` (l.830). A create submitted on another thread between the two reads the **new** metadata
  (for `initialRepositoryMetadata`) and then the **old** generation's data. At execution the state equals the captured metadata, so the check passes and the create resolves against stale data
  (one commit behind). Needs the generation to change at that instant; whether `metadata` is volatile and the window real needs a closer look.
- C2 (maintainer: this is the same problem as JAVA-6, a satisfactory committed baseline `RepositoryData` must be established before anything else; not a separate issue) `bestEffortConsistency` (`uncleanStart`, read-only, unknown generation, l.~802): the data is found by **listing** root blobs (`latestIndexBlobId`) and may be a generation that was written but
  not committed (pending). No code checks `repositoryData.getGenId() == initialRepositoryMetadata.generation()`. A create in this mode, after a master change, can resolve against uncommitted data.
  This belongs to the master-takeover milestone (JAVA-6 area, `doc/contracts/master-takeover.md`).
- There is no assertion linking `repositoryData.getGenId()` to `initialRepositoryMetadata.generation()`; the guarantee rests on `latestKnownRepoGen` being derived from the same metadata.
