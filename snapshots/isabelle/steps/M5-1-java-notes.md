# M5.1: reading of the Java for the delete

Pinned commit `305a80f1d289cbe341f93bd2719ffbc873b6b5ce` (README.md header). Line numbers are at that commit. `BSR` =
`repositories/blobstore/BlobStoreRepository.java`, `SS` = `snapshots/SnapshotsService.java`, `SDSB` =
`snapshots/SnapshotDeletionStartBatcher.java`, `RD` = `repositories/RepositoryData.java`. The files under `snapshots`,
`repositories` and `cluster` are identical in the working tree and at the pin. MS = master-service task. SNAPSHOT = the snapshot
thread pool. Blob vocabulary as in `M0-java-notes.md`: `listBlobs` is a LIST effect, `INDEX_SHARD_SNAPSHOTS_FORMAT.write` is
`writeMetadataBlob(..., failIfAlreadyExists=false, atomic=false)` (`ChecksumBlobStoreFormat.java:356-366`).

## 1. From the master to the repository

- The write slot picks a `STARTED` delete (M3-4 notes, section 4): `beginDeleteSnapshots` (SS 2868-2895) then
  `deleteSnapshotsFromRepository` (SS 989-1075). The expected generation is `repositoryData.getGenId()` of the data in hand, the safe
  generation. An empty id set skips the repository (SS 997-1008, not modelled, SIP never makes one).
- `BSR.deleteSnapshots` (BSR 1012-1025) calls `createSnapshotsDeletion` (BSR 1050-1075) on SNAPSHOT, then
  `SnapshotsDeletion.runDelete` (BSR 1183-1203). The response of `deleteSnapshots` is the `RepositoryData` that the commit returns:
  `removeSnapshotDeletionFromClusterState` (SS 1077) uses its generation and its shard generations to remove the delete entry
  (a separate MS task, M3-4 notes section 6). `Delete_done` carries both.

## 2. Ordered effects of `SnapshotsDeletion` with unique shard naming (`runWithUniqueShardMetadataNaming`, BSR 1205-1243)

The legacy numeric naming (`runWithLegacyNumericShardMetadataNaming`, BSR 1245-1280) is not modelled (A: no pre-7.6 formats).

1. `createSnapshotsDeletion` (BSR 1050-1075), one SNAPSHOT task: if the repository is read-only, fail. Else
   (a) LIST the repository root (`blobContainer().listBlobs`, 1060): `originalRootBlobs`;
   (b) `safeRepositoryData` (BSR 971-1004): compare `latestKnownRepoGen` (the master's belief of the safe generation) with the expected
   generation and throw if they differ, else return the cached data or READ `index-<generation>` (`getRepositoryData`). The listing is
   consulted only to log "generation from contents differs" (it does not decide anything);
   (c) LIST the children of `indices/` (`blobStore().blobContainer(indicesPath()).children`, 1070): `originalIndexContainers`. A
   container is an index directory present at that moment. The three calls are three effects, in this order, with no atomicity
   between them.
2. `writeUpdatedShardMetadataAndComputeDeletes` (BSR 1303-1322). `ThrottledIterator` over `originalRepositoryData.getIndices()`,
   `IndexSnapshotsDeletionLauncher` (BSR 1324-1378) per index, concurrently, bounded by the pool size:
   - local: `requiresProcessing` (BSR 1367-1378): some snapshot of the index is removed and some is not. An index with all its
     snapshots kept is skipped. An index with all its snapshots removed is skipped too: its whole container is dropped later
     (comment at 1362-1366), without reading anything, and no index metadata blob of it is listed.
   - local: `survivingSnapshots`, `survivingMetaBlobIds`, `affectedMetaBlobIds` (`indexMetaBlobId(snapshot, index)`, by snapshot).
   - local: `deleteUnreferencedMetaBlobs` (BSR 1381-1389): `affected - surviving` goes to `blobsToDelete` as
     `Index_metadata_blob` names (`addIndexDeleteResult`, `indexId`, shard `-1`).
   - `IndexSnapshotsDeletion.run` (BSR 1409-1414): `determineShardCount` (BSR 1416-1429) READs, concurrently, each *affected* index metadata blob
     (`getOneShardCount`, BSR 1431-1446, `INDEX_SHARD_COUNT_FORMAT.read`). A read that fails is only logged (BSR 1436-1444). The shard count is the
     maximum. Then `processShards`: one `ShardSnapshotsDeletion` task per shard number below the count (BSR 1448-1457).
3. `ShardSnapshotsDeletion.doRun` (BSR 1459-1503), one SNAPSHOT task per shard:
   (a) LIST the shard container (`originalShardBlobs = shardContainer.listBlobs(...).keySet()`, 1476);
   (b) READ the old shard generation blob: `buildBlobStoreIndexShardSnapshots(indexId, shardId, originalShardBlobs, shardContainer,
   shardGen)` (BSR 4250-4358) with `shardGen` from `originalRepositoryData.shardGenerations().getShardGen(indexId, shardId)`. If the
   generation is `_new` the history is empty and nothing is read. A `NoSuchFileException` triggers the recovery path (reads the root
   generation and the shard's `snap-` blobs, BSR 4267-4350), logged as an error;
   (c) local: `withRetainedSnapshots(survivingSnapshots)` (`BlobStoreIndexShardSnapshots.java:57-75`, entries kept **by snapshot name**);
   (d) `deleteFromShardSnapshotMeta` (BSR 1505-1547): if no snapshot is left, `addShardDeleteResult(indexId, shardId,
   DELETED_SHARD_GEN, originalShardBlobs)` (all the blobs listed in (a)) and nothing is written. Otherwise WRITE the new blob
   `index-<fresh ShardGeneration UUID>` (`ShardGeneration.newGeneration()`, `INDEX_SHARD_SNAPSHOTS_FORMAT.write`, 1512-1519,
   `failIfAlreadyExists=false`), then `addShardDeleteResult(indexId, shardId, writtenGeneration, unusedBlobs(...))`.
   `unusedBlobs` (BSR 1549-1573), over the listing of (a) only: every blob starting `index-` (the new blob is not in the listing),
   `snap-<uuid>.dat` of a snapshot that does not survive (the surviving UUIDs are those of the *index's* surviving snapshots), data blobs
   `__<uuid>` that the new generation blob does not list, and temporary blobs.
   Any exception of the task (read, write) is logged, the shard is skipped and its generation stays as in the old data
   (`onFailure`, BSR 1570-1578; `onAfter` always completes, 1579). That path is not modelled.
4. `updateRepositoryData(originalRepositoryData.removeSnapshots(snapshotIds, blobsToDelete.getUpdatedShardGenerations()))` (BSR 1214-1223
   and 1588-1591): one `writeIndexGen` call with the generation expected to be the safe one, the identity state filter. This is the root
   protocol (M0-java-notes section 3) and the delete adds nothing to it. `RepositoryData.removeSnapshots` (RD 467-510): the snapshot ids and
   details lose the ids (it throws `ResourceNotFoundException` if one is not in the data), each index loses the ids from its list and is
   dropped if the list is empty, the shard generations are `old + updated`, then `retainIndicesAndPruneDeletes` drops indices that are gone
   and `DELETED_SHARD_GEN` entries (`ShardGenerations.java:205-222`), and `IndexMetaDataGenerations.withRemovedSnapshots`
   (`IndexMetaDataGenerations.java:136-150`) drops the snapshots' lookups and the identifiers no remaining lookup uses.
5. On the response: `l.onResponse(newRepositoryData)` (BSR 1232, the report to the master: `Delete_done`) then, in the same task,
   `cleanupUnlinkedRootAndIndicesBlobs(newRepositoryData, ...)` and `cleanupUnlinkedShardLevelBlobs(...)` (BSR 1234-1238), the tails,
   concurrent with each other and with whatever the master starts next (the write slot is released by the response, SIP-G10).
   - `cleanupUnlinkedShardLevelBlobs` (BSR 1595-1614): the list collected in step 2/3 (`blobsToDelete.getBlobPaths`, BSR 1872-1920), one
     bulk `deleteFromContainer` of the root container.
   - `cleanupUnlinkedRootAndIndicesBlobs` (BSR 1619-1672): (i) `staleRootBlobs(newRepositoryData, originalRootBlobs.keySet())` (BSR
     1683-1713): of the listing of step 1(a), temp blobs, root `snap-`/`meta-` blobs whose UUID is not in the new data, and
     `index-<N>` with `N < newRepositoryData.getGenId()`; one bulk delete. (ii) for each container of step 1(c) whose index id is not in
     the new data: `container.delete()` (lists and deletes everything in it when the task runs, BSR 1657).
   The tails are M5.2. M5.1 fixes their input at the response.

## 3. Facts the model needs, settled from the Java

- **Is a finalize's cleanup tail still running when a delete runs?** Yes. `finalizeSnapshot` calls `l.onResponse` (the master's response,
  releasing the write slot) before `cleanupOldMetadata` (M0-java-notes section 2, M3-4 notes section 8), so the next delete can start
  while the previous finalize's tail is deleting. That tail removes only root `index-<N>` with `N < new generation` (the generation
  before the new safe one and, for a long gap, up to 1000 below it) and shard generation blobs the new data no longer names. Neither is
  reachable from the safe generation's data that the delete reads. The delete's own removal list overlaps it (it also lists the old
  `index-<N>`), and deleting an absent blob is a no-op (BC-G4). So the rely says: other removals skip every blob the safe data reaches,
  until the delete has built and published its data. The previous *delete's* tail can run too, with the same shape (its list was
  computed from listings taken before it published, so it names no blob of the data the next delete reads).
- A shard container listing happens after the root is read and the index containers are listed, and the new shard generation blob is
  written after the listing, so the listing never contains it. The model has the listing as a set of the blobs present.
- The delete reads no blob that it has not got from the safe data except the root listing, the index container listing, the shard
  container listings, and the affected index metadata blobs (the shard count). The last is not modelled.
- Index ids are fresh UUIDs per repository (`RepositoryData.resolveNewIndices`, RD 592: `new IndexId(index, UUIDs.randomBase64UUID())`), so a container dropped by a delete
  is not reused by a later snapshot while the tail runs. This is assumption A3 for index ids, which A3 does not name. M5.2 needs it.
- The no-op for a request that a `STARTED` delete already covers (SDSB 384-395): added to the SIP machine (`delete_snapshots_covered`).

## Differences from the contract (`doc/contracts/delete-and-cleanup.md`)

1. DC-G1/G2 say removal tasks are "one blob per step". The Java deletes the root stale blobs and the shard-level blobs as two bulk
   calls, and a stale index container as one `container.delete()` that lists when it runs. The model keeps one blob per step for the
   blobs and one container per step for the indices (the list carries the index id, `Delete_cleanup_list`).
2. "Internal steps of a delete" says the new shard blobs are written "without the files only they used". The Java computes that from the
   listing of the shard container and the new blob's files, not from the data: files that are unreferenced by every survivor but still
   listed by a survivor's *entry* stay. The list is exact for the files the entries list, never for the files the data references
   ("sound, not exact").
3. DC-G6 says a data blob is removed only if "not listed by the new latest shard generation blob". True of the Java (`unusedBlobs`),
   and it is the only test: a data blob that a surviving snapshot's `snap-` blob lists but its entry does not is removed. The model proves
   this does not happen when the history is sound (a snapshot's entry includes the files of its `snap-` blob), which is not in any
   contract: it is the system-level sound shard generation clause (D7, SH-G6 with FN-G1), now a hypothesis of the delete.
4. The shard blobs of an untouched shard (no removed snapshot has it) are not rewritten. The Java rewrites every shard number below the
   shard count of the affected index; for a shard no removed snapshot covers the new blob has the same entries.
5. The contract has no root-listing or container-listing effect; these are effects, so they are steps of the model.
6. A delete that fails after the root write is "possibly ambiguous" (as the contract says), but a failed shard-level step is silently
   skipped in the Java and the delete goes on (BSR 1570-1578): the new data then keeps the old generation for that shard while the
   removed snapshots' entries are still in the blob. The model does not take that path (a failed effect has no step).
