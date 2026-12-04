# M10.2 Java notes: the repository cleanup operation

Read at the pinned commit (README header); `git diff` of the files below against the checkout is empty.
Files: `action/admin/cluster/repositories/cleanup/TransportCleanupRepositoryAction.java` (TCRA),
`cluster/RepositoryCleanupInProgress.java`, `repositories/blobstore/BlobStoreRepository.java` (BSR),
`snapshots/SnapshotsServiceUtils.java`.

## Ordered effects of one cleanup (TCRA.cleanupRepo, 156-330)

1. `repository.getRepositoryData` (162-166): the data at `latestKnownRepoGen`, which in the consistent mode is the safe generation of the
   cluster state (BSR.doGetRepositoryData 2740-2770). `repositoryStateId` = its generation.
2. Cluster-state task "cleanup repository" (172-224). Fails (no entry, no cleanup, nothing to undo) if: the repository is read only, a cleanup
   entry exists, a deletion entry exists (any state), or `SnapshotsInProgress` has any entry (any state). Otherwise puts the single entry
   `RepositoryCleanupInProgress` (repository, repositoryStateId). It does NOT look at the write slot, and does not compare `repositoryStateId`
   with the repository metadata's generation.
3. `clusterStateProcessed` (226-237): `blobStoreRepository.cleanup(repositoryStateId, ...)` runs.
4. Whatever its outcome, task "remove repository cleanup task" (238-300): the entry is removed (`removeInProgressCleanup`, 128), then the
   caller is answered. If that task fails the entry stays (until a new master's applier removes it).
5. Master failover: a state applier (101-125) on the new master removes any entry (a task "clean up repository cleanup task after master
   failover"). The cleanup's own blob work in the old master is not cancelled.

Exclusion from the other side: `SnapshotsServiceUtils.ensureNoCleanupInProgress` (104-122) is called by create (SnapshotsService 2136),
clone (458) and delete (SnapshotDeletionStartBatcher 569): all fail while an entry exists. A cleanup entry is therefore exclusive with
snapshots, clones, deletes and other cleanups, and the model's SIP rules `start_repository_cleanup` / `finish_repository_cleanup` and the
`cleanup state = None` guards are SIP-G4. A restore is not excluded (restores do not look at the entry).

## BSR.cleanup (1041-1052) = a SnapshotsDeletion of no snapshots

`createSnapshotsDeletion(Set.of(), gen, ...)` (1054-1080), on a snapshot thread:
 a. `originalRootBlobs = blobContainer().listBlobs` (the root listing, taken FIRST);
 b. `originalRepositoryData = safeRepositoryData(gen, originalRootBlobs)` (971-1010): fails with "concurrent modification" unless
    `latestKnownRepoGen == gen` (consistent mode: the cluster state's generation; the listing is only logged if it shows less);
 c. `originalIndexContainers = blobStore().blobContainer(indicesPath()).children()` (the index containers listed).
`runCleanup` (1274-1297):
 d. `survivingIndexIds` = index ids of the original data; `staleRootBlobs(originalRepositoryData, rootNames)` (1683-1713).
 e. If the surviving ids equal the listed containers and there is no stale root blob: respond with zero, nothing is written. Otherwise:
 f. `updateRepositoryData(originalRepositoryData)` = `writeIndexGen(originalData, expectedGen = gen, ...)` (3025-): the same data is
    written as generation `pendingGeneration + 1`, through the full root protocol (set pending in the cluster state, write
    `index-(N+1)` atomically, update `index.latest`, set the safe generation to `N+1`). This is the fence: a concurrent writer that
    expected N loses (create-if-absent of the root blob or the safe-generation task). Under JAVA-6's fix a pending generation above the
    safe one is resolved first and the cleanup's write fails once, so nothing is deleted.
 g. ONLY AFTER (f) succeeded, `cleanupUnlinkedRootAndIndicesBlobs(originalRepositoryData, ...)` (1619-1668), NOTE the original data (the
    TODO at 1290), and the lists of (a) and (c):
    - stale root blobs, deleted in one bulk call (`deleteFromContainer`, failure only logged: 1633-1642): a root blob that is a temp blob
      (`FsBlobContainer.isTempBlobName`); `snap-<uuid>.dat` or `meta-<uuid>.dat` whose uuid is NOT the uuid of a snapshot of the original
      data (`staleRootBlobs` 1683-1713); `index-<K>` with `K < gen` (strictly below the original generation: `index-N` and everything
      above are kept; a `index-` name that does not parse is kept). Nothing else (`index.latest`, `incompatible-snapshots` are kept).
    - every listed index container whose id is not in the original data: `BlobContainer.delete` of the whole container (every blob in it at
      that time), one task per container, failure only logged (1650-1664).
    No shard-level blob is touched (class comment: TODO shard level cleanup) and no stale index metadata blob inside a surviving container.
 h. The result is the number of blobs deleted; the tasks run on a throttled runner and the listener completes when all are done.

## Differences from what the contracts and the model assumed

- The cleanup is the delete machinery with no snapshots: root listing first, container listing, data read at the safe generation, a root
  write of the SAME data under a fresh generation (only when something is stale), then the removals. The model's `Cleanup_done reported`
  with `reported = safe_generation` (nothing to write) is the case (e); the case (f) moves the safe generation by one.
- The lists come from LISTINGS (root and indices), relative to the ORIGINAL data, not from data differences: they include blobs no
  component of the model emitted (orphans of failed writes, partial blobs, root blobs of a failed finalize, the late landing of a root).
- Removal happens after the root write succeeded and the entry stays until the removals are done (the delete's tails outlive their entry).
- The listing is taken before the root write and the deletion after it; between them only the tails of earlier operations (and zombies,
  A16/A19) can run, because the entry excludes new operations.
- DC-G2 for the cleanup list: `snap-X`/`meta-X` of an unresolved root write (a root above the safe generation, JAVA-6) are listed and
  unreferenced by the original data. They are safe only because (f) fails first: the resolution adopts the landed root (the write fails
  once) or copies the safe data forward; either way no blob is deleted. The model needs `pending = generation` (nothing unresolved) as
  the condition for the removals, and that is the Java's behaviour, not an extra guard. A root write reported failed whose blob lands
  later at a generation not above the safe one (A17) lists as `index-K`, K <= gen: kept if K >= gen, deleted if K < gen; its data's
  `snap-`/`meta-` blobs are deleted when their ids are not in the data. A stale root that lands after the deletion references deleted
  blobs and is never the greatest generation (A17, JAVA-15 for readers).
- Temp blobs (`isTempBlobName`) of an in-flight root write are deleted by the cleanup; the model has no temp names (a partial blob lives
  under its final name, D103) so this is the partial-blob case.

## Questions for the coordinator

None that is a Java issue so far. Checked and found safe: the cleanup's removals of an unreferenced `snap-X`/`meta-X` against a zombie
finalize (the zombie's root write loses to the cleanup's, or the cleanup's loses and nothing is deleted); a stale `index-N'` newer than
the safe generation (kept: only `K < gen` is stale); a root listed but not yet referenced (the late root landing of A17 is covered by the
resolution and the rule that nothing is deleted unless the cleanup's own write succeeded).
