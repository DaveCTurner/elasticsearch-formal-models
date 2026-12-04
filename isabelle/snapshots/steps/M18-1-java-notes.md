# M18.1 Java notes (JAVA-9: a restore never fails for a missing object)

Pinned commit `305a80f1d289`; the files below are unchanged at the checkout `0fe71f7576f3` (`git diff` empty for
`snapshots/`, `repositories/`, `cluster/RestoreInProgress.java`). Paths are under `server/src/main/java/org/elasticsearch/`.

## The master's reads (no marker yet), `snapshots/RestoreService.java`
- `restoreSnapshot` (354-440) is a listener chain on the snapshot-meta thread, outside any cluster-state task.
  1. 402: `repositoryRef.get().getRepositoryData(snapshotMetaExecutor, ...)`: `BlobStoreRepository.getRepositoryData` (2557): the cached data when
     `cached.getGenId() == latestKnownRepoGen` (2574-2577), otherwise a load of `index-N`. This is the view's read (`view_reads`); the data's
     generation is not compared with the register (`RepositoryMetadata`) at any later point.
  2. 407-425: the snapshot id is found by name in that data (`getSnapshotIds()`, 409-413); absent: `SnapshotRestoreException` "snapshot does not exist"
     (before anything is created). 425: `getSnapshotInfo` reads root `snap-<uuid>.dat` (`BlobStoreRepository.java:2328`; `NoSuchFileException`
     becomes `SnapshotMissingException`, 2330).
  3. `startRestore` (472-): 496 `getSnapshotGlobalMetadata` (root `meta-<uuid>.dat`, `BlobStoreRepository.java:2352-2370`) only when
     `includeGlobalState`; 639 `getSnapshotIndexMetaData(repositoryData, snapshotId, indexId)` per requested index
     (`BlobStoreRepository.java:2373-2384`, the blob id from `repositoryData.indexMetaDataGenerations()`); `NoSuchFileException` becomes
     `SnapshotMissingException` (2382). A failed read fails the request here: no marker, no shard exists.
  4. 724: `submitUnbatchedTask("restore_snapshot[...]", new RestoreSnapshotStateTask(...))`. The task carries the data read (via `indicesToRestore`
     and the index metadata), not the data's generation.

## The cluster-state task, `RestoreService.RestoreSnapshotStateTask.execute` (2429-2689)
- 2441: an existing `RestoreInProgress` entry with the restore uuid is an idempotent retry (no-op).
- 2452: `ensureSnapshotNotDeleted(currentState)` (def. 2712-2723): a `SnapshotDeletionsInProgress` entry (project and snapshot id equal) makes the
  task throw `ConcurrentSnapshotExecutionException`. This is the ONLY re-check of the data the master read. It sees a delete that is still in the
  cluster state; it does not see a delete that has started and finished (entry removed) after the master's reads.
- 2528: `new SnapshotRecoverySource(restoreUUID, snapshot, snapshotInfo.version(), index)`; 2612 `rtBuilder.addAsRestore(updatedIndexMetadata,
  recoverySource)`: the shards are created in the routing table in the same task that adds the marker (2640-2649,
  `new RestoreInProgress.Builder(...).add(restoreEntry)`); the marker and the shards are one cluster-state update, published by `reroute` (2689).
  A throw anywhere in `execute` discards the whole update: no shard, no marker. So "fail before any shard is created" is "the task throws".

## The delete's check, `snapshots/SnapshotDeletionStartBatcher.java`
- 311-317: `activeRestoreSources` are the snapshot ids of `RestoreInProgress` entries of the repository; 441-454 `checkConcurrentClonesAndRestores`
  refuses (`ConcurrentSnapshotExecutionException`) a delete of such a snapshot. The check is made in the delete-start task, on the cluster state: a
  restore whose marker is not yet set is invisible to it. `restoreSourceProtection` (84, 319, 455-460) is `NOOP` here.

## The shard recoveries after the marker
- `index/shard/StoreRecovery.java:557` calls `BlobStoreRepository.restoreShard` (3890-): 3917 `loadShardSnapshot(container, snapshotId)`
  (4207-4218) reads the shard-level `snap-<uuid>.dat`; `NoSuchFileException` becomes `SnapshotMissingException`; 3967-3987 `restoreFile` reads
  each data blob `__<uuid>` (`container.readBlob`, 3987). The shard generation blob `index-<gen>` of the shard container is not read.
  A failure there fails the shard recovery (`IndexShardRestoreFailedException`, 3900), which is the red health of JAVA-9.
- Blobs per phase: master: `snap-S`, `meta-S` (global state), `indices/<I>/meta-<blob>.dat` for each requested index; per shard:
  `indices/<I>/<shard>/snap-S.dat`, then the data blobs it names.

## The interleaving that breaks the unfixed task
(1) A restore of S: the master reads the data of generation g (S in it) and, perhaps, some of S's blobs. (2) A delete of S starts after those reads
(the restore has no marker), reads g, commits g+1 without S, its entry is removed, and its tail removes S's blobs. (3) The restore's task runs:
`ensureSnapshotNotDeleted` finds no entry, so it passes; the shards are created with the marker set. (4) Each shard's `restoreShard` reads
`snap-S` and finds it missing: all shard recoveries fail. A second variant: the delete's entry is still there at (3): the task throws, correct.
The fix: the task compares the data's generation with the register's (the JAVA-12 pattern) and `pending = generation` (JAVA-13), and the data's
snapshot is still in it.
