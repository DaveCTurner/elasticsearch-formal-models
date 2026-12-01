# M14.1 Java notes: repository format versions

Reference: pinned commit 305a80f. `git diff 305a80f HEAD` over `repositories/` and `snapshots/` in
`server/src/main/java/org/elasticsearch` is empty, so the checkout reads as the pinned commit. Paths below are relative
to that directory.

## Which formats exist

All four formats still exist. None was removed.

- `snapshots/SnapshotsService.java:129-137`: `SHARD_GEN_IN_REPO_DATA_VERSION` = 7.6, `INDEX_GEN_IN_REPO_DATA_VERSION` = 7.9,
  `UUIDS_IN_REPO_DATA_VERSION` = 7.12, `FILE_INFO_WRITER_UUIDS_IN_SHARD_DATA_VERSION` = 7.16, `OLD_SNAPSHOT_FORMAT` = 7.5.
- `snapshots/SnapshotsServiceUtils.java:232-258`: four predicates `useShardGenerations`, `useIndexGenerations`, `includesUUIDs`,
  `includeFileInfoWriterUUID`, each `version.onOrAfter(constant)`. They are monotone (asserted at `repositories/RepositoryData.java:640-641`).
- Legacy (version < 7.6): shard metadata blobs are numbered `index-N` and found by listing, the root holds no shard generations.
  `repositories/blobstore/BlobStoreRepository.java:1198-1200` chooses `runWithUniqueShardMetadataNaming` (1204-1240: shard blobs
  first, root second) or `runWithLegacyNumericShardMetadataNaming` (1243-1272: root first, shard blobs second) by `useShardGenerations`.
  The finalize writes shard gens, index metadata blob names (uuid of the snapshot versus identifier) by the flags: `BlobStoreRepository.java:1956-1961, 1991, 2028`.

## What chooses the format at each write

- Create: `SnapshotsService.java:2245-2253` `minCompatibleVersion(nodes.getMaxDataNodeCompatibleIndexVersion(), repositoryData, null)`;
  clone: `SnapshotsService.java:505-509`. The result is stored in the entry (`entry.version()`), so it is fixed when the entry is created.
  The Java comment at 2246-2250 and 510-513 says: 'the minimum repository format version can only advance during a snapshot delete which
  today is never concurrent to other writes, but a future version may allow for more concurrency ... that breaks some assumptions'.
- `snapshots/SnapshotsServiceUtils.java:910-933` `minCompatibleVersion`: the minimum of the node version and of the version of every snapshot of the data
  (excluding the ones being deleted); a snapshot without a cached version returns `OLD_SNAPSHOT_FORMAT`.
- `cluster/node/DiscoveryNodes.java:844-856`: `maxDataNodeCompatibleIndexVersion` is the minimum over data and master nodes of the node's max index version.
  At this commit every supported node is 8.x or later, so the node term is above 7.16 and never selects a format. The format is
  decided by the oldest snapshot version in the repository data.
- Delete: `SnapshotsService.java:2804` passes `getMaxDataNodeCompatibleIndexVersion()` of the cluster state at the delete's start;
  `BlobStoreRepository.java:1053-1075` computes the format as `minCompatibleVersion(minimumNodeVersion, originalRepositoryData, snapshotIds)`
  with the deleted snapshots excluded. So a delete is the only operation that advances the format (7.5 data to 7.12 data once the old snapshots go).
- Finalize: `FinalizeSnapshotContext.repositoryMetaVersion` is the entry's version (`BlobStoreRepository.java:1956`, `writeIndexGen` call 2100-2110).
  The root is serialized by `RepositoryData.snapshotsToXContent(builder, version)` (`RepositoryData.java:635-705`, shards 772-784, lookup 721-727, identifiers 786-788).
- `writeIndexGen` (`BlobStoreRepository.java:3025-3215`): writes `index-N` with `writeAtomic` (A15), generates the repository uuid only when the
  data had none and the version includes uuids (3205-3213); `updateRepositoryData` (3286-3293).

## What a reader does

- `RepositoryData.java:831-845`: `min_version` is a string among `7.6.0`, `7.9.0`, `7.12.0`; any other string throws `IllegalStateException`
  ('requires Elasticsearch version [x] or later'). The writer emits at most 7.12.0 (`RepositoryData.java:646-672`). So a node of this
  commit reads every format ever written; the 'unknown newer format' refusal only fires for a future version. A rolling upgrade inside
  the supported range changes no format (the node term never selects one).
- A reader never reads a format newer than itself at this commit: question (b) is vacuous here. Readable by every node: yes.

## What the Java does not guard (the finding)

The serializer drops what the version does not write:
- `RepositoryData.java:683-701`: version without uuids and data with a uuid: `IllegalStateException("lost uuid")` (assert in tests): the write fails cleanly.
- `RepositoryData.java:721-727` and `786-788`: version below 7.9 writes no `index_metadata_lookup` or identifiers; `RepositoryData.java:772-784`:
  version below 7.6 writes no `shard_generations`. No check: the fields are silently omitted.

The entry's version is fixed at creation (above) from repository data that may be older than the data at finalize:
- `SnapshotsService.java:735-790` `executeConsistentStateUpdate` only compares the repository metadata (safe and pending generation) captured at the read
  with the cluster state at execution; a delete that is writing (pending > safe) leaves both unchanged until it publishes, so a create or clone entry can be created
  from the data of generation N while a delete is writing N+1.
- A snapshot created while a delete runs is queued (`SnapshotsServiceUtils.java:1020-1040` `UNASSIGNED_QUEUED`; `SnapshotsService.java:1270-1300` reassigns with
  `entry.version()` again), so its shards start and it finalizes after the delete, with the old version.

Trace (a repository with legacy snapshots, nodes of this commit): data generation N has snapshots S1 (7.5) and S2 (7.7). (1) create S3: entry.version = 7.5.
(2) delete S1 (queued after S3's creation, started first): format = min(node, 7.7) = 7.7; writes shard blobs `index-<uuid>`, root N+1 with shard generations.
(3) S3's shards run in legacy mode (generation null), the finalize writes root N+2 with version 7.5: no `shard_generations`, no `min_version`.
The root N+2 lists no shard generation for indices that N+1 had, while their shard directories now hold only `index-<uuid>` blobs. A later snapshot reads the shards
in legacy mode (listing `index-N`) and finds nothing or the wrong blob. If the delete also made the version reach 7.12 (every remaining snapshot at least 7.12) the finalize
instead fails with 'lost uuid' (a lost snapshot, not a corruption). Candidate Java issue (see the report): a finalize or clone finalize must use `max(entry.version, version of the data)`
or fail, or a create must be refused while a delete that can advance the format runs.

## What is not a format change here

The write-once content of derived names (`snap-`, `meta-`): `SnapshotInfo`, global metadata and index metadata blob contents do not depend on the format; their names
depend on `useIndexGenerations` (identifier versus snapshot uuid), a value fixed in the entry, so the re-run of a finalize after a takeover (same entry, same version) writes the same
names with the same content: `metadata_blob_content` stays a function of the name. A delete's re-run recomputes the format from the same repository data and a node term
that never selects a format: the same format.

## Store types (part 2)

- `common/blobstore/fs/FsBlobContainer.java:289-308` (`writeToPath`, noted in M12): for `failIfAlreadyExists=false` it deletes the old file and writes the new one. The temporary-file path is `writeBlobAtomic` (used for `index-N`).
- Cloud stores (S3, GCS, Azure) replace an object atomically: no window. Listings of cloud stores are strongly consistent (S3 since 2020), so OPEN-9 is moot there.
