# M5.2: reading of the Java for the removal tails

Pinned commit `305a80f1d289cbe341f93bd2719ffbc873b6b5ce` (README.md header). Line numbers are at that commit. `BSR` =
`repositories/blobstore/BlobStoreRepository.java`, `RD` = `repositories/RepositoryData.java`. `BSR`, `RD` and `IndexId.java` are identical in the
working tree and at the pin (checked with `git diff --stat`). The lists the tails consume are in `M0-java-notes.md` section 2 and `M5-1-java-notes.md`
section 2; this file is about the tails themselves.

## 1. The finalize tail: `cleanupOldMetadata` (BSR 2224-2283)

- Called from the finalize chain right after `l.onResponse(newRepositoryData)` (BSR 2128-2139), so the master's response, which frees the write slot, precedes it.
- The list is computed in local code from the old and the new data (BSR 2231-2260): `index-<gen>` for `gen` from `max(max(existing - 1, 0), new - 1000)` up to
  `new - 1`, then the obsolete shard generation blobs (`obsoleteShardGenerations` of the new data against the old, and the finalize context's own).
- One task on the SNAPSHOT pool (BSR 2262-2283): a single `deleteFromContainer(...)` over the whole list, an iterator. An empty list schedules nothing. A failure is logged
  and ignored (`onFailure`, BSR 2274). `onDone` of the finalize context runs in `onAfter` (BSR 2278): nothing in the repository waits for it (SIP-G10).

## 2. The delete tails: `cleanupUnlinkedShardLevelBlobs` and `cleanupUnlinkedRootAndIndicesBlobs` (BSR 1595-1672)

- Both are started after `l.onResponse` of the delete (BSR 1232-1238), in the same task, and run concurrently with each other and with the next operation.
- Shard level (BSR 1595-1614): the blobs collected in `blobsToDelete`, one task on `snapshotExecutor`, one `deleteFromContainer(blobContainer(), ...)` call.
  An empty list does nothing. A failure is logged and rethrown into the listener, not retried.
- Root and indices (BSR 1619-1672): `staleRootBlobs` (BSR 1683-1713) from the *listing taken before the delete published*, filtered by the *new* data: temp blobs, root `snap-`/`meta-`
  blobs whose UUID is not a snapshot of the new data, and `index-<N>` with `N` below the new generation (every one, no window). One bulk call as a task of
  `staleBlobDeleteRunner`. Then one task per container in `originalIndexContainers` whose index id is not in the new data: `container.delete(...)` (BSR 1657).
  Failures of either are logged and ignored (`IOException` caught, BSR 1632-1646, 1659-1664).
- `staleBlobDeleteRunner` is a `ThrottledTaskRunner` over the SNAPSHOT pool (BSR 579-583): the tasks run in any order and in parallel. `runSyncTasksEagerly` (the last statement of the method) only
  decides which thread runs them.
- The lists are never recomputed. They are local variables of the delete (`originalRootBlobs`, `originalIndexContainers`, `blobsToDelete`) captured when the tasks are created.

## 3. The removal primitives

- `deleteFromContainer` (BSR 2386-2405) only logs at trace level and calls `container.deleteBlobsIgnoringIfNotExists(purpose, iterator)` (FS: `FsBlobStore.deleteBlobs`; S3:
  `blobStore.deleteBlobs`). A blob that is absent is not an error (BC-G4). The iterator is consumed in order, so the blobs of one call disappear
  one at a time or in a batch, and a failure in the middle leaves a prefix removed. The model removes one blob per step in any order, which covers both.
- `BlobContainer.delete(purpose)` (the container drop). FS (`FsBlobContainer.delete`, line 163): `Files.walkFileTree(path)` deletes every file and directory found *as it walks*. A container that
  no longer exists throws `NoSuchFileException`, an `IOException`, which the tail logs and ignores. S3 (`S3BlobContainer.delete`, line 508): pages through `listObjectsV2` with the prefix
  `indices/<id>/` and deletes each page right after listing it; a missing container lists nothing and deletes nothing. In both, the blobs removed are exactly those that the listing finds *at the
  time the task runs*, a blob written into the container after its page was listed survives. So the drop is a listing effect followed by removals of what was found, and an absent container is a
  no-op (it finds nothing). The model takes one listing for the whole container (a paged listing sees at least that much, and only a write into the container could tell the difference, which the
  rely excludes).

## 4. The two Java facts the design leans on

1. **Index ids (D13).** `RepositoryData.resolveNewIndices` (RD 584-598): for each index name, the id is the existing one if the data already has the name (`indices.get(index)`), else the id of
   an in-flight snapshot's index of that name (`inFlightIds`), else `new IndexId(index, UUIDs.randomBase64UUID())` (RD 592). `SnapshotsService` line 1324 also mints a fresh random id when a clone
   refreshes an id. The other `new IndexId(...)` calls deserialise (RD 1026, `SnapshotsInProgress` 1680, streams). So an id is **fresh when an index first enters the repository or the in-flight state**,
   and it is reused only while the name is still in the data or in flight. A container that a delete drops belongs to an index id that the new data does not name, and (SIP-G3) no snapshot is in flight
   while the delete runs, so no later snapshot can resolve the name to that id: it mints another. This is exactly A3 extended to index ids, with the clause "while the name is in the data or in flight,
   its id is the same". Confirmed: no `JAVA_ISSUES.md` entry. A3 is extended in `README.md` section 5. One caveat for the later phases: an index that is in the data of an *older* generation that a stale
   reader still reads has its container dropped: that is DC-G7, phase F.
2. **Tails overlapping.** Yes, in every combination. The finalize tail is one SNAPSHOT task started after the response. A delete tail is up to `2 + (stale containers)` tasks started after the response, in any order
   and parallel. The next operation starts as soon as the response has been processed, so it overlaps whatever is left of either tail, and an earlier tail overlaps the next tail (a finalize followed by a
   delete: the delete's `staleRootBlobs` lists `index-<N>` below the new generation, as the finalize tail does, so the two lists share `index-<N>` blobs; a delete after a delete: the earlier list names
   blobs of data older than the one the later reads). Blobs named by both are removed by whichever runs first, the other is a no-op. No tail waits for another and none reads the shared state
   except the container drop (its listing).

## 5. Differences from the contract

- DC-G1 and G2 say "one blob per step". The Java removes by bulk calls; the model's per-blob steps are a refinement of every order of a bulk call (including a failure in the middle).
- The finalize tail window (1000 generations below the new one) and the delete's no-window `staleRootBlobs` differ (also noted in M5.1).
- A tail's failure is logged and not retried: the blobs left are orphans, not a safety matter (not modelled: a failed removal has no step).
- The contract has no listing effect for a container drop; it is a step here.
