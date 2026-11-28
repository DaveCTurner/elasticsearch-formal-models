# Delete and cleanup (DC)

Status: draft. Subsystem layer. The delete operation itself is not built yet (a later milestone).

## Java

`BlobStoreRepository.deleteSnapshots` (the delete), `cleanupOldMetadata` (finalize's cleanup tail), `cleanup`
(the repository cleanup operation) and their helpers `cleanupUnlinkedRootAndIndicesBlobs`,
`cleanupUnlinkedShardLevelBlobs`, `staleRootBlobs`. Notes: `steps/M0-java-notes.md` section 2, and the
`runWithUniqueShardMetadataNaming` path of `deleteSnapshots`.

## Owns

The removal of blobs, and the rewriting of shard generation blobs (new names) that a delete does before it
publishes. It owns no cluster-state field except through SIP.

## The view from outside

An operation that removes a set of snapshots (or only stale blobs), reports **complete when the new root is
committed**, and **then** removes the blobs that nothing references. The removal is a tail that outlives the
report and runs from a list fixed earlier.

## Events in

- **`delete_start(snapshots, expected generation)`** (SIP, exclusive of other work, SIP-G3).
- **`cleanup_list(blobs)`** from the finalizer at its commit step (FN-G5).
- **`repository_cleanup_start`** (SIP-G4).

## Events out

- **`delete_done`**, reported after the new root is committed and before the removals run (the Java calls
  `l.onResponse(newRepositoryData)` before `cleanupUnlinkedRootAndIndicesBlobs` and
  `cleanupUnlinkedShardLevelBlobs`).
- Removal tasks, one blob per step in any order, that only log failure.

## Internal steps of a delete

Compute the new data without the snapshots and the new shard generation blobs. Write the new shard generation
blobs (new names, without the removed snapshots; the sets of files that only they used drop out). Publish the
new data through RP. Report done. Remove, in parallel, the root and index blobs and the shard-level blobs that
the old data referenced and the new data does not.

## Guarantees

- **DC-G1 (removal set).** Every blob a removal task deletes is not referenced by the data of the safe
  generation after the new root is committed, and was not referenced by any in-flight operation's data when the
  list was fixed. The list is computed from the old and new data, locally, and is not recomputed later.
- **DC-G2 (protection).** A blob that is **protected** is never removed: the safe generation's root blob, every
  blob referenced by the safe data, every blob an in-flight finalize's data references, and the generation blobs
  and history files that in-flight shard snapshots read. The finalize cleanup removes only root blobs below the
  safe generation and obsolete shard generation blobs whose UUIDs are used and superseded.
- **DC-G3 (completion before removal).** The report of completion happens before the removals, and the
  removals are not undone by anything later. Later operations may start while removals are pending, and are
  safe because of DC-G2.
- **DC-G4 (publish before removal).** No removal of a blob that the old data referenced starts before the new
  root, without the deleted snapshots, is committed. If the publish fails (possibly ambiguously), nothing is
  removed; removal waits for the next successful root write, which may be another master's.
- **DC-G5 (all or nothing).** After a delete of a snapshot has started, in every readable generation the
  snapshot is either fully restorable or absent from the root data. No other snapshot is affected.
- **DC-G6 (shared blobs).** A data blob referenced by several snapshots is removed only if no remaining snapshot
  references it and it is not listed by the new latest shard generation blob. Index metadata blobs are shared by
  snapshots with identical metadata (`index_meta_data_generations`) and obey the same rule.
- **DC-G7 (no retention window).** No old root generation needs to be kept for safety (JAVA-3). A reader that
  reads a stale root only fails on blobs of snapshots that were deleted, which it is not owed, or is a writer that
  will fail because it is not master. Other masters never touch shard generation blobs.

## Rely conditions

- **DC-R1 (nothing running).** No shard snapshot, finalize or other delete runs on the repository while a
  delete reaches its removal and during the delete's own shard generation rewrite. Discharged by: SIP-G3,
  SIP-G4.
- **DC-R2 (publication).** The new root is committed when RP reports done, atomically. Discharged by: RP-G4.
- **DC-R3 (restores).** No restore reads a snapshot being deleted, and a restore in progress is not left without
  its blobs. Discharged by: SIP-G7. The finalize cleanup is separate: it removes kinds a restore never reads
  (RS-G3).
- **DC-R4 (snapshot id not reused).** A snapshot id whose derived-name blobs (`snap-S`, `meta-S`) are in a
  fixed removal list is not recreated before the list is exhausted. Discharged by: FN-R3, which is **not
  discharged across sessions**. This is the retry hazard of #167743: a retried create with the same id lands
  after the delete, writes `snap-S` and the removal then deletes it. Open obligation.
- **DC-R5 (blob container).** Deleting an absent blob is a no-op. Discharged by: BC-G4.
- **DC-R6 (uuid freshness).** A3.

## Independence

A removal commutes with every operation that does not read or write the blob it removes. The finalize cleanup
tail, a delete's removals and a repository cleanup may delete the same blob: deleting an absent blob is a
no-op (BC-G4), so their lists need not be disjoint.

## Faults and zombies

A partial bulk delete is a subset of the removal set (BC), harmless. An ambiguous publish defers the removal
(DC-G4). A zombie master's removal list is stale: its blobs were unreferenced when fixed and, for generated
names, cannot become referenced (fresh UUIDs), but derived names can (DC-R4).

## Existing model

The finalize cleanup is built: `Blob_Store_Repository.thy` (`cleanup_in_flight`, `delete_old_metadata_blob`,
the list fixed at `set_safe_generation`), `Repository_Data.thy` (`cleanup_old_metadata_blobs`,
`restore_read_blob`, `cleanup_blob`) and `Protection_Invariants.thy` (DC-G2). The snapshot delete, DC-G4 to
DC-G6 and the repository cleanup are not built.

## Open questions

- The exact lists of `cleanupUnlinkedRootAndIndicesBlobs` and `cleanupUnlinkedShardLevelBlobs`, and how a
  shard generation blob is rewritten when only some snapshots are removed.
- **Decided: the shard generation blob is per-snapshot, keyed by snapshot *name*, as in the Java.** It is a list of
  entries, one per snapshot of the shard, each with the snapshot's name, its data files and a shard-state
  identifier (`new SnapshotFiles(snapshotId.getName(), indexCommitPointFiles, ...)`, `BlobStoreRepository` line 3683
  at the pinned commit; clone uses `withClone(source.getName(), target.getName())`). The model currently lists only a
  flat set of files, which cannot express what a delete rewrites: the new blob without the deleted snapshot's entry,
  and without the files only that snapshot used. The model therefore represents snapshot names, with names unique
  in the data of a generation, and gives the blob a map from name to file set. This is the first step of the
  re-planned delete milestone (`steps/M3-1.md`). It also makes the name-in-use check (SIP-G9) and the name conflict
  that a retried create may meet (JAVA-8) expressible.
- DC-R4 across sessions.
