# Blob container (BC)

Status: partly modelled (a write has the outcomes success, failure without effect and failure after taking effect, M7.1; a read may also fail, M12.2; the other operations one outcome). Shared object. Per-row status: [status.md](status.md).

## Java

`common/blobstore/BlobContainer` and its implementations, as used through `BlobStoreRepository`.
Operations: `writeBlob`, `writeMetadataBlob`, `writeBlobAtomic`, `readBlob`, `blobExists`,
`listBlobsByPrefix`, `deleteBlobsIgnoringIfNotExists`.

## Owns

The map from blob path to content. No subsystem changes it except through the operations below.

## Events in (operations) and outcomes

| Operation | Outcomes |
| --- | --- |
| `write_blob(name, content, fail_if_already_exists)` (not atomic: `writeBlob`, `writeMetadataBlob` with `atomic` false) | success; `Already_exists` (create-if-absent of an existing blob, store unchanged); failed without effect; took effect but reported failure; failed and left a partial blob (`partial_content`, JAVA-4) under the name, only for a name that did not exist |
| `write_blob_atomic(name, content, fail_if_already_exists)` (`writeBlobAtomic`, `writeMetadataBlob` with `atomic` true) | the same without the partial outcome. The root generation blob `index-<generation>` is written this way (`writeAtomic`), as is the numeric shard generation |
| `read_blob(name)` | the content, or `No_such_blob`; `read_blob_failed(name)`: `Read_failed`, the store unchanged (a read that overlaps an overwrite: the file store's delete-then-write window, `BlobVersionMismatchException`, a short blob the checksum rejects; M12.2) |
| `blob_exists(name)` | present or absent |
| `list_blobs_by_prefix(prefix)` | any subset of the present names with that prefix (a listing may miss blobs: `list_blobs_by_prefix`, M12.2); no caller is promised a consistent view (A8 is released for the model) |
| `delete_blobs_ignoring_if_not_exists(names)` | success: every named blob absent afterwards; failure (`Delete_failed`): any subset of the named blobs removed (none, some or all), the rest untouched (M7.2) |

## Events out

None. It is a passive object.

## Guarantees

- **BC-G1 (frame).** An operation changes only the blobs it names. Every other blob keeps its content
  and its presence.
- **BC-G2 (whole contents; a read fails cleanly).** The store holds one complete content per name at every step, and a successful read returns that content (`read_blob`, `read_blob_response`). A read that overlaps an overwrite fails cleanly and changes nothing (`read_blob_failed`, `Read_failed`): the Java throws `NoSuchFileException` (the file store between its delete and its write), `CorruptIndexException` from the footer checksum (a short blob) or `BlobVersionMismatchException` (a resumed read on a cloud store that finds another version). The model lets any read fail so; the only reader of an overwritable blob it models is the restore, and a failed read ends the run (`restore_read_fails`): the run's footprint shrinks and nothing else changes, so RS-G2 (`restore_protects_present`) and the marker discipline are untouched (`restore_finish_guarantee`). The overwrite itself: on the file store a failed overwrite can destroy the old blob (`write_blob_overwriting`: removed, or short); that is not modelled for the finalize's rewrite, A23 (the finalize's failure rule keeps the old blob, `finalize_write_metadata_blob_failed`). Other writers of a name that may exist (the shard snapshotter's derived `snap-S`, the delete) never meet an existing blob in the model (their guards say absent), so `write_blob` has no destructive overwrite.
- **BC-G3 (write-once for create-if-absent).** A create-if-absent write of an existing blob does not
  change it, whatever the outcome and whether the existing blob is complete or partial (`write_blob_create_if_absent_exists`).
- **BC-G6 (a partial blob is only a failed create).** A write that leaves a partial blob reports failure and found no blob under the name (`write_blob_store_cases`, `write_blob_failed`); it never changes an existing blob **in the system**: `write_blob_overwriting` (M12.2) gives the overwrite of an existing blob the destructive outcomes (removed, or short), so BC-G6 holds for the finalize's rewrite only through A23 (the guard of `finalize_write_metadata_blob_failed`), and for every other writer because their guards say the name is absent. Hence no step turns a complete blob into a partial one (`complete_blobs_stay`), and a blob is referenced only after its writer was told success (`written_before_referenced`).
- **BC-G4 (deletion is idempotent).** Deleting an absent blob is not an error and changes nothing, for every outcome. A failed bulk delete has removed some subset of the blobs it was given and no other blob (BC-G1 for every outcome: `delete_blobs_frame`, `delete_blobs_cases`, `delete_blobs_named`, `delete_blobs_only_removes`); only a success guarantees that every named blob is absent (`delete_blobs_absent`).
- **BC-G5 (listing).** A listing returns a subset of the present names with the prefix (`list_blobs_by_prefix`, `list_blobs_by_prefix_response`: it may miss blobs, M12.2; it is never asked to be consistent, A8 is released for the model). A listing that still shows a blob deleted a moment ago is not modelled (it needs the store's history; every caller that deletes what it lists ignores an absent blob). The users are the resolution (`root_resolve_list_guarantee`, inclusion only), the delete's and the cleanup's lists (`delete_listing_ok`, `removal_list_container_guarantee`: inclusion only) and the remote reader (the highest root of some earlier state, `world_history`, A10).

## Rely conditions

- **BC-R1 (no external modification).** Nobody outside Elasticsearch writes, deletes or corrupts blobs
  (A1). Discharged by assumption A1. With several repositories it holds per container, and the containers of distinct keys are disjoint under MR-R1 (A7, [multi-repository.md](multi-repository.md)).

## Blob name classes

The proofs distinguish these, and every other contract uses the classes:

- **Generated names**: data blobs `__<uuid>`, shard generation blobs `index-<uuid>`, per-index
  metadata blobs `meta-<uuid>`. The name is a fresh UUID chosen by its writer (A3), so the blob is written
  exactly once.
- **Root generation blobs** `index-<generation>`. The name comes from a generation claimed in cluster
  state (RP-G1) and is written with create-if-absent.
- **Derived names**: root `snap-<snapshot uuid>.dat` and `meta-<snapshot uuid>.dat`, shard-level
  `snap-<snapshot uuid>.dat`. The name comes from the snapshot id, written with overwrite allowed
  (`failIfAlreadyExists=false`; JAVA-5, A9 restated, A23). They are safe only while a snapshot id is not reused concurrently (FN-R3). Their overwrite is the one place the store has a window (BC-G2); a re-run of the finalize after a takeover is the only writer that meets an existing blob (A22).
- **`index.latest`**: overwritten in place, best effort, read only by outside readers. **Excluded from the model
  until much later** (A10): because of the stale-master problem, a stuck master can overwrite it with an older
  number. Remote readers are assumed to find a valid root by listing.

The kinds a restore reads and the kinds a cleanup removes are disjoint (restore reads the derived-name
blobs, index metadata blobs, and data blobs; the finalize cleanup removes root generation blobs and
obsolete shard generation blobs).

## Independence

Operations on different names commute. Two operations on the same name do not, and no subsystem issues
conflicting operations on a name unless a guarantee of another document rules it out.

## Faults and zombies

All fault modes (ambiguous success, partial delete, partial new blob; the last for the file-system container, see below) are further outcomes of an
operation, so a contract that holds for every outcome holds under faults. A zombie is an actor that issues
operations late, and the container does not distinguish it from any other.

## Existing model

`Blob_Container.thy` (the operations as sets of outcomes, with BC-G1, BC-G3 and BC-G4 as lemmas: `write_blob_frame`,
`write_blob_create_if_absent_keeps_content`, `delete_blobs_absent_unchanged`, `delete_blobs_cases`; BC-G2 is how the store is a map, with `read_blob_failed`, `write_blob_overwriting`, `write_blob_overwriting_cases` and `write_blob_overwriting_keeps_old` since M12.2),
`Repository_Data.thy` (the blob names, `blob_shard`, `blob_children`, and the kinds), `Repository_Data_Cleanup.thy`
(`restore_read_blob`, `cleanup_blob`). `write_blob_atomic` has the three outcomes (`Write_succeeded` or `Already_exists` with the effect, `Write_failed` with no effect, `Write_failed` with the effect: the ambiguous write); `write_blob` adds the fourth, `Write_failed` with `partial_content` (`Partial_blob_content`) under a name that held no blob (M7.3). The rules of the components name `Write_succeeded`. `delete_blobs_ignoring_if_not_exists` has the success (every named blob removed) and, since M7.2, `Delete_failed` with any subset of the named blobs removed. The other operations have singleton outcome sets. `list_blobs_by_prefix` is called by the resolution (`root_resolve_list`), the delete and cleanup starts and the remote reader's observe (BC-G5).
`index.latest` has no blob name in the model (H1).

## Open questions

- Which repository types give atomic overwrite and conditional create (A9, RP-R2). Partly answered (M12.2, `steps/M12-2-java-notes.md`): the cloud stores replace the object atomically and protect a resumed read with `BlobVersionMismatchException`; the file store deletes then writes. Still open: whether the file store's failed overwrite should be fixed in the Java (A23, JAVA-17 candidate, Q9). Modelled at the data level by `Blob_Container_Store_Types` (`write_blob_replacing`: `Atomic_replace` gives A23 as the theorem `atomic_replace_guard`, `Delete_then_write` is `write_blob_overwriting`; `write_root_blob`: `Atomic_root` is A15); no system rule is parameterized by it.
- A listing that shows a deleted blob (the extra-name direction of A8/A10) is not modelled; the Java's callers ignore an absent blob on delete, and the strongly consistent stores do not show one.

## Which stores can leave a partial blob (M7.3, Java at the pinned commit)

- `FsBlobContainer.writeBlob` and `writeMetadataBlob(atomic=false)` write straight to the final file, so a failure (or a crash) part-way leaves a truncated blob under its final name. Every blob but the root generation blob and the numeric shard generation is written this way: data blobs (`writeBlob`), `snap-`, `meta-`, index metadata, shard-level `snap-` and the uuid-named shard generation blobs (`ChecksumBlobStoreFormat.write` passes `atomic=false`).
- `writeMetadataBlob(atomic=true)` (`BlobStoreRepository.writeAtomic`: the root generation blob `index-N`, `index.latest`, the numeric shard generation) writes a temporary file and moves it with a hard link that fails if the target exists, so no partial blob appears under the final name. The cloud containers (S3, GCS, Azure) make an object visible only when its upload completes, so they have no partial blob at all.
- `FsBlobContainer.writeBlob` with `failIfAlreadyExists=false` over an existing blob deletes it and writes it again: on the file system an overwrite is not atomic and can leave a missing or partial blob where a complete one stood. M12.2: the window is modelled as a failed read (BC-G2); the destructive failure of the rewrite is excluded by A23 and reported to the coordinator as a Java candidate (the re-run of the finalize writes before it reads the data it adopted).

M7.4 (D105, A17): `land_blob` is the late effect of a create-if-absent write reported failed (used by the root protocol only); the other blob kinds are not modelled landing late.
