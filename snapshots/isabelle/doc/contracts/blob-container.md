# Blob container (BC)

Status: partly modelled (a write has the outcomes success, failure without effect and failure after taking effect, M7.1; the other operations one outcome). Shared object. Per-row status: [status.md](status.md).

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
| `read_blob(name)` | the content, or `No_such_blob` |
| `blob_exists(name)` | present or absent |
| `list_blobs_by_prefix(prefix)` | the set of present names with that prefix; stale views are allowed outside the recovery path (A8) |
| `delete_blobs_ignoring_if_not_exists(names)` | success: every named blob absent afterwards; failure (`Delete_failed`): any subset of the named blobs removed (none, some or all), the rest untouched (M7.2) |

## Events out

None. It is a passive object.

## Guarantees

- **BC-G1 (frame).** An operation changes only the blobs it names. Every other blob keeps its content
  and its presence.
- **BC-G2 (atomic overwrite and read).** An overwriting write is atomic, and a read returns the content
  of one version, never a mixture (A9). The `BlobVersionMismatchException` case is not modelled.
- **BC-G3 (write-once for create-if-absent).** A create-if-absent write of an existing blob does not
  change it, whatever the outcome and whether the existing blob is complete or partial (`write_blob_create_if_absent_exists`).
- **BC-G6 (a partial blob is only a failed create).** A write that leaves a partial blob reports failure and found no blob under the name (`write_blob_store_cases`, `write_blob_failed`); it never changes an existing blob (an overwrite is atomic, A9). Hence no step turns a complete blob into a partial one (`complete_blobs_stay`), and a blob is referenced only after its writer was told success (`written_before_referenced`).
- **BC-G4 (deletion is idempotent).** Deleting an absent blob is not an error and changes nothing, for every outcome. A failed bulk delete has removed some subset of the blobs it was given and no other blob (BC-G1 for every outcome: `delete_blobs_frame`, `delete_blobs_cases`, `delete_blobs_named`, `delete_blobs_only_removes`); only a success guarantees that every named blob is absent (`delete_blobs_absent`).
- **BC-G5 (listing).** In the recovery path the listing is consistent (A8). Elsewhere a listing may be
  any set between the set before and the set after.

## Rely conditions

- **BC-R1 (no external modification).** Nobody outside Elasticsearch writes, deletes or corrupts blobs
  (A1). Discharged by assumption A1.

## Blob name classes

The proofs distinguish these, and every other contract uses the classes:

- **Generated names**: data blobs `__<uuid>`, shard generation blobs `index-<uuid>`, per-index
  metadata blobs `meta-<uuid>`. The name is a fresh UUID chosen by its writer (A3), so the blob is written
  exactly once.
- **Root generation blobs** `index-<generation>`. The name comes from a generation claimed in cluster
  state (RP-G1) and is written with create-if-absent.
- **Derived names**: root `snap-<snapshot uuid>.dat` and `meta-<snapshot uuid>.dat`, shard-level
  `snap-<snapshot uuid>.dat`. The name comes from the snapshot id, written with overwrite allowed
  (JAVA-5, A9). They are safe only while a snapshot id is not reused concurrently (FN-R3).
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
`write_blob_create_if_absent_keeps_content`, `delete_blobs_absent_unchanged`, `delete_blobs_cases`; BC-G2 is how the store is a map),
`Repository_Data.thy` (the blob names, `blob_shard`, `blob_children`, and the kinds), `Repository_Data_Cleanup.thy`
(`restore_read_blob`, `cleanup_blob`). `write_blob_atomic` has the three outcomes (`Write_succeeded` or `Already_exists` with the effect, `Write_failed` with no effect, `Write_failed` with the effect: the ambiguous write); `write_blob` adds the fourth, `Write_failed` with `partial_content` (`Partial_blob_content`) under a name that held no blob (M7.3). The rules of the components name `Write_succeeded`. `delete_blobs_ignoring_if_not_exists` has the success (every named blob removed) and, since M7.2, `Delete_failed` with any subset of the named blobs removed. The other operations have singleton outcome sets. `list_blobs_by_prefix` exists but no rule calls it (BC-G5 is unused until RP-G7).
`index.latest` has no blob name in the model (H1).

## Open questions

- Which repository types give atomic overwrite and conditional create (A9, RP-R2).

## Which stores can leave a partial blob (M7.3, Java at the pinned commit)

- `FsBlobContainer.writeBlob` and `writeMetadataBlob(atomic=false)` write straight to the final file, so a failure (or a crash) part-way leaves a truncated blob under its final name. Every blob but the root generation blob and the numeric shard generation is written this way: data blobs (`writeBlob`), `snap-`, `meta-`, index metadata, shard-level `snap-` and the uuid-named shard generation blobs (`ChecksumBlobStoreFormat.write` passes `atomic=false`).
- `writeMetadataBlob(atomic=true)` (`BlobStoreRepository.writeAtomic`: the root generation blob `index-N`, `index.latest`, the numeric shard generation) writes a temporary file and moves it with a hard link that fails if the target exists, so no partial blob appears under the final name. The cloud containers (S3, GCS, Azure) make an object visible only when its upload completes, so they have no partial blob at all.
- `FsBlobContainer.writeBlob` with `failIfAlreadyExists=false` over an existing blob deletes it and writes it again: on the file system an overwrite is not atomic and can leave a missing or partial blob where a complete one stood. The model keeps A9 (an overwrite is atomic); the Java behaviour that breaks it is the file-system overwrite of a blob a restore or a reader holds, which only a retried finalize of the same snapshot uuid or a stale writer performs. Reported to the coordinator as a note on JAVA-5, not as a new issue.

M7.4 (D105, A17): `land_blob` is the late effect of a create-if-absent write reported failed (used by the root protocol only); the other blob kinds are not modelled landing late.
