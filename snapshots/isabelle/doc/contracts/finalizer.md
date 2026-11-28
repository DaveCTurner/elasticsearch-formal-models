# Finalizer (FN)

Status: partly modelled (one master, no failure). Subsystem layer. Per-row status: [status.md](status.md).

## Java

`BlobStoreRepository.finalizeSnapshot` and `cleanupOldMetadata`, `RepositoryData.addSnapshot`. Called from
`SnapshotsService` (`endSnapshot`). Notes: `steps/M0-java-notes.md` section 2.

## Owns

The blobs it writes (the root and per-index metadata and the root `snap-` blob of one snapshot), the new
`repository_data` it builds, and its cleanup tail.

## The view from outside

An operation that is started when every shard of a snapshot has reported and that ends with the snapshot
published in a committed generation. The master's scheduling layer sees `finalize_start` and later
`finalize_done`.

## Events in

- **`finalize_start(snapshot S, expected generation g)`**: every shard of `S` has reported
  success with a generation (SIP). The shard results are read from the cluster state (the SIP machine keeps them in its
  entries), not carried by the event.

## Events out

- **`finalize_done(S, new safe generation)`**: reported when the new root is committed, **before the cleanup
  runs**.
- **`finalize_failed(S)`**: possibly ambiguous (the root blob may have been written).
- **`cleanup_list(blobs)`**: the list of blobs the cleanup tail removes, fixed at the commit step and emitted after `finalize_done`.
  The tail (see DC) is a separate, later activity that is not the finalizer's.

**Alphabet** (`Boundary_Events.thy`). In: `finalize_request` (`Finalize_start snapshot expected_generation`). Out:
`finalize_response` (`Finalize_done snapshot generation` | `Finalize_failed snapshot`) and `cleanup_request` (`Cleanup_list blobs`). `Finalize_failed` is in the
type and is not taken in the happy path; it is possibly ambiguous (FN-G3), the root blob may have landed. The shard
results of the text above are read from cluster state in the model, not carried by the event.

## Internal steps

Read the repository data of `g` (a blob read). Concurrently and in any order, write root `meta-S.dat`, each
index's metadata blob (deduplicated by identifier: if the existing data already maps the identifier to a blob,
nothing is written and `S` references the earlier snapshot's blob), and root `snap-S.dat`. Compute
`add_snapshot` (local, merged into the next effect). Run the root protocol (RP). After success the cleanup
tail runs (DC).

The model differs in two places. It always writes a fresh index metadata blob and does not deduplicate by identifier
(`get_repository_data` chooses one fresh UUID per index), so a snapshot never references an earlier snapshot's index
metadata blob: the sharing that DC-G6 must handle is not yet in the model. And `add_snapshot` of an id already in the data
does not occur, because `start_snapshot` takes a fresh id (FN-G4 is not modelled).

## Guarantees

- **FN-G1 (publication).** On `finalize_done(S, g'')` the data of generation `g''` contains `S`; it keeps
  every snapshot of the data of `g` with the same shards and references; and every blob it references is
  present: the root and index metadata blobs, `snap-S`, and the shard generation, shard `snap-` and data
  blobs the shard results give. `S` is then restorable and the generation is intact.
- **FN-G2 (write-before-reference).** No generation containing `S` is written before the blobs it references
  are present.
- **FN-G3 (failure leaves orphans only).** If it fails, what it wrote before the root protocol is
  unreferenced, nothing is cleaned up, and the failure does not imply the root blob was not written.
- **FN-G4 (idempotent data).** `add_snapshot` of a snapshot already in the data returns the data unchanged.
- **FN-G5 (cleanup list).** The cleanup tail's list is fixed at the commit step from the old and new data, and
  contains no blob referenced by the new data (DC-G1).

## Rely conditions

- **FN-R1 (shard results).** Every blob a shard result names is present at `finalize_start` and stays so
  until the new root is committed. Discharged by: SH-G1 (present when reported), DC-G2 and SIP-G3 (not removed
  meanwhile).
- **FN-R2 (publication).** The root protocol's contract holds. Discharged by: RP-G1 to RP-G5.
- **FN-R3 (snapshot id not reused).** The id `S` is not recreated, finalized or deleted by another actor
  while this finalize runs, so `meta-S` and `snap-S` are written only by this finalize and the shard snapshots
  of `S`. A duplicate or retried create with the same id after `S` was created and deleted is the retry hazard
  of #167743. Discharged by: SIP-G9 for the current session. **Not discharged across sessions** when an
  ambiguous task ends one session and a retry runs in the next: open obligation.
- **FN-R4 (serial).** No other finalize, delete or cleanup runs on the repository while it publishes.
  Discharged by: SIP-G3, SIP-G4, SIP-G5.
- **FN-R5 (atomic overwrite).** A9, for the derived-name blobs.

## Protected blobs it adds (DC-G2)

The protected set is owned by DC (delete-and-cleanup.md). FN adds, while a finalize is in flight: every blob that the new
`repository_data` it is writing references (the metadata blobs it wrote, `snap-S`, and the shard generation, shard
`snap-` and data blobs of the shard results), from the moment the data is built until the new root is committed.

## Independence

Finalizes of different snapshots are serialised (SIP-G5). The cleanup tail of one finalize may overlap the
next operation, which is why DC-G1 and DC-G3 matter.

## Faults and zombies

A zombie finalizer (old master) writes the metadata blobs with names derived from `S` and may overwrite them
with a valid capture (A9). Its root protocol step fails (CS-G2), so no generation contains its data unless the
claim and write had already happened (RP). A finalize that reports failure may have written the root.

## Existing model

`Blob_Store_Repository.thy` (the `finalize_snapshot` record),
`Blob_Store_Repository_Finalize.thy` (`get_repository_data`, `write_metadata_blob`, `set_safe_generation`'s cleanup
list, `delete_old_metadata_blob`), `Blob_Store_Repository_Write_Index_Gen.thy` (`start_write_index_gen`),
`Snapshots_Service.thy` (`start_finalize_snapshot`), `Repository_Data.thy` (`add_snapshot`, `keeps_snapshots`,
`reachable_blobs`), `Repository_Data_Cleanup.thy` (`cleanup_old_metadata_blobs`), the clauses `operation_integrity`,
`finalize_extends_repository`, `written_data_keeps_finalized`, `cleanup_blobs_removable` and
`cleanup_blobs_superseded`, and the theorems `created_snapshot_restorable` and `no_lost_updates`. FN-G1, FN-G2 and
FN-G5 are proved. FN-G3 and FN-G4 are not modelled. The cleanup tail is a separate record `cleanup_in_flight` that
outlives the finalize and overlaps the next snapshot, with one blob deleted per step.

## Open questions

- FN-R3 across sessions (above): who rules out a stale create retry? This is the #167743 shape.
- `maxSnapshotCount` and the missing-snapshot-details reads are not modelled.
- Index metadata deduplication (above) is a modelling gap that matters for the delete: a delete must not remove an index
  metadata blob that a remaining snapshot shares (DC-G6). It has to be added before or with the delete (M5).
- The finalize context's obsolete shard generations (from clones and replaced statuses) are empty in the model, so the
  cleanup list is the only list the model has (M10, clone).
- The cleanup list is read from the blob at the expected generation (the Java's local `existingRepositoryData`, which is
  the same immutable value). Sound only while FN-R4 holds, so a concurrent finalize or a stale master needs this
  revisited (M7).
