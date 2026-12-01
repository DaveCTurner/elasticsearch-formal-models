# Restore (RS)

Status: modelled as a primary component (`Restore_Snapshot_*`) composed in the system (`System_Restore_Safety`), in two phases: the master's reads (read records, no marker) and the marker task that creates the shards (RS-G6); RS-R2 and RS-R5 rest on the check of the marker task (A26, A13); a read may fail cleanly and ends the run (M12.2: `Read_failed`, `restore_read_fails`); not modelled: the in-use marker as a cluster-state field (it is the event `Restore_marker_sent`, joint with SIP's `RestoreInProgress`), searchable snapshots. Subsystem layer. A read-only subsystem.
Per-row status: [status.md](status.md).

## Java

`snapshots/RestoreService.restoreSnapshot` (the master side), `BlobStoreRepository.restoreShard` and
`repositories/blobstore/FileRestoreContext` (the data-node side). Notes: `steps/M0-java-notes.md` section 5.

## Owns

Its own in-flight records, and the `RestoreInProgress` entry that marks a snapshot as in use. It writes no blob.

## The view from outside

An operation that is started for one snapshot in the safe generation's data and either reads everything it needs
or fails. From the repository's side it is a set of reads, from the cluster's side an in-use marker.

## Events in

- **`restore_start(snapshot S, indices, include_global_state)`**.

## Events out

- **`restore_result`**, success or failure.
- `restore_in_use(S)` / `restore_finish(S)`, a marker in cluster state (SIP-G7).

**Alphabet** (`Boundary_Events.thy`). Out: `restore_marker` (`Restore_in_use snapshot` | `Restore_finish snapshot`).
The restore request and `restore_result` are not boundary events between subsystems of the model and have no type
yet; their failure outcome is added with the restore contract machine.

## Internal steps

In the order of the Java: the master reads the repository data of the safe generation (RP-G8), resolves the snapshot,
reads the root `snap-S.dat`, optionally the root `meta-S.dat`, and for each requested index the
`indices/<index id>/meta-<blob id>.dat` found through `index_meta_data_generations`. Each data node then reads the
shard-level `snap-S.dat` of its shard and the non-virtual data blobs it names, concurrently and in any order.
**It does not read the shard generation blob.** Virtual `v__` files are never stored.

## Guarantees

- **RS-G1 (read-only).** It writes and deletes nothing, and changes no cluster-state field except its own in-use
  marker.
- **RS-G2 (reads succeed).** If `S` is restorable in the data of the safe generation when the marker task runs,
  and `S` is not deleted while the restore is in progress, every read the restore performs finds its blob, or fails cleanly while a finalize rewrites the metadata of `S` (the file store's overwrite window, `BlobVersionMismatchException`; M12.2). A failed read ends the run (`restore_read_fails`, `restore_finish_guarantee`); the guarantee proved is that the next read's blob is present (`rs_g2_read_finds_blob`), not that the read returns.
- **RS-G3 (read kinds).** The blobs it reads are the derived-name blobs of `S`, the index metadata blobs of `S`'s
  indices, and the data blobs named by `S`'s shard-level `snap-` blobs. These kinds are disjoint from the kinds the
  finalize cleanup removes (root generation blobs and shard generation blobs).
- **RS-G4 (any number).** Any number of restores may be in progress at once, with each other and with snapshot
  operations, since none writes.
- **RS-G5 (metadata may change).** The metadata blobs of `S` may be replaced by another valid capture between two
  restores of `S` (A9, JAVA-5). That is accepted: it is not a violation. In the model a replacement is a rewrite of the same content (A22, `metadata_clear`), and the window makes a read fail (BC-G2).

## Rely conditions

- **RS-R1 (restorable at the marker).** `S` is restorable in the data of the safe generation once its creation was
  acknowledged. Discharged by: FN-G1, RP-G6.
- **RS-R2 (in use).** While a restore of `S` is in progress, `S` is not deleted, and a restore of a snapshot that a delete entry covers is refused.
  The in-use rule: SIP's `delete_request_allowed` refuses a delete of a snapshot with a restore, and `start_restore` refuses a restore of a snapshot of a started or waiting
  delete, in the same cluster state, so at most one succeeds. Discharged by: SIP-G7 (system: `link_delete_targets`, `link_restores`).
  **Java gap (JAVA-9, D17), modelled in M18.1:** the Java's master reads the data before the task that sets the marker. The restore has two phases: a read record (`restore_reads`, no marker, no footprint) and the marker task (`restore_start_shards`, which creates the shards and sends the marker in one step, `RestoreService.java:2612, 2640-2649`). The composition's check `restore_task_checks` (A26) is the fix; the unfixed task would create shards for stale data (`steps/M18-1-java-notes.md`).
- **RS-R3 (no removal of read kinds).** No removal task deletes a blob of the kinds a restore reads while the
  snapshot is in use. Discharged by: DC-G2, DC-G6.
- **RS-R4 (whole contents or a clean failure).** A read returns the content of one version of the blob or fails; it never returns a mixture. Was A9 (atomic reads), restated in M12.2. Discharged by: BC-G2 (`restore_read_iff`, `restore_read_fails`).
- **RS-R5 (safe generation read).** The data a restore resolves its snapshot in is the data of the safe generation *at the step that records the restore*, the marker task. In the component the generation of `restore_start` is a parameter; the system fixes it by the marker task's check `restore_task_checks` (A26; D68 removed its equality conjunct because the register and the safe generation never differ). RP-G8 says only that the master's *read* is of the safe generation; a read that is one commit behind by the time the marker task runs is JAVA-9. The check is the assumed Java fix: the unfixed task is not a rule of the model (argued from the Java, `steps/M18-1-java-notes.md`), and a restore whose data fails the check stays a read record. Discharged by: RP-G8 and the check (assumptions A26, A13).
  **M17.1:** the restore's read is the repository object's view (`RestoreService.java:402`, `Repository_View.view_reads`). The view's data is the safe data exactly when its generation is the register's (`view_restore_start_safe`, RV-R3), and the Java compares nothing at the marker, so the guard stays assumed; the view shows it is only ever a lower generation, never ahead of the store.

## Independence

By RS-G1 a restore commutes with everything that does not remove a blob it reads, which RS-R2 and RS-R3 rule
out for the blobs of its own snapshot.

## Faults and zombies

A read may fail (`restore_read_fails`) and ends the run; a read of an absent blob is the failure outcome of JAVA-9, and
RS-G2 (`restore_started_no_missing_object`) is what says it does not happen for a restore whose marker is set. A read of the
master before the marker (a read record) is not protected, and no theorem covers it: it can find a blob missing, which ends the
read record with no shard (`restore_read_abandoned`). A restore racing a
delete of the *same* snapshot is prevented by SIP-G7, not by the blob layer.

## Existing model

`Restore_Snapshot_Contract` (`restore_local` with the read records `restore_reads` and the restores with a marker `restore_runs`; the steps `restore_start`,
`restore_read_snapshot_info`, `restore_read_global_metadata`, `restore_read_index_metadata`, `restore_read_abandoned`, the marker task `restore_start_shards`, the shard rules,
`restore_step`, the footprint `restore_protects`), `Restore_Snapshot_Rely`, `Restore_Snapshot_Steps`, `Restore_Snapshot_Guarantees` (RS-G1 to RS-G5), the definitions `restorable` and
`restorable_data` in `Repository_Data.thy`, `restore_read_blob` and its disjointness from `cleanup_blob` in `Repository_Data_Cleanup.thy`. In the system: the rule `restore_marker`
with `restore_task_checks` (`System_Steps`), `System_Restore_Links`, `System_Restore_Safety` (the use-case theorems, RS-G6), lifted in `Repositories_Headline`. The shard-level `snap-`
read is of the shard's own `snap-` blob only, so the shard generation blob is not read, as in the Java.

## Open questions

- The searchable-snapshot read path is not modelled, and neither is the in-use marker as a cluster-state field: `RestoreInProgress` is the record of `restore_runs`
  and the event `Restore_marker_sent`. RS-R2 and DC-R3 are discharged at the system layer with deletes.
- The master's reads before the marker are unprotected and no theorem covers them (a read record may find a blob missing and ends); the unfixed task of JAVA-9 is argued, not modelled.
- The restore reads every stored file: the local diff against the target shard is not modelled, so the model's reads are a
  superset of the Java's. Safe, since RS-G2 covers all of them.
- The snapshot is chosen by name in the data read (`restore_start` guard `snapshot \<in> snapshots repository_data`).
- Whether the Java guards every restore with `RestoreInProgress`, or only those that go through `RestoreService`
  (mounting, recovery from a snapshot).

## Assumptions and Java issues this contract depends on (M6-C)

A9 (RS-R4, RS-G5: metadata blobs are replaced by another valid capture; since M12.2 a read that overlaps the replacement may fail, and A23 keeps a failed overwrite from destroying the blob), **JAVA-9** (a restore reads the data of the master's safe generation before it sets the in-use marker; encoded as the marker task's check `restore_task_checks`, A26; the unfixed task's failure is argued, not modelled), A3 and JAVA-8 (RS-R3 through the delete's protected set). The use-case theorems `restore_reads_present_blobs` and `restore_footprint_present_and_kept` hold for the executions in which the guard holds.

## Faults (M7.1)

A restore starts only when `pending = generation` (A13, `restore_task_checks`; JAVA-13 candidate, question Q4): an ambiguously failed delete leaves its root blob above the safe generation, and the adoption of that blob would drop an index under a restore that started on the old data. `link_restore_rows` and the restore rows of unresolved data (`link_unresolved_rows`) say that a running restore's snapshot and rows are in every adoptable data.

## M18.1: a restore never fails for a missing object

- **RS-G2 (strengthened).** A restore whose marker is set never finds an object missing: every blob its next step reads is present. Proved: `System_Restore_Safety.restore_started_no_missing_object` (lifted: `repositories_restore_started_no_missing_object`), from the footprint (`restore_reads_present_blobs`). The residual is the failed read of a blob being overwritten (A23, JAVA-17: `restore_read_fails`), not a missing object.
- **RS-G6 (fails before any shard is created).** No entry of `restore_runs` (no shard restore, no marker) is created unless the marker task's check passed: the data of the restore is the data at the safe generation, `pending = generation`, the snapshot is in it. Proved: `restore_shards_only_after_task_check`. A restore whose master read stale data stays a read record in `restore_reads`; a read of the master that fails there ends it (`restore_read_abandoned`), with no marker and no shard.
- **RS-R1 (restorable at the marker).** The guard of `restore_start_shards` (the snapshot is restorable in the data the master read) is implied by the check: `restore_task_check_restorable`.
- **RS-R2 and RS-R5.** RS-R2 is discharged as before (SIP-G7 at the marker). RS-R5 is the check (A26); A13 is its `pending = generation` half. The window between the master's reads and the marker is not covered by RS-R2 (no marker yet): reads there are unprotected, which is JAVA-9.
