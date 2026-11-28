# Restore (RS)

Status: partly modelled (no `RestoreInProgress`, no failed read, no delete to race). Subsystem layer. A read-only subsystem.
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
- **RS-G2 (reads succeed).** If `S` is restorable in the data of the safe generation when the restore starts,
  and `S` is not deleted while the restore is in progress, every read the restore performs finds its blob.
- **RS-G3 (read kinds).** The blobs it reads are the derived-name blobs of `S`, the index metadata blobs of `S`'s
  indices, and the data blobs named by `S`'s shard-level `snap-` blobs. These kinds are disjoint from the kinds the
  finalize cleanup removes (root generation blobs and shard generation blobs).
- **RS-G4 (any number).** Any number of restores may be in progress at once, with each other and with snapshot
  operations, since none writes.
- **RS-G5 (metadata may change).** The metadata blobs of `S` may be replaced by another valid capture between two
  restores of `S` (A9, JAVA-5). That is accepted: it is not a violation.

## Rely conditions

- **RS-R1 (restorable at start).** `S` is restorable in the data of the safe generation once its creation was
  acknowledged. Discharged by: FN-G1, RP-G6.
- **RS-R2 (in use).** While a restore of `S` is in progress, `S` is not deleted. Discharged by: SIP-G7.
- **RS-R3 (no removal of read kinds).** No removal task deletes a blob of the kinds a restore reads while the
  snapshot is in use. Discharged by: DC-G2, DC-G6.
- **RS-R4 (atomic reads).** A9. Discharged by: BC-G2.
- **RS-R5 (safe generation read).** The master reads the data of the safe generation. Discharged by: RP-G8.

## Independence

By RS-G1 a restore commutes with everything that does not remove a blob it reads, which RS-R2 and RS-R3 rule
out for the blobs of its own snapshot.

## Faults and zombies

A failed read has no step in the model yet (no faults, no deletes). With deletes and faults, a read of an absent
blob is a failure outcome and RS-G2 is what says it does not happen for an in-use snapshot. A restore racing a
delete of the *same* snapshot is prevented by SIP-G7, not by the blob layer.

## Existing model

`Restore_Service.thy` (`start_restore`, `start_restore_shards`), the read rules `read_snapshot_info`,
`read_global_metadata`, `read_index_metadata`, `read_shard_snapshot`, `read_data_blob` in
`Blob_Store_Repository_Restore_Reads.thy` (the records `restore_snapshot` and `restore_shard` are in
`Blob_Store_Repository.thy`), the definitions `restorable` and `restorable_data` in `Repository_Data.thy`,
`restore_read_blob` and its disjointness from `cleanup_blob` in `Repository_Data_Cleanup.thy`, the clauses of
`Restore_Invariants.thy` (`restore_snapshot_integrity`, `restore_shard_integrity`), and the theorems
`created_snapshot_restorable` and `restore_reads_succeed`. RS-G1 to RS-G3 are proved; RS-G2 with `delete_started`
empty. The shard-level `snap-` read is of the shard's own `snap-` blob only, so the shard generation blob is not read,
as in the Java.

## Open questions

- The searchable-snapshot read path is not modelled, and neither is the in-use marker: `RestoreInProgress` is replaced by
  one record per shard (`start_restore_shards`). RS-R2 and DC-R3 hold in M2 only because no delete exists (M5).
- The restore reads every stored file: the local diff against the target shard is not modelled, so the model's reads are a
  superset of the Java's. Safe, since RS-G2 covers all of them.
- The snapshot is chosen by id, the Java chooses it by name.
- Whether the Java guards every restore with `RestoreInProgress`, or only those that go through `RestoreService`
  (mounting, recovery from a snapshot).
