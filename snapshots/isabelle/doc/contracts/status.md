# Contract status

One table per contract, one row per guarantee `XX-G<n>` and rely condition `XX-R<n>`. Rows are never deleted. The
theories are cited at the commit tagged `m2` plus the removal of `index.latest` (H1); the theory names are those of
the split made in M2-R. The review that last changed a table is named in its heading.

Status values (CONTRACT-REVIEW.md): **not modelled**, **stated** (a definition or clause says it, not proved),
**proved** (a lemma or theorem), **discharged** (rely conditions: the named discharger is itself proved or
assumed), **assumed** (an assumption A1 to A10 or a Java change, JAVA-6 or JAVA-8), **contradicted**.

**By construction** in a note means the status holds only because M2 has one master, one snapshot in progress at a
time, a reliable blob store (no fault outcomes), no zombie and no delete of a snapshot. Such a row stops holding for
free when the milestone named in the note adds the thing that was missing. The list of them is at the end.

## BC, blob container (M2-C)

| Id | Status | Evidence | Note |
| --- | --- | --- | --- |
| BC-G1 | proved | `Blob_Container`: `write_blob_frame`, `write_blob_frame_exists`, `delete_blobs_frame` | |
| BC-G2 | assumed | A9. In the model the store is a map from name to one content, so a write replaces it in one step and a read sees one version (`write_blob_overwrite`, `read_blob_after_write_blob`) | By construction. Torn reads and `BlobVersionMismatchException` are not modelled. |
| BC-G3 | proved | `write_blob_create_if_absent_exists`, `write_blob_create_if_absent_keeps_content` | |
| BC-G4 | proved | `delete_blobs_absent`, `delete_blobs_absent_unchanged` | |
| BC-G5 | stated | `list_blobs_by_prefix` and `list_blobs_by_prefix_response` in `Blob_Container` | No rule lists a prefix (RP-G7 and the recovery paths are not built), so the guarantee is unused. Needed from the milestone that builds RP-G7 and RR. |
| BC-R1 | assumed | A1 | |

The fault outcomes of the table in the contract (failed without effect, took effect but reported failure, partial
blob, partial delete) have no model yet: every operation has one outcome.

## CS, cluster state (M2-C)

| Id | Status | Evidence | Note |
| --- | --- | --- | --- |
| CS-G1 | stated | `Cluster_State`: `set_pending_generation_task`, `set_safe_generation_task`, `create_snapshot_task`, `report_shard_success_task`, `complete_snapshot_task`; each model rule applies one task as one step | Atomicity is how the rules are written. Nothing proves linearizability, and nothing needs to: there is one master. |
| CS-G2 | not modelled | none | No master session, no zombie master. The preconditions of the tasks exist (`set_safe_generation_task` checks `generation` and `pending`) and never fail on a reachable state (`operation_generations`). M7 (zombies). |
| CS-G3 | not modelled | none | Tasks are never ambiguous. M7. |
| CS-G4 | not modelled | none | The data node reads the state directly (`start_snapshot_shard`, `report_shard_generation`). Stale views come with the zombie data node (M7 with the zombie data node, M9). |
| CS-G5 | not modelled | none | Deferred on purpose (JAVA-7). |

## SIP, snapshots in progress (M2-C)

| Id | Status | Evidence | Note |
| --- | --- | --- | --- |
| SIP-G1 | stated | `start_snapshot_shard` starts a shard only when its status is `Shard_init` and it has no record; `in_progress_integrity` (one snapshot in progress) | By construction: nothing is queued. M5 and M6 (concurrent snapshots, queueing). |
| SIP-G2 | stated | `Snapshots_Service.start_snapshot` (`initial_shard_statuses`: the generation the data of the safe generation records, or `_new`); `in_progress_integrity` proves that generation blob complete | By construction: the predecessor is always finalized, so the generation is read from safe data. The hand-over from a predecessor still in flight is M6. |
| SIP-G3 | not modelled | none | No delete exists. Rely conditions that cite it hold by construction (below). M5. |
| SIP-G4 | not modelled | none | No repository cleanup operation. The finalize cleanup tail overlaps the next snapshot by design (`cleanup_in_flight` is a separate record), which the contract's Open questions already ask about. The repository cleanup operation is M10. |
| SIP-G5 | stated | `in_flight` is an option: one finalize at a time, one `write_index_gen` | By construction. Re-basing of `repositoryStateId` is not modelled because no other operation exists (`TRACEABILITY.md`, `set_safe_generation`). M5, M6. |
| SIP-G6 | not modelled | none | No node failure, no late or duplicate result. `report_shard_generation` accepts a report for a `Shard_init` status with a record and does not check the node. M9. |
| SIP-G7 | not modelled | none | `RestoreInProgress` is not modelled (`TRACEABILITY.md`, `start_restore_shards`). `delete_started` is empty. M5 with the delete. |
| SIP-G8 | not modelled | none | No `FAILED`, `ABORTED`, `MISSING` status (`shard_snapshot_status` has `Shard_init` and `Shard_success`). M6 (abort), M9 (failure). |
| SIP-G10 | not modelled | none | No guarantee in the model says nothing waits for a finalize tail, but the model runs a snapshot over a pending tail (`cleanup_in_flight` is outside `in_flight`). Added after the M2 review (accepted cut-point change). |
| SIP-G9 | stated | `start_snapshot` requires the snapshot id absent from the data of the safe generation, from `finalized` and from those in progress (A3, JAVA-8) | Ids and names: the name is not that of a snapshot in the safe data or in progress (`SnapshotNameAlreadyInUseException`); names are unique in every written generation's data (`repository_data_consistent`). |
| SIP-R1 | discharged | SH-G1 proved: `in_progress_integrity` (a `Shard_success` status has complete shard `snap-` and generation blobs) | |
| SIP-R2 | discharged | FN-G1 proved for finalize. `delete_done` has no model | The delete half is M5. |
| SIP-R3 | discharged | CS-G1 stated, CS-G2 not modelled | By construction (one master). M7. |

## SH, shard snapshotter (M2-C)

| Id | Status | Evidence | Note |
| --- | --- | --- | --- |
| SH-G1 | proved | `Integrity_Invariants`: `shard_snapshot_integrity` (`shard_position_integrity` at each position, `Report_shard_generation`: generation and `snap-` blobs complete), `in_progress_integrity`; `Shard_Generation_Invariants`: `shard_generation_invariant` (`shard_snapshots_listed`, `shard_generation_sound`); `Repository_Data`: `restorable` | The generation blob is a map from snapshot name to files: the new blob is the history plus an entry for `S` keyed by `S`'s name (`write_shard_generation_blob`), and the lower bound is per snapshot (`shard_snapshots_listed`, an inclusion). The shard-state identifier is not modelled. |
| SH-G2 | proved | `Integrity_Invariants`: `shard_record_own_shard`; `System`: `shard_step_frame`; `Repository_Data`: `blob_children_own_shard`; `Safety`: `blobs_never_overwritten`; `Generation_Invariants`: `uuids_used` | The shard rules have no delete step, so "its only deletes" is empty. `snap-S` is written with overwrite allowed and `blobs_never_overwritten` shows its target is absent (one snapshot of a shard at a time). |
| SH-G3 | not modelled | none | No failure outcome of a write, no failure report, no delete of uploaded blobs. The orphan `index-g'` blob has no run that leaves it. M7 (faults). |
| SH-G4 | proved | `System.shard_step_frame` (a step changes one key's record, blobs with `blob_shard = Some key`, that shard's status) | Only the half about different shards. Two snapshots of one shard, and a zombie with its replacement, do not exist (one snapshot at a time, no zombie). |
| SH-G5 | stated | `read_shard_generation` reads only `index-<generation>` and no other shard rule reads a blob | No lemma. Stated by the rule definitions. |
| SH-R1 | discharged | DC-G2 proved for the finalize cleanup: `Protection_Invariants`: `cleanup_blobs_removable`, `protected_blobs` (statuses' and records' generation blobs, the data of the safe generation); data blobs and `snap-` blobs are not of cleanup kind (`restore_read_blob_not_cleanup_blob`) | By construction for SIP-G3: no delete exists. The delete half is M5 (the contract's DC-G2 protected set must then cover the history files of in-flight records, see delete-and-cleanup.md). |
| SH-R2 | discharged | SIP-G1, SIP-G2 | By construction (one snapshot in progress). M6. |
| SH-R3 | assumed | A3, JAVA-8; `start_snapshot` takes a fresh id | Across sessions it is not discharged (FN-R3). M7. |
| SH-R4 | assumed | A9, BC-G2 | By construction. |
| SH-R5 | assumed | A3; `uuids_used` records every generated UUID and rules choose outside it | |

## FN, finalizer (M2-C)

| Id | Status | Evidence | Note |
| --- | --- | --- | --- |
| FN-G1 | proved | `Integrity_Invariants`: `operation_integrity`, `safe_generation_intact`; `Restore_Invariants`: `finalize_extends_repository`, `protocol_extends_data`; `Repository_Data`: `keeps_snapshots`, `add_snapshot_keeps_snapshots`; `Safety`: `repository_never_corrupted`, `created_snapshot_restorable`, `no_lost_updates` | |
| FN-G2 | proved | `operation_integrity` at the positions of `Write_index_gen` (`protocol_integrity`: every blob the data references is present or the write is of the root itself) | Same statement as RP-G3. |
| FN-G3 | not modelled | none | No failure of any write. M7. |
| FN-G4 | not modelled | none | Idempotency of `add_snapshot` is not modelled: the id is fresh (`in_progress_not_in_repository`) so the case never occurs (`TRACEABILITY.md`, `start_write_index_gen`). Needed for MT-G1 (M11). |
| FN-G5 | proved | `Protection_Invariants`: `cleanup_blobs_removable`, `cleanup_blobs_superseded`; the list is fixed in `set_safe_generation` (`Repository_Data_Cleanup`: `cleanup_old_metadata_blobs`) | Holds as written. The list is fixed at the commit step and never recomputed. The finalize context's obsolete generations (clones) are empty. |
| FN-R1 | discharged | SH-G1 proved; DC-G2 (finalize cleanup) proved; SIP-G3 by construction | The delete half is M5. |
| FN-R2 | discharged | RP-G1 to RP-G5 (all proved for one master) | |
| FN-R3 | assumed | A3, JAVA-8 | Not discharged across sessions: open obligation (MT-G4). |
| FN-R4 | discharged | SIP-G5 by construction | M5, M6. |
| FN-R5 | assumed | A9 | |

## RP, root protocol (M2-C)

| Id | Status | Evidence | Note |
| --- | --- | --- | --- |
| RP-G1 | proved | `set_pending_generation_task` takes `pending + 1`; `Generation_Invariants`: `generation_invariant` (`generation_at_most_pending`, the claim clauses); `Safety`: `pending_generation_at_least_generation` | The model reads `pending` from the cluster state. The Java reads the repository object's cached field (JAVA-6), so the model is stronger than the Java here. |
| RP-G2 | proved | `Safety`: `index_blobs_write_once` (`no_index_blob_overwrite`); `Blob_Container`: `write_blob_create_if_absent_keeps_content` | A write below `pending` never happens: `generation_invariant`. |
| RP-G3 | proved | `Integrity_Invariants`: `operation_integrity` at `Write_index_blob` | |
| RP-G4 | stated | `set_safe_generation_task` (requires `generation = expected`, `pending = new`; sets both, applies the state filter) | The rejection of a superseded write is never exercised: `operation_generations` shows the check passes on every reachable state. Re-basing is not modelled. M7. |
| RP-G5 | proved | `Safety`: `repository_never_corrupted`, `repository_never_marked_corrupted`, `generation_monotonic`, `generation_read_never_decreases`, `pending_generation_at_least_generation` | One master. `reset_step` is empty: the Java's reset paths (unknown generation, best-effort) are not modelled. |
| RP-G6 | proved | `Safety`: `no_lost_updates`; `Restore_Invariants`: `written_data_keeps_finalized`; `Snapshot_Immutability`: `finalized_snapshots_immutable` | One master. A zombie breaks the proof (M2.5 report). `delete_started` is empty, so the delete premise holds vacuously. |
| RP-G7 | not modelled | none | Required Java change (JAVA-6, assumed once built). M7. |
| RP-G8 | stated | the master reads `index-<safe generation>` (`get_repository_data`, `Safety.readable_generations`) | **Substantive difference.** The contract says every generation an outside reader can read is *intact*. The model proves the safe generation intact, and for older written generations only that every finalized snapshot's restore blobs stay present (`Safety.finalized_snapshot_blobs_present`): the finalize cleanup removes obsolete shard generation blobs, so an old root can reference an absent blob. Text of RP-G8 corrected. Outside readers and listing are not modelled (M8). |
| RP-R1 | discharged | CS-G1 stated, CS-G2 not modelled | By construction (one master). M7. |
| RP-R2 | discharged | BC-G3 proved | Plus the assumption that every repository type has create-if-absent. |
| RP-R3 | discharged | FN-G2 proved; DC-G1, DC-G2 proved for the finalize cleanup | The delete half (DC-G1 for a delete) is M5. |
| RP-R4 | discharged | `cleanup_blobs_superseded` (listed roots are below the safe generation, which only grows) | |
| RP-R5 | discharged | SIP-G5 by construction | M5, M6. |
| RP-R6 | assumed | A8 | Unused until RP-G7. |
| RP-R7 | discharged | CS-G3 not modelled | By construction (no ambiguity). M7. |

## DC, delete and cleanup (M2-C)

Only the finalize cleanup tail exists. DC-G3 to DC-G6 concern the snapshot delete, which is not built (M5).

| Id | Status | Evidence | Note |
| --- | --- | --- | --- |
| DC-G1 | proved | `Protection_Invariants`: `cleanup_blobs_removable` (listed blobs are of cleanup kind and not protected) | For the finalize cleanup only. The "in-flight operation's data" half is `protected_blobs`. Delete: M5. |
| DC-G2 | proved | `protected_blobs`, `cleanup_blobs_removable`, `cleanup_blobs_superseded`, `Repository_Data_Cleanup`: `restore_read_blob_not_cleanup_blob`, `Safety.finalized_snapshot_blobs_never_change` | For the finalize cleanup only. The protected set is built for blobs of cleanup kind (root and shard generation blobs): it does **not** cover data blobs, which a snapshot may reuse. Text added. Delete: M5. |
| DC-G3 | stated | `set_safe_generation` creates the cleanup record in the commit step, `delete_old_metadata_blob` removes one blob per step later | Finalize cleanup only. The report of completion precedes the removals by construction of the record. |
| DC-G4 | not modelled | none | No delete. M5. |
| DC-G5 | not modelled | none | `delete_started` is empty. M5. |
| DC-G6 | not modelled | none | No delete. The note of the M2.2 report (a data blob is named by several snapshots) is the shape. M5. |
| DC-G7 | stated | no reader reads a root other than the safe one (`readable_generations`) | **Holds as written but is exercised only for the master.** The finalize cleanup deletes `index-<expected - 1 .. new - 1>` at once and no model reader minds. It becomes a real claim at RR (M8). JAVA-3 was extended. |
| DC-R1 | discharged | SIP-G3, SIP-G4 not modelled | By construction (no delete). M5. |
| DC-R2 | discharged | RP-G4 stated | The finalize cleanup is created in the commit step. |
| DC-R3 | discharged | SIP-G7 not modelled; RS-G3, `restore_read_blob_not_cleanup_blob` for the finalize cleanup | By construction. M5. |
| DC-R4 | assumed | A3, JAVA-8 | Not discharged across sessions (FN-R3). |
| DC-R5 | discharged | BC-G4 proved | |
| DC-R6 | assumed | A3 | |

## RS, restore (M2-C)

| Id | Status | Evidence | Note |
| --- | --- | --- | --- |
| RS-G1 | proved | the restore rules (`Blob_Store_Repository_Restore_Reads`) only read: `read_blob_store` and the store is unchanged by every restore step (`system_step_keeps_read_blobs` is stated for all steps) | `RestoreInProgress` is not modelled, so the in-use marker is not written. |
| RS-G2 | proved | `Safety`: `restore_reads_succeed`, `created_snapshot_restorable`; `Repository_Data_Cleanup`: `restorable_data_keeps_read_blobs`, `store_keeps_read_blobs` | With `delete_started` empty. |
| RS-G3 | proved | `Repository_Data_Cleanup`: `restore_read_blob`, `cleanup_blob`, `restore_read_blob_not_cleanup_blob` | |
| RS-G4 | stated | `restore_snapshots_in_flight` and `restore_shards_in_flight` are sets of records | Stated by the representation. No lemma. |
| RS-G5 | assumed | A9, JAVA-5 | By construction: contents of derived-name blobs are abstract (`Snapshot_Immutability`). |
| RS-R1 | discharged | FN-G1, RP-G6 proved | |
| RS-R2 | discharged | SIP-G7 not modelled | By construction (no delete). M5. |
| RS-R3 | discharged | DC-G2 proved for the finalize cleanup, DC-G6 not modelled | The delete half is M5. |
| RS-R4 | assumed | A9, BC-G2 | By construction. |
| RS-R5 | discharged | RP-G8 stated (the master reads the safe generation) | |

## RR, remote reader (M2-C)

Not built. No actor, no `observe`, no rule.

| Id | Status | Evidence | Note |
| --- | --- | --- | --- |
| RR-G1 | not modelled | none | M8. |
| RR-G2 | not modelled | the nearest facts: `Safety.finalized_snapshot_blobs_present`, `no_lost_updates` | M8. |
| RR-G3 | not modelled | none | Atomic reads and write-once names are the ingredients (`blobs_never_overwritten`). M8. |
| RR-G4 | not modelled | the written-generation ghost `written_repository_data`, `written_data_keeps_finalized` | M8. The ghost is what `observe` ranges over. |
| RR-R1 | discharged | RP-G6 proved | |
| RR-R2 | not modelled | RP-G7 not modelled | Required Java change (JAVA-6). M7 builds RP-G7. |
| RR-R3 | not modelled | DC-G4, DC-G1, DC-G6 | Delete: M5. |
| RR-R4 | not modelled | DC-G7 stated | M8. |
| RR-R5 | assumed | A9, BC-G2 | |
| RR-R6 | not modelled | FN-G1 proved, DC-G2 proved | Both hold in M2; the rely condition has no reader yet. |

## MT, master takeover (M2-C)

Not built (M11). The Java has not been read for it.

| Id | Status | Evidence | Note |
| --- | --- | --- | --- |
| MT-G1 | not modelled | FN-G4 not modelled | M11. |
| MT-G2 | not modelled | none | |
| MT-G3 | not modelled | none | |
| MT-G4 | not modelled | none | Not guaranteed by the Java (JAVA-8). |
| MT-G5 | not modelled | none | |
| MT-G6 | not modelled | none | Deferred on purpose (JAVA-7). |
| MT-R1 | not modelled | CS-G3 not modelled | |
| MT-R2 | not modelled | RP-G7 not modelled | |
| MT-R3 | not modelled | SIP, CS-G1 | |
| MT-R4 | assumed | A8 | |

## Rely conditions discharged by construction of the model

These are the rows that M5 and M6 (and M7 for the fault ones) stop discharging for free:

- SH-R1, FN-R1, RP-R3, RS-R3: the delete half. No delete runs, so SIP-G3 and DC-G1 to DC-G6 are not needed. M5.
- SH-R2, FN-R4, RP-R5: serialisation (SIP-G1, SIP-G2, SIP-G5). One snapshot in progress, one `in_flight`. M5 (delete
  excludes work), M6 (concurrent snapshots, queueing).
- DC-R1, DC-R3, RS-R2, SIP-G7: no delete and no `RestoreInProgress`. M5.
- RP-R1, RP-R7, SIP-R3, CS-G1 to CS-G4: one master, no ambiguity, no session. M7.
- BC-G2, SH-R4, FN-R5, RS-R4, RR-R5 (A9): a store that is a map of whole contents. M7 (faults).
- SH-G1 and the cleanup and finalize guarantees hold with no failure outcome of any blob operation. M7.
