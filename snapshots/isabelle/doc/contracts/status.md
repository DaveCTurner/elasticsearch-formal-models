# Contract status

One table per contract, one row per guarantee `XX-G<n>` and rely condition `XX-R<n>`. Rows are never deleted. The
theories are cited at the commit tagged `m2` plus the removal of `index.latest` (H1); the theory names are those of
the split made in M2-R. The SIP table is cited at the end of M3 (`Snapshots_In_Progress*.thy`, and the M3.1 names in the repository data). The review that last changed a table is named in its heading. After M4 the SH, RP and FN tables cite the **components** first (`Shard_Snapshotter_*`, `Root_Protocol_*`,
`Finalizer_*`, built over their own state, no monolith theory) and the monolith second, as `Monolith:` evidence. A `discharged` status in those tables still refers to the monolith (by
construction); the component-level conjuncts and their dischargers are in the notes, and **no rely condition is marked discharged by a component**: that is the composition's job (M5.4).

Status values (CONTRACT-REVIEW.md): **not modelled**, **stated** (a definition or clause says it, not proved),
**proved** (a lemma or theorem), **discharged** (rely conditions: the named discharger is itself proved or
assumed), **assumed** (an assumption A1 to A10 or a Java change, JAVA-6 or JAVA-8), **contradicted**.

**By construction** in a note means the status holds only because M2 has one master, one snapshot in progress at a
time, a reliable blob store (no fault outcomes), no zombie and no delete of a snapshot. Such a row stops holding for
free when the milestone named in the note adds the thing that was missing. The list of them is at the end.

## System (M5.5, M5.6)

The components are composed in `System_State`, `System_Views`, `System_Steps` and `System_Frame`. `System_Closure.system_closure` proves that every step of the system, from a reachable
state in which every component's guarantee holds, preserves every component's guarantee, **given the obligations that remain** in the locale of `System_Obligations`. `system_guarantee_holds`
is the consequence for every reachable state. The closure is **not yet unconditional**.

Discharged at the system layer by M5.6 (theorems `obligation_<component>_<conjunct>` in `System_Discharge`, from `System_Writers.system_step_store` and the removal guarantee `system_dc_g2`):
SH-R1 (`shard_history_stays`), the confinement part of SH-R3 (`shard_confined`, after the weakening of D19/D20), SH-R5 (`shard_fresh`), the marker conjuncts of SH-R2/R3 (`shard_markers`, from the
publication fact below and the protected marker blobs), RP-R1 to RP-R5 (all six conjuncts), FN-R1 to FN-R5 (all six), DC-R1 and the write-once and freshness conjuncts of the delete, RS-R3 and RS-R4.

Still hypotheses (locale `system_obligations`): `obligation_marker_published` (SH-R3 for a new marker: a fresh snapshot id with no shard-level blob, and an intact generation blob, JAVA-8),
`obligation_removal_listed_blobs_unprotected` (DC-R4, DC-G2), `obligation_removal_container_blobs_unprotected` and `obligation_removal_containers_unwritten` (DC-R6, DC-G6, A3 for index ids),
and the two list-emission facts (`obligation_removal_finalize_list_unprotected`, `obligation_removal_delete_list_unprotected`, unused by the closure). The rows SH-R3, FN-R3, DC-R4 and DC-R6
below keep their status for this reason. They all need one live-set invariant (D20). M5.7 did not reach it: it encoded A3 for snapshot ids (`system_created`, guard of `sip_alone`) and found JAVA-10
(index id reuse while a delete drops the container, assumption A11, not yet a guard). No rely row changed status; DC-R4 and DC-R6 now cite A3 (encoded) and A11 (open), `steps/M5-7-report.md`.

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

## SIP, snapshots in progress (M3-C)

Two models implement it. The **SIP machine** (`Snapshots_In_Progress*.thy`, M3.4) is blob-free, is its own contract and proves the
rows marked below. It is **not connected to the monolith** (the system of M2, one snapshot in progress), on which every other
contract is still proved. Rows say where each holds; no rely condition of another contract is marked discharged by the machine
until the system layer uses it (M6).

| Id | Status | Evidence | Note |
| --- | --- | --- | --- |
| SIP-G1 | proved | `Snapshots_In_Progress_Guarantees`: `sip_g1_one_active_shard_snapshot` (`shard_queueing`, `Snapshots_In_Progress_Queueing`; preserved by `queueing_preserved`) | In the SIP machine, for the statuses `Shard_init`, `Shard_success`, `Shard_queued`. In the monolith it is by construction (`start_snapshot_shard`, `in_progress_integrity`). Other shard statuses (waiting, paused, failed, aborted, missing) are M6.4 and M7. |
| SIP-G2 | proved | `Snapshots_In_Progress_Guarantees`: `sip_g2_generation_hand_over` (`generation_hand_over`, `Snapshots_In_Progress_Commit`) | In the SIP machine: the marker's generation is the latest completed shard generation before it, else the repository's. In the monolith by construction (`start_snapshot`, `initial_shard_statuses`). |
| SIP-G3 | proved | `Snapshots_In_Progress_Guarantees`: `sip_g3_delete_excludes_work` (`delete_excludes_work`, `Snapshots_In_Progress_Exclusion`) | **Contract text corrected**: it holds for an *executing* (`STARTED`) delete only; a `WAITING` delete queues nothing (Java, `SSU.shards`). The clause that a delete starts only when nothing writes is the guards of `delete_snapshots_new_entry` and `start_ready_deletions`. The abort of an in-progress target is not modelled. A request that a `STARTED` delete already covers is a no-op in the machine (`delete_snapshots_covered`, M5.1), as in the Java; a partly covered request still makes or joins a `WAITING` entry that repeats the covered targets, as in the Java. |
| SIP-G4 | proved | `Snapshots_In_Progress_Guarantees`: `sip_g4_cleanup_excludes_everything`, `cleanup_not_with_write` | **Contract text corrected**: the cleanup is rejected unless no snapshot entry and no delete entry exists; it does not look at the write slot (the slot is then idle or choosing, which is derived). In the SIP machine only. The repository cleanup operation itself is M10. |
| SIP-G5 | proved | `Snapshots_In_Progress_Guarantees`: `sip_g5_one_root_writer` (`write_slot_exclusion`, `operations_expect_safe_generation`) | In the SIP machine: one write in the slot, expecting the safe generation, every entry re-based to it by the commit steps. The re-basing is `BlobStoreRepository`'s work in the Java; the model gives it to SIP's commit steps (cut-point note in M3-C-report). In the monolith: `in_flight` is an option (by construction). |
| SIP-G6 | not modelled | none | No node failure, no late or duplicate result. `report_shard_generation` does not check the node. M9. |
| SIP-G7 | proved | `Snapshots_In_Progress_Guarantees`: `sip_g7_restore_and_delete_disjoint`, `sip_g7_restore_start_refused` (`restores_not_deleted`) | The refusals are the guards of `start_restore` and `delete_request_allowed`, so the invariant is what survives every rule. Restore side and delete side as in the Java (both are master-service tasks on one state). Clones and searchable-snapshot protection are not modelled. In the monolith `RestoreInProgress` and `delete_started` are empty. |
| SIP-G8 | not modelled | none | No `FAILED`, `ABORTED`, `MISSING` status in either model. M6.4 (abort), M7 and M9 (failure). |
| SIP-G10 | proved | `Snapshots_In_Progress_Guarantees`: `sip_g10_finalize_done_removes_entry`, `distinct_snapshots_preserved` | The commit removes the entry at once and the machine has no tail state. Java: `onResponse` runs before the tail, `onDone` after. The monolith runs a snapshot over a pending tail (`cleanup_in_flight` outside `in_flight`) but proves nothing about it. |
| SIP-G9 | stated | Monolith: `Snapshots_Service.start_snapshot` (id absent from the safe data, from `finalized` and from the one in progress: A3, JAVA-8; name not that of a snapshot in the safe data or in progress, the Java's `SnapshotNameAlreadyInUseException`); `repository_data_consistent` (`inj_on snapshot_name_of`, `add_snapshot_names_distinct`). SIP machine: `distinct_snapshots` (entries distinct by id) | Split precisely: **ids** are distinct among the machine's entries (proved, `distinct_snapshots_preserved`, a side clause of `sip_guarantee`); **names** are checked only in the monolith, and unique only in the data of each written generation. The machine does not check a name, and the `create_snapshot` rule has only the id guard. Stated, not proved as a SIP guarantee: needs the machine connected to the repository data (M6). |
| SIP-R1 | stated | `sip_rely_input` for `Receive_shard_result`: only for a shard whose entry is `Shard_init`, success only. Discharger SH-G1 is proved in the monolith | The machine assumes it as a hypothesis on the event. Connecting it to SH-G1 is the system layer (M6). |
| SIP-R2 | stated | `sip_rely_input` for `Receive_finalize_response` (only for the finalization in the slot, generation above the expected one), `Receive_delete_done` (only for the delete in the slot), cleanup and restore events. Dischargers FN-G1 (proved), DC-G1 (finalize cleanup only) | As for SIP-R1. The delete half of `delete_done` has no model on the blob side (M5). The event carries the new safe generation and shard generations, and the boundary type `Delete_done generation shard_generations` now does too (M5.1). |
| SIP-R3 | stated | The machine's steps are atomic by construction; `rely` on `unit` is trivial; no zombie master | CS-G1 stated, CS-G2 not modelled. M7. |

## SH, shard snapshotter (M4-C)

The rows below describe the monolithic evidence. The component of M4.1 (`Shard_Snapshotter_*`, built over its own state and rules, no monolith theory)
proves, for every step that satisfies the abstract rely `shard_rely` (environment obligation `Shard_Snapshotter_Rely.shard_guarantee_after_rely`) and for
its own rules (`Shard_Snapshotter_Steps`, `Shard_Snapshotter_Writes`), the guarantee `shard_guarantee` in every reachable state
(`Shard_Snapshotter_Guarantees.shard_guarantee_holds`). SH-G1: `sh_g1_success_blobs`, `shard_result_accepted`; SH-G2: `sh_g2_confinement`;
SH-G4: `sh_g4_independence` (one key per step, containers disjoint); SH-R1: `in_flight_history_present`. SH-G3 and SH-G5 are as below (not modelled,
stated by the rules). The relied-on conditions are the conjuncts of `shard_rely`; the report of M4.1 maps each to the component that discharges it.

| Id | Status | Evidence | Note |
| --- | --- | --- | --- |
| SH-G1 | proved | Component (`Shard_Snapshotter_Guarantees`): `sh_g1_success_blobs`, `shard_result_accepted`, `shard_guarantee_holds`. Monolith: `Integrity_Invariants`: `shard_snapshot_integrity` (`shard_position_integrity` at each position, `Report_shard_generation`: generation and `snap-` blobs complete), `in_progress_integrity`; `Shard_Generation_Invariants`: `shard_generation_invariant` (`shard_snapshots_listed`, `shard_generation_sound`); `Repository_Data`: `restorable` | The generation blob is a map from snapshot name to files: the new blob is the history plus an entry for `S` keyed by `S`'s name (`write_shard_generation_blob`), and the lower bound is per snapshot (`shard_snapshots_listed`, an inclusion). The shard-state identifier is not modelled. `shard_names_recorded` bounds the entry names above (an upper bound on names only: a delete must relax it). The Java's local abort on a duplicate name has no guard: `Shard_Generation_Preservation.write_shard_generation_blob_name_unused` proves it unreachable (M3.1). **Contract text corrected (M4-C).** The history half (`index-g'` lists the history of `g`) is not what the component proves, because the record does not keep `g`'s history after the write; the component proves the entry for `S`'s name equals `S`'s files and the `snap-` blob's files, and that every listed file is present. The history half is `shard_generation_invariant` in the monolith only and belongs to FN-G1 and RP-G6; no component states it yet (M5.4 or M6). |
| SH-G2 | proved | Component: `sh_g2_confinement`, `shard_guarantee_holds` (clauses `rely_shard_confined`-stable, `shard_blobs_uuids_used`, `pending_snapshot_blobs_owned`). Monolith: `Integrity_Invariants`: `shard_record_own_shard`; `System`: `shard_step_frame`; `Repository_Data`: `blob_children_own_shard`; `Safety`: `blobs_never_overwritten`; `Generation_Invariants`: `uuids_used` | The shard rules have no delete step, so "its only deletes" is empty. `snap-S` is written with overwrite allowed and `blobs_never_overwritten` shows its target is absent (one snapshot of a shard at a time). **Contract text corrected (M4-C):** the report step writes and deletes no blob (`shard_result_accepted` needs it, proved from the rule `report_shard_result`). |
| SH-G3 | not modelled | none | No failure outcome of a write, no failure report, no delete of uploaded blobs. The orphan `index-g'` blob has no run that leaves it. M7 (faults). Component: not modelled either (no failure outcome). |
| SH-G4 | proved | Component: `sh_g4_independence` (one key per step, containers disjoint). Monolith: `System.shard_step_frame` (a step changes one key's record, blobs with `blob_shard = Some key`, that shard's status) | Only the half about different shards. Two snapshots of one shard, and a zombie with its replacement, do not exist (one snapshot at a time, no zombie). |
| SH-G5 | stated | `read_shard_generation` reads only `index-<generation>` and no other shard rule reads a blob | No lemma. Stated by the rule definitions. Unchanged by M3.1 (the name check reads the history already read). Component: the same, read off the rules (`read_shard_generation_blob` reads one named blob). Footprint difference: the component also reads and answers the `INIT` markers and carries two ghosts; the contract's Owns now says so. |
| SH-G6 | not modelled | none | The history half of SH-G1. Needs a history ghost in the SH record. Added after the M4 review (decision D7); scheduled with the create use case (M6.1). |
| SH-R1 | discharged | DC-G2 proved for the finalize cleanup: `Protection_Invariants`: `cleanup_blobs_removable`, `protected_blobs` (statuses' and records' generation blobs, the data of the safe generation); data blobs and `snap-` blobs are not of cleanup kind (`restore_read_blob_not_cleanup_blob`) | By construction for SIP-G3 in the monolith: no delete exists. The SIP machine proves SIP-G3 (`sip_g3_delete_excludes_work`) for an executing delete but is not connected, so this is not yet discharged by it (M6). The delete half is M5 (the contract's DC-G2 protected set must then cover the history files of in-flight records, see delete-and-cleanup.md). Component: conjunct `rely_shard_history_stays`; fact `in_flight_history_present`. The cited dischargers are DC-G2 (a removal skips the blobs of in-flight shard records: the removal tails are M5.2) and SIP-G3 (proved in the SIP machine, not connected, M6). FN removes nothing. **Undischarged at component level until M5.4.** Footprint (M5.4, `Shard_Snapshotter_Footprint`): the conjunct `rely_shard_history_stays` is exactly the footprint `shard_protects` staying present (`rely_shard_history_stays_iff_protects`); the footprint is stable under the rely (`shard_protects_stable_after_rely`) and removal never grows it (`shard_protects_shrink_on_removal`), which is what discharges DC-G2 for these blobs once the composition takes the union. |
| SH-R2 | discharged | SIP-G1, SIP-G2 | By construction in the monolith (one snapshot in progress). Both are now proved in the SIP machine (`sip_g1_one_active_shard_snapshot`, `sip_g2_generation_hand_over`), not yet connected: the monolith is the discharger until M6. Component: conjunct `rely_shard_markers` (b): the marker of a recorded shard stays until the report. Dischargers SIP-G1, SIP-G2, SIP-R1, all in the SIP machine, not connected (M6). Undischarged at component level. |
| SH-R3 | assumed | A3, JAVA-8; `start_snapshot` takes a fresh id and a name not in use (SIP-G9, monolith) | Across sessions it is not discharged (FN-R3). M7. Component: conjunct `rely_shard_markers` (a): a new marker names a shard with no `snap-` blob of that snapshot; and `rely_shard_confined` (no write in a shard container). Dischargers SIP-G9 (stated) and FN-R3 (assumed, not across sessions). Undischarged at component level. |
| SH-R4 | assumed | A9, BC-G2 | By construction. |
| SH-R5 | assumed | A3; `uuids_used` records every generated UUID and rules choose outside it | Component: conjunct `rely_shard_fresh`. |

## FN, finalizer (M4-C)

The rows below describe the monolithic evidence. The component of M4.3 (`Finalizer_*`, built over its own state and rules, no monolith theory) proves, for every
step that satisfies the abstract rely `finalizer_rely` (`Finalizer_Rely.finalizer_guarantee_after_rely`) and for its own rules (`Finalizer_Steps`), the guarantee
`finalizer_guarantee` in every reachable state (`Finalizer_Guarantees.finalizer_guarantee_holds`). FN-G1: `fn_g1_publication`, `fn_published_contains_snapshot`; FN-G2:
`fn_g2_write_before_reference`, `finalizer_step_store` (the finalizer writes metadata blobs only, never replaces one); FN-G4: `fn_g4_add_snapshot_idempotent`,
`finalize_add_snapshot_keeps_snapshots`; FN-G5: `fn_g5_cleanup_list_unreferenced`, `fn_g5_cleanup_list_fixed`, `fn_g5_emitted_list`. FN-G3 is not modelled. Index
metadata deduplication is modelled (`reuses_index_metadata`, `new_metadata_blobs`). The conjuncts of `finalizer_rely` and their dischargers are in the M4.3 report.

| Id | Status | Evidence | Note |
| --- | --- | --- | --- |
| FN-G1 | proved | Component (`Finalizer_Guarantees`): `fn_g1_publication`, `fn_published_contains_snapshot` (with `keeps_snapshots existing new_data`), `finalizer_guarantee_holds`. Monolith: `Integrity_Invariants`: `operation_integrity`, `safe_generation_intact`; `Restore_Invariants`: `finalize_extends_repository`, `protocol_extends_data`; `Repository_Data`: `keeps_snapshots`, `add_snapshot_keeps_snapshots`; `Safety`: `repository_never_corrupted`, `created_snapshot_restorable`, `no_lost_updates` | Component versus monolith: the component proves the snapshot is in the published data, the data keeps the snapshots of the data FN *read* (which is the data of `g` only while the expected root stays intact, `rely_finalize_expected_stays`), and every referenced blob is present. `no_lost_updates`, `created_snapshot_restorable` and `repository_never_corrupted` are monolith theorems and remain the only evidence for the system statements; they need the component facts of FN-G1 and RP-G6 (`rp_g6_commit_built_on_safe`) plus the typing of blobs by name (`content_fits`) at the system layer (M6). |
| FN-G2 | proved | Component: `fn_g2_write_before_reference`, `finalizer_step_store` (FN writes metadata blobs only and never replaces one). Monolith: `operation_integrity` at the positions of `Write_index_gen` (`protocol_integrity`: every blob the data references is present or the write is of the root itself) | Same statement as RP-G3. |
| FN-G3 | not modelled | none | No failure of any write. M7. Component: not modelled (`Finalize_failed` is never produced). |
| FN-G4 | proved (component) | `Finalizer_Steps`: `fn_g4_add_snapshot_idempotent` (over `finalize_add_snapshot`, which returns the data unchanged for a snapshot already in it, as the Java does) | Not modelled in the monolith: the id is fresh (`in_progress_not_in_repository`) so the case never occurs. Needed for MT-G1 (M11). The branch is unreachable in the component too while the root blobs of the snapshot are absent at the start. Contract text updated (M4-C): deduplication and the idempotent branch are now in the component. The theorem is the definition (`finalize_add_snapshot` returns the data unchanged), so it is not suspicious but is also weak evidence; the branch is unreachable while the snapshot's root blobs are absent at the start. |
| FN-G5 | proved | Component: `fn_g5_cleanup_list_unreferenced` (holds for any store: the list holds root and shard generation blobs only), `fn_g5_cleanup_list_fixed`, `fn_g5_emitted_list`. Monolith: `Protection_Invariants`: `cleanup_blobs_removable`, `cleanup_blobs_superseded`; the list is fixed in `set_safe_generation` (`Repository_Data_Cleanup`: `cleanup_old_metadata_blobs`) | Holds as written. The list is fixed at the commit step and never recomputed. The finalize context's obsolete generations (clones) are empty. **Contract text (M4-C):** the list is fixed at the commit step from the old data FN read and the new data; the Java computes it after `onResponse`. The component emits it as `Cleanup_list` (type in `Boundary_Events`, DC's in event) after `Report_finalized`. DC's removal of the list is not modelled in any component (M5.1). |
| FN-R1 | discharged | SH-G1 proved; DC-G2 (finalize cleanup) proved; SIP-G3 by construction | The delete half is M5. SIP-G3 is proved in the SIP machine, not yet connected (M6). Component: conjunct `rely_finalize_shard_results_stay`. Dischargers SH-G1 (component, proved), DC-G2 (the removal tails, M5.2), SIP-G3 (SIP machine only). Undischarged at component level. Footprint (M5.4, `Finalizer_Footprint`): the three stay conjuncts together are exactly `finalize_protects` staying present (`finalizer_rely_stays_iff_protects`); stable under the rely given the guarantee (`finalize_protects_stable_after_rely`), never grown by removal (`finalize_protects_shrink_on_removal`). |
| FN-R2 | discharged | RP-G1 to RP-G5 (all proved for one master) | **Contract text (M4-C):** in the component it is a guard on receiving `Published` (the generation is above the expected one and the root blob holds the data sent: RP-G4 and RP-G6 restated) plus the conjuncts `rely_finalize_expected_stays` and `rely_finalize_references_stay`. The guard is not yet connected to RP's `Root_answered` (M5.4). RP-G1 to RP-G5 are proved in the RP component; RP-G6 is needed too. |
| FN-R3 | assumed | A3, JAVA-8 | Not discharged across sessions: open obligation (MT-G4). Component: conjuncts `rely_finalize_metadata_unwritten` and `rely_finalize_fresh`, and the start guard that `meta-S` and `snap-S` are absent. |
| FN-R4 | discharged | SIP-G5 by construction | In the monolith (`in_flight` is an option). SIP-G5 is proved in the SIP machine (`sip_g5_one_root_writer`), not yet connected. M6. Component: conjunct `rely_finalize_metadata_unwritten` for FN-R3 and FN-R4; the single finalize in flight is the local state. Dischargers SH-G2, RP (roots only), DC (removes only), SIP-G5, none yet connected. |
| FN-R5 | assumed | A9 | Component: conjunct `rely_finalize_blobs_write_once`. |

## RP, root protocol (M4-C)

| Id | Status | Evidence | Note |
| --- | --- | --- | --- |
| RP-G1 | proved | Component (`Root_Protocol_Guarantees`): `rp_g1_unique_claims`. Monolith: `set_pending_generation_task` takes `pending + 1`; `Generation_Invariants`: `generation_invariant` (`generation_at_most_pending`, the claim clauses); `Safety`: `pending_generation_at_least_generation` | The model reads `pending` from the cluster state. The Java reads the repository object's cached field (JAVA-6), so the model is stronger than the Java here. Component (`Root_Protocol_Guarantees`): `rp_g1_unique_claims` (the claim is `pending + 1`, not in the claimed set). |
| RP-G2 | proved | Component: `rp_g2_write_creates_root`, `root_index_blobs_write_once`. Monolith: `Safety`: `index_blobs_write_once` (`no_index_blob_overwrite`); `Blob_Container`: `write_blob_create_if_absent_keeps_content` | A write below `pending` never happens: `generation_invariant`. Component: `rp_g2_write_creates_root`, `index_blobs_write_once` (the write finds the root absent, every existing root is below the claim). |
| RP-G3 | proved | Component: `rp_g3_write_before_reference` (given the start guard and `rely_root_references_stay`). Monolith: `Integrity_Invariants`: `operation_integrity` at `Write_index_blob` | Component: `rp_g3_write_before_reference` (given the rely `rely_references_stay` and the start guard). |
| RP-G4 | stated | `set_safe_generation_task` (requires `generation = expected`, `pending = new`; sets both, applies the state filter) | The rejection of a superseded write is never exercised: `operation_generations` shows the check passes on every reachable state. Re-basing is not modelled. M7. Component: `rp_g4_atomic_commit`, `rp_g4_superseded_claim_fails` (the task); the failed commit has no step, so the rejection is still not exercised. **Contract text (M4-C):** the state filter and the re-basing are SIP's side of the joint commit event (SIP-G5), left out of the RP component. The commit has only its success step; `rp_g4_superseded_claim_fails` states the rejection of the task but no step takes it. |
| RP-G5 | proved | Component: `rp_g5_safe_generation`, `rp_g5_corruption_detector_never_fires` (reads the clause `root_write_ok ... (Mark_root_corrupted _) = False`: weak), `root_generation_monotonic`. Monolith: `Safety`: `repository_never_corrupted`, `repository_never_marked_corrupted`, `generation_monotonic`, `generation_read_never_decreases`, `pending_generation_at_least_generation` | One master. `reset_step` is empty: the Java's reset paths (unknown generation, best-effort) are not modelled. Component: `rp_g5_safe_generation`, `rp_g5_corruption_detector_never_fires`, `generation_monotonic` (given `rely_safe_data_stays`, `rely_roots_stay`). |
| RP-G6 | proved | Component: `rp_g6_commit_built_on_safe`, `start_carries_request`, `internal_steps_carry_data`. Monolith: `Safety`: `no_lost_updates`; `Restore_Invariants`: `written_data_keeps_finalized`; `Snapshot_Immutability`: `finalized_snapshots_immutable` | One master. A zombie breaks the proof (M2.5 report). `delete_started` is empty, so the delete premise holds vacuously. Component: `rp_g6_commit_built_on_safe` (restated: the published data is the caller's and the commit's base is the safe generation's data; the contract text says more than a delete allows). **Contract text rewritten (M4-C), substantive change.** The old statement (the published data keeps every snapshot of the data it was built on) is false for a delete. The component proves the restated form: the published data is the caller's and the commit's base is the safe generation's data. The evidence listed under Monolith (`no_lost_updates`, `written_data_keeps_finalized`, `finalized_snapshots_immutable`) proves the old statement for the monolith only, where no delete exists; at the system layer (M6) it is FN-G1 plus RP-G6 for a finalize, and DC-G5 and DC-G6 for a delete (not modelled). The row's `proved` is for the restated form and for the old form in the monolith. |
| RP-G7 | not modelled | none | Required Java change (JAVA-6, assumed once built). M7. Unchanged. |
| RP-G8 | stated | the master reads `index-<safe generation>` (`get_repository_data`, `Safety.readable_generations`) | **Substantive difference.** The contract says every generation an outside reader can read is *intact*. The model proves the safe generation intact, and for older written generations only that every finalized snapshot's restore blobs stay present (`Safety.finalized_snapshot_blobs_present`): the finalize cleanup removes obsolete shard generation blobs, so an old root can reference an absent blob. Text of RP-G8 corrected. Outside readers and listing are not modelled (M8). Component: `rp_g8_master_read`, `root_get_repository_data_at_safe` (the master's read returns the data written at the safe generation, references present). Component: `rp_g8_master_read` and `root_get_repository_data_at_safe`; the master's reader is a relation, not a step. |
| RP-R1 | discharged | CS-G1 stated, CS-G2 not modelled | By construction (one master). M7. Component: `rely_root_register_unchanged`. Dischargers CS-G1 (stated), CS-G2 (not modelled). |
| RP-R2 | discharged | BC-G3 proved | Plus the assumption that every repository type has create-if-absent. Component: `rely_root_blobs_write_once`. |
| RP-R3 | discharged | FN-G2 proved; DC-G1, DC-G2 proved for the finalize cleanup | The delete half (DC-G1 for a delete) is M5. **Contract text split (M4-C):** (a) the start guard `reachable_blobs ⊆ present_blobs`, a guard of the rule, hence a fact about the caller's request; (b) `rely_root_references_stay` until the commit. Dischargers: FN-G2 for the finalize (component, proved), DC-G1 and DC-G2 for the delete (the delete half of write-before-reference is `dc_g4_write_before_reference`, M5.1; the tails are M5.2). Undischarged at component level. Footprint (M5.4, `Root_Protocol_Footprint`): the in-flight part of `root_protects`; see RP-R4 for the equivalence. |
| RP-R4 | discharged | `cleanup_blobs_superseded` (listed roots are below the safe generation, which only grows) | Component: `rely_root_roots_stay` and `rely_root_safe_data_stays`. Discharger DC-G2 (the removal tails, M5.2). Undischarged at component level. Footprint (M5.4, `Root_Protocol_Footprint`): `rely_root_roots_stay`, `rely_root_safe_data_stays` and `rely_root_references_stay` together are exactly `root_protects` staying present (`root_rely_stays_iff_protects`); stable under the rely given the guarantee (`root_protects_stable_after_rely`), never grown by removal (`root_protects_shrink_on_removal`); the commit does not grow it (`root_protects_commit`). |
| RP-R5 | discharged | SIP-G5 by construction | As FN-R4. M6. Component: `rely_root_register_unchanged`, `rely_root_roots_unwritten`; the start guard `expected = generation` stands for the re-basing. Dischargers SIP-G5 (SIP machine, not connected, M6) and FN (metadata blobs only, proved). |
| RP-R6 | assumed | A8 | Unused until RP-G7. |
| RP-R7 | discharged | CS-G3 not modelled | By construction (no ambiguity). M7. Unused in the component (no ambiguity). |

## DC, delete and cleanup (M2-C)

The finalize cleanup tail (monolith) and the snapshot delete up to `Delete_done` (component, M5.1: `Delete_Snapshots_*`) exist. The removal tails (finalize tail and delete tail), the protected set and the repository cleanup are M5.2.

| Id | Status | Evidence | Note |
| --- | --- | --- | --- |
| DC-G1 | proved | `Protection_Invariants`: `cleanup_blobs_removable` (listed blobs are of cleanup kind and not protected). Delete: `Delete_Snapshots_Guarantees`: `dc_g6_removals_unreferenced`, `dc_g1_removals_fixed`, `dc_g4_list_carried`. Removal tails: `Removal_Tails_Guarantees`: `dc_g1_removal_names_listed`, `removal_record_fixed` | Finalize cleanup: the "in-flight operation's data" half is `protected_blobs`. Delete: the list is fixed once at `Published` and names nothing the new data reaches; the "not referenced by an in-flight operation's data" half, and the tail removing only the list, are M5.2. **Tails (M5.2):** the local half is proved: a step that changes the store removed one blob, named by a record's list or inside a container a record names, and a record's list never changes. The "no in-flight data" half is DC-G2. |
| DC-G2 | proved | `protected_blobs`, `cleanup_blobs_removable`, `cleanup_blobs_superseded`, `Repository_Data_Cleanup`: `restore_read_blob_not_cleanup_blob`, `Safety.finalized_snapshot_blobs_never_change`. Removal tails: `Removal_Tails_Guarantees`: `dc_g2_removal_keeps_protected`, `dc_g2_protected_blob_stays`, `removal_guarantee_holds` (clause `removal_unprotected`) | For the finalize cleanup only (the delete removes nothing in M5.1; its rely `rely_delete_expected_stays` and `rely_delete_references_stay` state what the removal tails must skip, M5.2). The protected set is built for blobs of cleanup kind (root and shard generation blobs): it does **not** cover data blobs, which a snapshot may reuse. Text added. Delete: M5. **Tails (M5.2):** proved against an abstract protected set (locale `removal_tails`, parameter `protected_blobs`), given the three rely conjuncts `rely_removal_listed_blobs_unprotected`, `rely_removal_container_blobs_unprotected`, `rely_removal_containers_unwritten` and the assumption that a removal never grows the set. The theorem is nearly the rely itself (it was designed so); the content is the table of what the composition must prove for each conjunct (M5.2 report). Undischarged at system level until M5.4 and M6. |
| DC-G3 | stated | `set_safe_generation` creates the cleanup record in the commit step, `delete_old_metadata_blob` removes one blob per step later. Removal tails: `Removal_Tails_Guarantees`: `dc_g3_record_received`, `dc_g3_created_by_receive` | Finalize cleanup only. The report of completion precedes the removals by construction of the record. **Tails (M5.2):** a record exists only for a list that was received, created by the step that receives it. That the emitter reports before it emits is the finalizer's and the delete's positions (`Emit_cleanup_list` follows `Report_finalized`, `Emit_removal_list` follows `Report_deleted`); the two sides are joined at the composition. |
| DC-G4 | proved | `Delete_Snapshots_Guarantees`: `dc_g4_write_before_reference` (the request goes after every shard is rewritten and its references are present), `dc_g4_removal_after_publication`, `dc_g4_list_fixed_by_publication`, `dc_g4_list_carried` | The delete component emits the list and removes nothing. A failed publish is not modelled, so "nothing is removed after a failed publish" holds only because no step takes `Delete_failed`. |
| DC-G5 | proved | `Delete_Snapshots_Guarantees`: `dc_g5_published_data` (`remove_snapshots` of the data read for exactly the requested snapshots, the others keep shards and references: `keeps_remaining_snapshots`), `dc_g5_new_shard_generation_blob`, `dc_g5_start_carries_targets`; `Repository_Data_Remove`: `history_sound_remove_snapshots` | The "restorable or absent in every readable generation" half is system-level (M5.4, M6): it needs the tails (M5.2) and restore (M5.3). The component proves the data and the blobs it publishes. |
| DC-G6 | proved | `Repository_Data_Remove`: `shard_removal_blobs_unreferenced`, `unreferenced_index_metadata_unreferenced`; `Delete_Snapshots_Guarantees`: `delete_removals_unreferenced`, `dc_g6_removals_unreferenced`. Removal tails: `Removal_Tails_Guarantees`: `dc_g6_removal_frame`, `dc_g6_remove_absent_blob`, `dc_g6_shared_blob_second_removal`, `dc_g6_removals_commute` | For the list the delete fixes, under the hypothesis `history_sound` of the data read (an entry includes the files of its snapshot's `snap-` blob), which is the system-level sound shard generation clause (D7) and is a *guard* of `delete_start`, not proved here. The completeness lemmas say the list holds every listed blob only removed snapshots used. The removal of a shared blob by a tail is M5.2. **Tails (M5.2):** the local half, independence of overlapping records, is proved: removing a blob that two records name, or an absent blob, is safe and changes nothing else. |
| DC-G7 | stated | no reader reads a root other than the safe one (`readable_generations`) | **Holds as written but is exercised only for the master.** The finalize cleanup deletes `index-<expected - 1 .. new - 1>` at once and no model reader minds. It becomes a real claim at RR (M8). JAVA-3 was extended. |
| DC-R1 | discharged | SIP-G3, SIP-G4 proved in the SIP machine only (`sip_g3_delete_excludes_work`, `sip_g4_cleanup_excludes_everything`) | Component: conjuncts `rely_delete_expected_stays` and `rely_delete_references_stay` (blobs of the safe data and the delete's own blobs stay), `rely_delete_blobs_write_once`, `rely_delete_fresh`. A finalize's cleanup tail and an earlier delete's tail can still run (Java); they remove only data older than the safe generation, which the rely allows. The machine's G3 covers an executing delete; a request covered by it is now a no-op (`delete_snapshots_covered`), a partly covered one still makes a second entry, as the Java does. Undischarged at component level until M5.4. |
| DC-R2 | discharged | RP-G4 stated | The finalize cleanup is created in the commit step. The delete's guard on `Published` (`delete_receive_published`) is RP-G4 and RP-G6 restated, as for FN. |
| DC-R3 | discharged | SIP-G7 proved in the SIP machine only (`sip_g7_restore_and_delete_disjoint`); RS-G3, `restore_read_blob_not_cleanup_blob` for the finalize cleanup | Not a conjunct of the delete component: it removes no blob in M5.1 and has no restore state. It first constrains the tails (M5.2). **Tails (M5.2):** not a conjunct of the tails either: what a restore reads is part of the protected set that the composition instantiates (M5.3, M5.4). |
| DC-R4 | assumed | A3, JAVA-8 | Not discharged across sessions (FN-R3). The tails' conjunct `rely_removal_listed_blobs_unprotected` is where this lands for derived names (`snap-S`, `meta-S`): a listed name is not protected later. |
| DC-R5 | discharged | BC-G4 proved | |
| DC-R6 | assumed | A3 | Also for index ids (a dropped container is not reused while the tail runs, `RepositoryData.java:592`). **M5.2:** A3 in `README.md` now names index ids (it did not), confirmed in the Java (`RepositoryData.resolveNewIndices`); the tails use it in `rely_removal_containers_unwritten` and `rely_removal_container_blobs_unprotected`. |
| DC-R7 | stated | `Delete_Snapshots_Rely`/`Delete_Snapshots_Steps`: a guard on the start rule | Added after M5.1 (decision D12). Undischarged: needs SH-G6 (not modelled) with FN-G1 and DC-G5. System-layer, M5.4 and M6.1. |

## RS, restore (M2-C)

| Id | Status | Evidence | Note |
| --- | --- | --- | --- |
| RS-G1 | proved | Component (`Restore_Snapshot_Guarantees`): `rs_g1_read_only` (the shared state is the same after every step), `restore_step_shared`. Monolith: the restore rules (`Blob_Store_Repository_Restore_Reads`) only read: `read_blob_store`, `system_step_keeps_read_blobs` | The in-use marker is the component's event out (`Restore_marker_sent`), not a write to a model of cluster state. |
| RS-G2 | proved | Component (`Restore_Snapshot_Guarantees`): `rs_g2_next_reads_present`, `rs_g2_read_finds_blob` (every blob a restore may read next is in `restore_protects` and present, in every reachable state, for any step satisfying the rely), `restore_guarantee_holds`; `Restore_Snapshot_Rely`: `restore_protects_stable_after_rely`. Monolith: `Safety`: `restore_reads_succeed`, `created_snapshot_restorable`; `Repository_Data_Cleanup`: `restorable_data_keeps_read_blobs`, `store_keeps_read_blobs` | Component: holds with deletes, given the rely (`rely_restore_protected_present`, `rely_restore_shard_snapshots_unchanged`); the theorem `restore_reads_succeed` itself is derived at the system layer (M6). Monolith: with `delete_started` empty. A failed read has no step. |
| RS-G3 | proved | Component (`Restore_Snapshot_Guarantees`): `rs_g3_read_kinds`, `restore_protects_kind`, `rs_g3_next_read_named`, `rs_g3_named_by_shard_snapshot`. Data level: `Repository_Data_Cleanup`: `restore_read_blob`, `cleanup_blob`, `restore_read_blob_not_cleanup_blob` | The data blobs a shard reads are named by the content of the shard-level `snap-` blob read for it (ghost `restore_run_named`). |
| RS-G4 | proved | Component: `rs_g4_one_restore_per_step`, `rs_g4_run_footprint_included`, `restore_start_adds_one_footprint`; the guarantee is proved for any number of restores (`restore_guarantee_holds`) | Restores are records keyed by a number, so several restores of one snapshot run at once. |
| RS-G5 | proved | Component: `rs_g5_between_restores`, `rs_g5_unprotected_blob_replaceable`, `rs_g5_metadata_blob_replaceable`, `restore_read_iff` (a read returns the content the store holds at its step) | Claimed: presence of the blobs a restore still has to read, and one capture per read. Left to A9 and JAVA-5: that every replacement is a valid capture; the model gives metadata contents no structure. |
| RS-R1 | discharged | FN-G1, RP-G6 proved | Component: a guard of `restore_start` (the snapshot is `restorable_data` in the data at the generation the master read). |
| RS-R2 | discharged | SIP-G7 proved in the SIP machine only | By construction in the monolith (no delete). Not discharged by SIP until the system layer uses it (M6). Component: not a separate conjunct, it is what `rely_restore_protected_present` asks of the removals (the marker keeps a delete of the snapshot from running). |
| RS-R3 | discharged | DC-G2 proved for the finalize cleanup, DC-G6 not modelled | The delete half is M5. Component: conjunct `rely_restore_protected_present` over the footprint `restore_protects`; M5.4 instantiates the removal tails' protected set with the footprints' union. |
| RS-R4 | assumed | A9, BC-G2 | By construction. Component: one read is one step (`restore_read`); conjunct `rely_restore_shard_snapshots_unchanged`. |
| RS-R5 | discharged | RP-G8 stated (the master reads the safe generation) | Component: the generation `expected` of `restore_start` is a parameter of the step, fixed to the safe generation by the composition (M5.4). |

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

After M3 the SIP guarantees G1 to G5, G7 and G10 are proved in the SIP machine (`Snapshots_In_Progress_Guarantees`), which is not
connected to the monolith. The rows below therefore **still hold only because the monolith is sequential**. None is marked
discharged by SIP until the system layer (M6) puts the machine in the system and uses its guarantees.

- SH-R1, FN-R1, RP-R3, RS-R3: the delete half. No delete runs in the monolith. The machine proves SIP-G3 for an executing delete.
  Needed with the delete: DC-G1 to DC-G6 on the blob side (M5), the machine connected (M6).
- SH-R2, FN-R4, RP-R5: serialisation (SIP-G1, SIP-G2, SIP-G5). One snapshot in progress, one `in_flight` in the monolith. Proved in
  the machine. M6.
- DC-R1, DC-R3, RS-R2, SIP-G7: no delete and no `RestoreInProgress` in the monolith. Proved in the machine (SIP-G3, SIP-G4, SIP-G7). M5, M6.
- RP-R1, RP-R7, SIP-R3, CS-G1 to CS-G4: one master, no ambiguity, no session. M7.
- BC-G2, SH-R4, FN-R5, RS-R4, RR-R5 (A9): a store that is a map of whole contents. M7 (faults).
- SH-G1 and the cleanup and finalize guarantees hold with no failure outcome of any blob operation. M7.
- SIP-R1, SIP-R2: the machine states them as `sip_rely_input`, a hypothesis of each rule that consumes an event. Their dischargers
  (SH-G1, FN-G1, DC-G1) are proved on the monolith. M6 must show that the system's events satisfy the hypothesis.

Undischarged across sessions (unchanged): FN-R3, DC-R4, SH-R3 (the #167743 shape). RR-R2 needs RP-G7 (M7, JAVA-6). RP-R6 and MT-R4 have no user.
