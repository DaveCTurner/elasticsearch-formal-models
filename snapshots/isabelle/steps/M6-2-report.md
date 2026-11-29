# M6.2 to M6.5 report (all four deliverables done)

## Built (all in ROOT, full build green, no sorry, no locale hypothesis, no new link, no new rule or guard)
- **M6.2** `System_Delete_Safety`. **M6.3** `System_Concurrent_Safety`. **M6.4** `System_Scheduling_Safety`. **M6.5** `System_Restore_Safety`. Each statement is over `system_reachable` and is proved from `system_guarantee_and_live_set` / `system_guarantee_holds_unconditional`, citing named facts.
- Every statement was provable from the existing `live_set`; nothing was added to it (D77). No statement was false.

## Statements against the monolith
The monolith (`Safety.thy`, `Snapshots_In_Progress_Exclusion`, SIP machine) has no delete, no `delete_is_all_or_nothing`, no `scheduling_exclusion` over the system and no restore; "monolith" below is the nearest statement (SIP machine theorem, or the README sketch).

| System theorem | Monolith / sketch | Same / stronger / weaker | Cites |
| --- | --- | --- | --- |
| `delete_is_all_or_nothing` | README sketch (monolith: `delete_started` empty) | same as sketch, for the safe generation only (`readable_generations`); no premise on blobs | `created_snapshot_restorable`, `repository_never_corrupted` |
| `snapshot_leaves_only_by_delete` | none | new: a snapshot leaves the safe data only by a started delete holding the slot, as `remove_snapshots` | `safe_data_step`, `link_delete_targets`, `link_old_data` |
| `delete_leaves_others` | README: no other snapshot affected | same (finalized and restorable before and after for a non-target) | `snapshot_leaves_only_by_delete`, `created_snapshot_restorable` |
| `delete_publishes_removed_data` | DC-G5 component lemma | stronger: about the data at the safe generation actually read | `delete_guarantee_position`, `link_old_data`, `link_register_safe` |
| `removal_removes_only_unprotected` | DC-G2 `dc_g2_removal_keeps_protected` (component) | system layer, same | `system_step_store` |
| `protected_set_covers_safe_data`, `protected_set_covers_root_write`, `removal_keeps_safe_data_blobs` | `Safety.finalized_snapshot_blobs_never_change` | stronger: every blob the safe data or the write in flight reaches is protected and kept by every step | `root_protects`, `link_register_safe`, `repository_never_corrupted` |
| `at_most_one_active_shard_snapshot`, `shard_snapshots_queued_behind_active` | `sip_g1_one_active_shard_snapshot` | same (count form; SIP component guarantee in every reachable system state) | `sip_guarantee` |
| `generation_hand_over`, `shard_generations_fresh` | `sip_g2_generation_hand_over`, `generations_fresh` | same | `generation_hand_over`, `link_generations_chosen` |
| `finalizes_serialised` | `sip_g5_one_root_writer` | stronger: also ties the finalizer position and the delete position to the slot | `link_finalize_slot`, `link_delete_slot`, `write_slot_exclusion` |
| `concurrent_snapshots_safe` | none (monolith: one snapshot at a time) | new: finalized snapshots restorable; every reported shard generation of an entry extends its predecessor's and covers its files | `created_snapshot_restorable`, `link_shard_chain` |
| `scheduling_exclusion` (four predicates) | `sip_g3`, `sip_g4`, `sip_g5` | stronger: defined over the system (no shard record, no unreported finalize or delete in flight where the master forbids it) | `exclusion`, `executing_queued`, `link_records_active`, `link_finalize_slot`, `link_delete_slot` |
| `delete_waits_for_snapshots` | `delete_start_no_entries` | same, over system steps | `delete_start_no_entries`, `system_step_sip_indices` |
| `snapshot_during_delete_queued` | `executing_queued` | stronger: also no shard snapshotter record | `executing_queued`, `no_delete_overlap` |
| `held_generation_never_listed`, `dedup_blobs_not_removed` | race noted in M2.2 | new: a generation an entry holds is complete (K1) and none of its blobs (data blobs included) is on a removal list, a pending list or in a container to be dropped (K2, K3, K2c, K3c); the data blobs a started shard snapshot may reuse are present and unlisted | `link_held_ok`, `link_held_unlisted`, `link_held_containers`, `link_held_pending_blobs`, `link_held_pending_containers` |
| `restore_writes_nothing` | RS-G1 `rs_g1_read_only` | system layer, same, also for UUIDs | `restore_step_shared` |
| `restore_footprint_present_and_kept` | RS-G2 `rs_g2_next_reads_present`, DC-R3 | stronger: no step removes a blob of the footprint | `restore_guarantee`, `system_step_store` |
| `restore_reads_present_blobs` | `rs_g2_read_finds_blob` | same, from the system | `restore_next_reads_protected` |
| `restoring_snapshot_not_delete_target`, `restoring_snapshot_stays` | `sip_g7_restore_and_delete_disjoint` | stronger: the restore component's run is tied to the master's marker and the delete in flight | `link_restores_marker`, `restores_not_deleted`, `link_delete_targets`, `finalized_stays` |

## Not done or weaker, and why
- Abort of an in-progress snapshot by a delete is not modelled (`delete_request_allowed` excludes it); recorded in `doc/contracts/fault-plan.md`. `scheduling_exclusion` has no aborted shard statuses.
- `delete_is_all_or_nothing` covers the safe generation only; the pending generation is readable only from M8 (D77).
- "No shard generation lost" is stated for the chain of the entries (`concurrent_snapshots_safe`); a step-level statement that the finalize commit's new master copy of the shard generation extends the old one (needs transitivity of `generation_extends` through `gens_present`) is not stated. `link_shard_chain_step` proves the chain is kept.
- The delete's `targets` condition stays a recorded assumption (M6.1).
- All proofs were short (derivations from the unconditional closure); none was suspiciously long. `delete_is_all_or_nothing` is easy because the safe data is intact whatever the delete has done; the content is in the other delete theorems.

## Next
M6.6 (headline theorems at the system layer, retire the monolith). Names to reuse: `sip_guarantee_of_reachable`, `links_of_reachable`, `finalized`, `delete_started`, `restore_step_common`. Pitfall met: `shard_key`/`key` pairs need `cases key` in `simp` on `link_records_active` and `executing_queued`; a `show` after `fix/assume` in a `proof -` with several `shows` exports the assumption, use a `show "\<And>..."` block.

Build: `isabelle build -b -o threads=8 -o parallel_proofs=1 -o timeout=300 -o quick_and_dirty=false -D .`, last line `Finished Snapshots`.
