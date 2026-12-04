# Digest of the System_* theories (read this, then read only line ranges)

Line numbers are left out because they drift; `grep -rn NAME doc/index` gives the current line range (see `doc/theory-index.md`). The theories form one import chain in `ROOT` order.
Every clause or link is a `system => bool` definition `C`, with `C_initial` (for `system_initial`) and `C_step` (assumes `system_guarantee sys`, the earlier links, `system_step participants sys sys'`).

## State, views, steps
- `System_State`: `system_shared` (store, statuses, shard results, metadata; extends `repository_ghosts`), `system` (the components' local states, `system_common`, the ghosts `system_created`,
  `system_minted_indices`), `protection_view`, `component` (Sip, Shard, Root, Finalize, Delete, Removal, Restore).
- `System_Views`: per component `<c>_view`/`<c>_inject` (shard, root, finalize, delete, restore), `removal_shared_of`, the footprints `<c>_footprint_state` to,
  `snapshot_status_blobs`, `system_protected` (union of the footprints and the status blobs).
- `System_Steps`: `system_initial`, `system_guarantee` (the SIP guarantee plus every component's guarantee), `sip_local_event`, `event_snapshots`, `event_indices`,
  `entry_indices`, `safe_data_indices`, `create_indices_ok`, `record_shard_result`, `restore_task_checks` (the marker task's check, A26), **`system_step participants sys sys'`** (inductive, to: `sip_alone`, then one rule per
  component step and per joint event), `system_any_step`, `system_reachable`, `others_step`.
- `System_Frame`: the frame lemmas (`system_step_frame_locals`, `..._metadata`, `..._results`, `..._snapshot_statuses`; `sip_moved`, `shard_moved`, `root_moved` to), and `*_closure`-style facts that a component that moves keeps its guarantee.
- `System_Writers`: `<c>_writes` to (who writes the shared part), `snapshot_status_published`, `system_step_writer`, `record_read_uuid_used`.
- `System_Step_Writes`: `new_blob_written`, `uuids_used_after`, `system_guarantee_no_overwrite`, **`system_step_store`** (what any step does to each blob).
- `System_Discharge`: the rely obligations that follow from `system_step_store`: `obligation_<component>_<conjunct>` (shard_fresh, root_roots_unwritten, finalize_metadata_unwritten, ...), `system_dc_g2`.

## The links (the facts that connect components), one chain
- `System_Entry_Links`: `blob_derived_snapshot`, `entry_snapshots`, `live_entries_created` (the entries name only created snapshots), `entry_grows` with `hand_over_shard_grows`, `start_queued_shards_grows`.
- `System_Write_Slot_Links`: `finalize_position_snapshot`, `finalize_position_emitting`, `delete_position_emitting`, `link_finalize_created`, `link_finalize_slot`, `link_delete_slot`.
- `System_Snapshot_Status_Links`: `link_snapshot_statuses`, `step_entries_started`, `step_entry_snapshots`, `store_new_blob` (every new blob of a step is named after a snapshot or UUID of a writer), `shard_record_snapshot_status`.
- `System_Store_Links`: `link_store` (blobs named after a snapshot belong to a minted snapshot), `link_entries_minted`, **`snapshot_links`** (conjunction of all the links above) and `snapshot_links_step`.
  `link_store_step` is the model for a long per-rule proof (`system_step.cases` and one `case` per component).
- `System_Delete_Listed`: `delete_position_listed`, `present_blob_dead`, **`live_delete_listed`**, `has_active`, `system_snapshot_statuses_new`, `shard_result_removes_snapshot_statuses`.

## The live set (the clauses L1a, L1b, L3, L4 and their friends)
- `System_Live_Clauses`: the names the other components hold (`removal_record_blobs`, `shard_record_indices`, `finalize_indices`, `delete_indices`), the clauses **`live_used_uuids`** (L1a),
  **`live_fresh_snapshots`** (L1b), **`live_containers`** (L3), **`live_root_blobs`** (L4), **`live_publications`**, `live_publications_step`, the safe generation only grows (`system_step_safe_generation`).
- `System_Live_Roots`: `removal_root_in_list`, `removal_internal_lists`, `delete_removals_root_below`: the removal lists and the root blobs (L4 pieces).
- `System_Live_Uuids`: `removal_internal_blobs`, `cleanup_blob_uuid`, `delete_removals_uuid` (L1a pieces).
- `System_Live_Set`: `listable_blobs`, `removal_internal_listable`, `delete_removals_derived`, **`live_set`** (the conjunction: used_uuids, fresh_snapshots, containers, root_blobs, publications, snapshot_links, delete_listed), `live_set_initial`.
  `live_set` now lives in `System_Dropping_Containers`. The step lemma for the whole set is `system_guarantee_and_live_set` in `System_Closure`; no live-set hypothesis remains.

## The clause and the restore links (done)
- `System_Record_Links`: `link_records_active`. `System_Restore_Links` (restores and the master), `System_Register_Restore_Data` (`link_old_data`), `System_Restore_Rows` (`link_restore_rows`): `link_restores`, `link_delete_targets`, `link_old_data`, `link_restore_rows` (each with `_initial`, `_step`), the lemma `link_restore_data_holds`, `register_data`, `register_data_kept`, `system_step_register_cases`, `system_step_restore_cases`.
- `System_Dropping_Containers`: `live_minted`, `link_store_minted`, `link_runs_minted`, `dropping`, `dropping_containers` (+ `_initial`, `_step`, `_live_containers`), `system_step_new_blob_live` (a new blob's container is a live index), and **`live_set`** with `live_set_initial` at the end.
- `System_Removal_Obligations`: derived rely obligations (`obligation_removal_containers_unwritten`).

## Container links and index growth
- `System_Container_Links`: `link_snapshot_statuses_init`, `restore_indices`, `register_indices`, `live_indices`, growth lemmas `live_indices_entries`, `live_indices_records`, `live_indices_restores`, `finalizer_step_shape`.
- `System_Index_Growth`: `delete_step_indices`, `finalizer_step_indices` (component level: the indices a delete or finalize names grow only when it reads the data at its expected generation).
- `System_Root_Data_Link`: `link_root_data` (the root write in flight carries the data of the awaiting operation), `link_root_data_initial`, `link_root_data_step`.
- `System_Register_Indices`: `root_step_generation_change`, `register_indices_step`.

## The held-generation links (after `System_Chosen_Generations`, which holds `live_set_base`)
- `System_Held_Generations`: `held_generation`, `generation_blobs`, K1 `link_held_ok`, K2 `link_held_unlisted` (+ `_initial`, `_step` lives in `System_Held_Containers`).
- `System_Held_Containers`: removal tail shapes, K2c `link_held_containers`, K3c `link_held_pending_containers`, `pending_blobs`, `pending_containers`, `link_held_unlisted_step`.
- `System_Copy_Links`: L_fc `link_finalize_copy`, L_fd `link_delete_copy`, `link_held_cleanup` (K3a).
- `System_Cleanup_Links`: L_rw `link_rewrites_fresh`, `link_held_cleanup_step`, `delete_no_records`.
- `System_Snapshot_Status_Records`: `link_snapshot_statuses_exact`, `link_records_init`.
- `System_Flight_Removals`: `link_flight_removals`, `link_held_pending_blobs` (K3), and **`live_set`** (`live_set_base` plus the twelve clauses above; `live_set_initial`).
- the abort (`abort_entry`, `abort_removes`, `abort_entries`, `cleanup_targets` in `Snapshots_In_Progress`; the rules `delete_snapshots_add_to_waiting`, `delete_snapshots_new_entry`, `delete_snapshots_aborted_only`; the entry flag `aborted`); `drops_queued` and `queueing_drop_queued` (`Snapshots_In_Progress_Queueing`), `generations_fresh_abort`, `held_abort`, `write_slot_exclusion_abort`, `chain_facts_abort`, `shard_chain_ok_abort`, `abort_entry_grows`, `abort_entry_settled`, `abort_entry_started`; D119, D120.
- `mark_shard_missing` (a `sip_step` with no event) and `abandon_shard_snapshot` (the node's departure, a sub-rule of `fail_shard_snapshot`, no new `system_step` rule: the master side is the failure report); lemmas `queueing_update_missing`, `generations_fresh_missing`, `held_missing`, `shard_chain_ok_missing`; D114 to D117.
- the data node's failure event and the master's `update_shard_snapshot_failed` are steps of the system (`shard_result` steps with outcome `Shard_snapshot_failure`); `System_Failed_Shards` (after `System_Headline`): `failed_shard_not_claimed`; `doc/invariants.md` section 18 lists the restated clauses (D113).
- `System_Shard_History` (after `System_Flight_Removals`): `generation_entries`, `generation_extends`, `success_files`, `shard_chain_ok`, **`link_shard_chain`** (D72), its steps (`sip_step_chain`, `chain_transfer`, `shard_chain_ok_report`, `shard_chain_ok_finalize`, **`link_shard_chain_step`**) and `chain_covered`.
- `System_Success_Blobs` (after `System_Shard_History`): `link_success_blobs`, `success_origin`, `link_success_blobs_step`, `chain_results_ok`, and **`live_set`** = `live_set_held` (the former `live_set`), `link_shard_chain` and `link_success_blobs`.
- `System_Create_Safety` (after `System_Unconditional`): the use-case theorems at the system layer (`repository_never_corrupted`, `index_blobs_write_once`, `blobs_never_overwritten`, `generation_monotonic`, `blobs_immutable`, `finalize_start_guards_implied`).
- `System_Closure`: `live_set_base_step` and `live_set_step` (the latter needs only `finalize_closure`, not `system_closure`, so it precedes the obligation for the removal lists).

- `System_Live_Indices`: the indices a finalize or a delete names are live indices (`live_indices_step` consequences).
- `System_Shard_Generation_Links`: the master's copy of the shard generations is the data's at the safe generation (`finalize_data_from_entry`, the delete and report steps).
- `System_Settled_Links`: `entry_settled`, `entry_started`: a settled shard of an entry never starts again.
- `System_Store_Typed`: `store_typed`, `link_store_typed`: every blob has content that fits its name.

- `System_Handed_Copy` (before `System_Closure`): `link_handed_copy_step` (the copy handed over by a failed finalize extends the data's generation, which no entry names), `unheld_step`, `chain_entry_extends`. `link_cleanup_unused` lives in `System_Copy_Links` (step in `System_Cleanup_Links`).

## The faults
- `system_step` has two failure rules: `finalize_write_failed` (Finalize, SIP; ghosts `system_orphans`, `system_handed`) and `delete_write_failed` (Delete, SIP; `failed_delete_orphans`: the shard generation blobs written so far and the blob of the failing write). The delete rule's writer facts are `delete_write_failed_fresh`, `delete_fault_step_fresh`, `_store`, `_chosen` (System_Writers), `delete_fault_step_typed` (System_Store_Typed), `delete_fault_step_new_shard_blob` (System_Dropping_Containers), `delete_write_failed_not_some` (Delete_Snapshots_Faults). `delete_writes` takes `delete_fault_step`. Lemmas that classify delete moves gained a `system_delete sys' = None` disjunct or a premise `system_delete sys' \<noteq> None`: `system_step_deleter`, `system_step_delete_generations`, `system_step_delete_move`, `system_step_delete_copy`, `system_step_delete_cases`.
- `Blob_Container`: `write_blob` has the outcomes success, `Write_failed` without effect and `Write_failed` with effect (`write_blob_store_cases`, `write_blob_failed`, `write_blob_create_if_absent_absent`); the component rules name `Write_succeeded` (the root rule also allows `Already_exists`).
- `Root_Protocol_Faults` (the component, in four theories: `Root_Protocol_Fault_Rules`, `Root_Protocol_Fault_Resolution`, `Root_Protocol_Fault_Guarantees`, `Root_Protocol_Faults`; its rules are system rules): `root_fault_step`, `root_fault_guarantee`, `root_fault_step_guarantee`, `rp_g4_failed_write_leaves_orphan`, `rp_g7_latest_is_greatest`, `rp_g7_resolution`. Positions `Fail_publish`, `Resolve_list`, `Resolve_read`, `Resolve_adopt`, `Resolve_copy` are constructors of `root_write` (clauses `True` in `root_write_ok`); the claim requires `pending = generation`.

- `Finalizer_Faults` and `Delete_Snapshots_Faults` (the components; their failure rules are system rules): `finalizer_fault_step`, `delete_fault_step` (the happy-path step or the failure rules `finalize_write_metadata_blob_failed`, `finalize_receive_publish_failed`, `delete_write_shard_generation_failed`, `delete_receive_publish_failed`), their `_step_guarantee` theorems, `fn_g3_failed_finalize_ends`, `dc_g3_failed_delete_ends`. The finalizer's new event is `Finalize_failure_reported`.

## Split theories (one chain each, in this order)
- `System_Unresolved_Frame` (the failure rules keep the clauses about the data of a failed write, `r3_generic`), `System_Unresolved_Answers` (`r3_answer`, `r3_adopt`, `r3_step`, `r4_step`), `System_Unresolved_Shape` (`link_unresolved_roots_step`, `frozen_step`, `link_unresolved_shape_step`, `link_unresolved_rows_step`, `link_unresolved_cleanup_step`), `System_Unresolved_Copy` (`copy_relation_step`, `link_delete_retained_step`), `System_Unresolved_Steps` (`link_delete_unheld_step`, `link_unresolved_copy_step`, `link_unresolved_step`).
- `System_Shard_Chain` (`shard_chain_ok`, the chain across a change of the store and a finalization), `System_Shard_Chain_Master` (`sip_step_chain`), `System_Shard_History` (`link_shard_chain_step`, `chain_covered`).
- `System_Shard_Copy` (the store facts, the master's copy, `finalize_data_from_entry`, `link_finalize_data`, `link_shard_copy`), `System_Shard_Generation_Links` (`link_finalize_step`, `link_shard_copy_step`).
- `System_Minted_Indices` (`live_minted`, `link_store_minted`), `System_Dropping_Containers` (`dropping_containers`, `live_set`); `System_Chosen_Generations_Flight` (the chosen uuids of the finalize, the delete and the shard snapshots in flight), `System_Chosen_Generations` (the link and `live_set_base`); `System_Sound_History_Names` (names), `System_Sound_History`.

## Obligations and closure
- `System_Obligations`: `obligation_snapshot_status_previous` is a theorem (K1 and `link_snapshot_statuses_exact`); the locale `system_obligations` is removed (D66), so no hypothesis remains. History: it had one hypothesis, `obligation_removal_listed_blobs_unprotected`
  (the finalize and delete list halves and the container obligations are theorems: `System_Confinement` lemma P, `System_Closure` `live_set_step`) (`..._containers_unwritten` is now a lemma of `System_Removal_Obligations`); derived `obligation_shard_snapshot_statuses`.
- `System_Closure`: the `<c>_environment` lemmas, `<c>_closure`, `live_set_base_step`, `live_set_step`, `obligation_removal_container_blobs_unprotected`. Then `System_Listed_Footprints`, `System_Listed_Steps` and `System_Listed_Blobs` (the two-state proof of `obligation_removal_listed_blobs_unprotected`: `newly_ok`, `protected_new`, per-component `<c>_part`), then `System_Unconditional` (`removal_environment`, `removal_closure`, `system_closure`, `system_guarantee_and_live_set`, `system_guarantee_holds`, `system_guarantee_holds_unconditional`).

## Per component (contract theory prefix; position type; step relation; guarantee; footprint)
| Component | Prefix | Position | Step | Guarantee | Footprint |
| --- | --- | --- | --- | --- | --- |
| SIP (master's entries) | `Snapshots_In_Progress*` | `snapshot_entry`, `deletion_entry`, `sip_state` | `sip_step` | `sip_guarantee` | none (blob free) |
| SH shard snapshotter (also the shard clone, D124) | `Shard_Snapshotter_*` | `shard_snapshot` (six positions: four of a snapshot, `Clone_write_snapshot`, `Clone_write_generation`) | `shard_snapshotter_step` | `shard_guarantee`, `shard_position_ok` | `shard_footprint_state` (System_Views) |
| RP root protocol | `Root_Protocol_*` | `root_write` | `root_protocol_step` | `root_guarantee` | `root_footprint_state` |
| FN finalizer | `Finalizer_*` | `finalize_position` | `finalizer_step` | `finalizer_guarantee`, `finalize_position_ok` | `finalize_position_footprint` |
| delete | `Delete_Snapshots_*` | `delete_position`, `delete_run`, `shard_progress` | `delete_step` | `delete_guarantee`, `delete_position_ok` | `delete_position_footprint` |
| removal tails | `Removal_Tails_*` | removal records (`removal_local`) | `removal_step` (create, remove one blob, list a container, `removal_abandon` for a failed bulk delete, finish) | `removal_guarantee` | removal lists via `removal_shared_of` |
| restore | `Restore_Snapshot_*` | `restore_master_position`, `restore_shard_position`, `restore_run` | `restore_step` | `restore_guarantee` | `restore_footprint_state` |
(Each contract theory holds the datatypes, the step and the guarantee; `_Rely` the rely, `_Steps` and `_Writes` the per-rule guarantee lemmas, `_Footprint` the footprint where there is one.)

## The proof pattern for a clause preserved by every rule
1. Open `System_Store_Links.thy` (`link_store_step`) or `System_Live_Clauses.thy` (`live_publications_step`) as models.
2. `from assms ... have` the facts about the step you need: `system_step_sip_events`, `system_step_safe_generation`, `system_step_store`, the frame lemmas (`System_Frame`), `system_step_writer`.
3. `proof (cases rule: system_step.cases)` and treat each rule; the component's own step is handled by `<c>_step_guarantee` and the position-level lemmas (`finalizer_step_*`, `delete_step_*`, `shard_step_*`).
4. If one big `auto` times out, split by conjunct or by position (`isabelle/CLAUDE.md`, proof tips). New clauses are appended to `live_set` and to `snapshot_links` last.

- `System_Data_Wellformed`: `data_wellformed`, `link_data_wellformed` (in `live_set`). `System_Confinement`: lemma P `protected_blob_index_live`.

## Joint commits
`root_publish_finalize` (Root, Finalize, SIP) and `root_publish_delete` (Root, Delete, SIP) change the register and the master's safe generation in one step, so `link_register_safe` (`System_Generation_Links`) is the equality of the two in every state and
`link_register_safe_step` (`System_Generation_Step`) is short. The SIP events are `Receive_finalize_response`, `Receive_delete_published` (commit) and `Receive_delete_done` (removal of the entry); the SIP rules are `finalize_snapshot_done`, `publish_delete_snapshots`,
`finish_delete_snapshots`. `link_report_copy` (`System_Held_Containers`) is the delete's copy at `Report_deleted`.

## Soundness of the history and the create use case (after `System_Create_Safety`)
- `System_Sound_History`: `link_history_sound` (not in `live_set`: proved by induction over `system_reachable`, `history_sound_at_safe_generation`, D75), `history_sound_finalize`, `names_step`, `delete_start_guards_implied`.
- `System_Snapshot_Safety`: `finalized`, `delete_started`, `safe_data_step` (what a step does to the data at the safe generation: kept, finalize commit, delete commit), `created_snapshot_restorable`, `finalized_stays`, `no_lost_updates`, `finalize_start_blobs_absent`.
- `finalize_data_from_entry` (System_Shard_Copy) has the argument `existing` and says `new_data = finalize_add_snapshot snapshot (entry_shard_results entry) metas existing`, with `results_listed existing (entry_shard_results entry)` when the snapshot is in `existing` (D136).
- `System_Data_Agreement` (after `System_Generation_Safety`, before `System_Headline`): `data_play` (index blobs, root writes in flight, data held by the finalize and the delete), `data_agreement` (`agree_created`, `agree_completed`, `agree_listed`, `agree_ordered` with `entries_ordered`, `signature_order`, `success_keys`), `entries_ordered_step` (SIP level, by `queueing`), `sip_step_follows`, `data_play_cases`, `finalize_formation_ok`, `delete_formation_ok`, `protected_step`, `data_agreement_reachable`, **`finalize_guard_implied`** (D139).
- `System_Metadata_Whole` (after `System_Snapshot_Safety`): `finalizer_fault_step_new_partial`, `snapshot_metadata_whole` (a snapshot with an entry has no partial `snap-` or `meta-` blob), `finalize_start_metadata_clear` (D137).

## Delete, concurrent, scheduling and restore use cases (no new links)
- `System_Delete_Safety` (after `System_Snapshot_Safety`): `delete_is_all_or_nothing`, `snapshot_leaves_only_by_delete`, `delete_leaves_others`, `delete_publishes_removed_data`, `removal_removes_only_unprotected`, `protected_set_covers_safe_data`, `protected_set_covers_root_write`, `removal_keeps_safe_data_blobs`.
- `System_Concurrent_Safety`: `active_shard_snapshots`, `at_most_one_active_shard_snapshot`, `shard_snapshots_queued_behind_active`, `generation_hand_over`, `shard_generations_fresh`, `finalizes_serialised`, `concurrent_snapshots_safe`.
- `System_Scheduling_Safety`: the predicates `at_most_one_active_shard_snapshot`, `no_delete_overlap`, `cleanup_exclusive`, `at_most_one_root_writer` (over `system`), `scheduling_exclusion`, `delete_waits_for_snapshots`, `snapshot_during_delete_queued`, `held_generation_never_listed`, `dedup_blobs_not_removed`; helper lemmas `sip_guarantee_of_reachable`, `links_of_reachable`.
- `System_Restore_Safety`: `restore_writes_nothing`, `restore_footprint_present_and_kept`, `restore_reads_present_blobs`, `restoring_snapshot_not_delete_target`, `restoring_snapshot_stays`, `link_restore_snapshot_in_data`, `restore_started_no_missing_object`, `restore_shards_only_after_task_check`, `restore_task_check_restorable`.

## Generations and the headline theorems (after `System_Restore_Safety`)
- `System_Generation_Safety`: `generations_ordered` (the safe generation is not the corrupted sentinel and is at most the pending generation), `safe_generation_never_decreases` (over `system_any_step\<^sup>*\<^sup>*`), `finalized_snapshot_shards_immutable` (one step: a finalized snapshot with no delete started keeps its shards and references in the data at the safe generation), `finalized_snapshot_blobs_present`, `finalized_snapshot_blobs_never_change` (one step).
- `System_Headline` (last theory): the README section 4 theorems over `system_reachable`, each by citing the use-case theory; the assumptions in prose at its top. The monolith (`System`, `Safety`, `Integrity_*`, ...) no longer exists; the tags `m2`, `m3` keep it.

- Publish_failed joints (D93): `system_step` has `root_fail_answer_finalize` (Root, Finalize, SIP) and `root_fail_answer_delete` (Root, Delete, SIP); component facts `finalizer_fault_step_publish_failed`, `delete_fault_step_publish_failed`, `root_fault_step_answer_failed`, `root_protects_answer_failed`; ghosts `failed_publish_orphans`, `failed_delete_publish_orphans` (System_Steps).
- Root group: `system_step` has the rule `root_fault_alone` (premise `root_fault_alone_step`, `Root_Protocol_Faults`); `system_guarantee` ends with `root_fault_clauses` (`root_fault_closure` in System_Closure, `root_fault_moved` in System_Frame); `root_protects` includes `unresolved_blobs`; `live_indices` includes `unresolved_data_indices` (`unresolved_data_indices_step`, `system_step_generation_mono`, `system_step_root_blob_written` in System_Register_Indices, which now holds the root blob lemmas that were in System_Data_Wellformed).
- Adoption and members (D94 to D101): `system_step` has `root_resolve_adopt` (Root, SIP; `resolve_safe_generation` re-bases entries and deletions); the ghost `system_unresolved` (inserted by the two `Publish_failed` joints when `generation < pending`, emptied by the adoption, which hands the copy over: `adopted_handed`). Live clauses: `link_unresolved` = `link_unresolved_roots`, `_rows`, `_cleanup`, `_copy`, `_shape`, `link_delete_retained`, `link_delete_unheld` (`System_Unresolved_Roots`, `System_Chosen_Generations`, steps in `System_Unresolved_Frame` to `System_Unresolved_Steps`: `link_unresolved_step`, `frozen_step`, `new_member_cases`, `link_unresolved_copy_step`). History: `link_unresolved_sound` with `link_history_sound` (`history_sound_invariants`, `System_Sound_History`). `unheld_generation` (D100) replaces the not-held conjunct of the copy links.

- Failed bulk delete (D102): `Blob_Container.delete_response` has `Delete_failed`; `delete_blobs_ignoring_if_not_exists` is the success or a failure removing any subset (`delete_blobs_cases`). `removal_abandon` (`Removal_Tails_Contract`) is a `removal_step` rule, so `removal_alone` covers it. A step of the tails changes the store by `delete_blobs_effect removed` for a SET `removed` of listed unprotected blobs: `removal_step_shared_cases` (Guarantees), `removal_step_store` (System_Writers), `system_step_store_removed` (System_Held_Generations; its consumers use `generation_ok_removed` and `delete_blobs_effect_def`).

The partial new blob (D103). `Blob_Container.write_blob` (not atomic) has a fourth outcome, `Write_failed` with `partial_content` under a name that held no blob; `write_blob_atomic` (the old definition) is used by the root protocol. `blob_content` gains `Partial_blob_content`; `content_fits` admits it for every name; `present_blobs` counts complete blobs only and `stored_blobs` every stored blob (listings, removal records: `System_Live_Uuids`). `System_Discharge.footprint_present_stays` (a complete blob of a protected footprint stays complete, from `system_step_store(1)`), `System_Headline.written_before_referenced` and `complete_blobs_stay`. Every other headline theorem is unchanged and now says 'complete'.

- The zombie world (D104): `System_Zombies` (after `System_Headline`): `master_tenure`, `zombie_world`, `zombie_takeover_step` (the takeover of `system_takeover` guarded by `takeover_allowed`, A21; the old master's finalize, delete and root write may be in flight), `cluster_state_frozen`, `zombie_step` (`master_deposed`, `master_takes_office`, `master_step`, `zombie_write`), `zombie.reachable`, `zombie_reachable_projects`, `deposed_step_cluster_state_frozen`, `zombie_removal_removes_only_unprotected`, `zombie_blobs_immutable` and the restated headline theorems `zombie_*`. `system` is unchanged.

- Late landing of a root write (D105): `root_inflight`, `root_late_landing`, `root_inflight_ok`; `system_step_inflight`, `system_step_inflight_below` (System_Register_Indices); `inflight_data_indices` in `live_indices`; `root_resolving_operation`, `unresolved_blobs_adoptable` with in-flight data, `r3_adopt` (System_Unresolved_Answers); `frozen_step` and `new_member_cases` by member; `awaiting_data_sound`, `resolving_new_blob` (System_Sound_History); `no_lost_updates` restated. The adoption keeps `system_unresolved` when the candidate is the safe generation.

- Ambiguous cluster-state tasks (D106): no rule of its own. An ambiguous cluster-state task is the task's step followed by `master_deposed`; a retried create is a second create with a fresh snapshot id (A3, JAVA-8 assumed fixed); the headline theorems hold for every interleaving of both.

- Several repositories (after `System_Remote_Reader`): `Repositories_Service` (`project_repo`, `repositories_initial`, `repositories_step`, `repositories_reachable`, `repositories_step_frame`, `repositories_reachable_local` (the lifting lemma), `repositories_joint_step`, `joint_step_rtranclp`, `joint_reachable_independent`, `physical_blob`, `container_paths_disjoint`, `physical_address_injective`) and `Repositories_Headline` (`repositories_isolation`, `repositories_guarantee_holds` and one `repositories_*` theorem per headline, zombie and remote reader theorem). No earlier theory changed.
- The remote reader: `Remote_Reader_Contract` (`reader_local`, `reader_step`, `highest_root_data`, `reader_guarantee`) and `System_Remote_Reader` (after `System_Zombies`): `remote_world`, `state_history`, `state_deleted`, `world_step`, `remote.reachable`; `lives_on`, `lives_on_step`, `root_data_stays`, `system_step_generation_pending`, `root_at_or_above_safe_intact`, `highest_root_lives_on`, `lives_on_restorable`, `world_ok`, the theorems `remote_observed_snapshot_restorable`, `remote_restore_fails_only_after_delete_or_rewrite` (a failed restore of the reader: the snapshot's delete started or a finalize has been rewriting its metadata, ghost `world_rewritten`, `state_rewritten`), `highest_root_intact`. `system` is unchanged. Store weakening (M12.2): `Blob_Container` has `Read_failed`, `read_blob_failed`, `write_blob_overwriting` (+ `_cases`, `_frame`, `_keeps_old`) and a `list_blobs_by_prefix` that is any subset of the present names; `Restore_Snapshot_Contract.restore_read_fails` (a case of `restore_finish`); `Finalizer_Faults.finalize_write_metadata_blob_failed` has the guard A23; `System_Store_Typed.store_typed_write_overwriting`.

## The repository cleanup (M10.2, D126)
- `System_Steps`: `held_indices`, `repository_cleanup_removals`, `repository_cleanup_ready` and the rule `repository_cleanup_list` (Removal only). SIP's cleanup entry and SIP-G4 are older (`start_repository_cleanup`, `finish_repository_cleanup`).
- `System_Live_Clauses`: `cleanup_list_blobs`, `cleanup_list_containers`, `cleanup_ready_entries`, `cleanup_list_fresh`. `System_Held_Containers`: `removal_step_shape` (fourth disjunct). `System_Dropping_Containers`: `cleanup_dropped`, `cleanup_dropped_ok`. `System_Headline`: `repository_cleanup_list_unreferenced`, `repository_cleanup_containers_unprotected`, `repository_cleanup_keeps_restorable_blobs`.

- M11.2 (the takeover with an operation in flight): `System_Steps` has `system_takeover`, `takeover_allowed` (A21), `takeover_inflight`, `takeover_orphans`, the rule `master_takeover` and `same_except_slot`; `System_Chosen_Generations` has `completed_holder` and `copy_related` (the relation of a data generation to the master's copy: equal, or extended and unheld, or held by a completed entry), with `sip_step_completed_holder`, `finalize_state_holder`; `System_Handed_Copy` has `holder_finalize_response`, `handed_resolve_case`; `System_Unresolved_Steps` has `copy_related_plain`, `copy_related_keep`, `delete_await_copy`; `System_Unresolved_Shape.new_member_cases` has the two takeover cases; `Finalizer_Contract` has `metadata_clear`, `metadata_overwritten`.

Format versions and store types (data level, imported by no system theory): `Repository_Format` (`min_compatible_version`, `written_features`, `format_independent_of_nodes`, `delete_advances_format`, `entry_version_lossless_after_delete`, A24) and `Blob_Container_Store_Types` (`write_blob_replacing`, `atomic_replace_guard`, `write_root_blob`).

## The full-cluster restart (M16.1, D147)

`System_Steps`: `restart_copy`, `restart_handed`, `system_restart` (the step; its guard is that every shard record has ended), `restarted` (the same, not unfolded by `simp`), the rule `full_cluster_restart`. `restarted_effects` (`System_Shard_Copy`) gives the safe generation, the store, the handed set, the copy and the entries after it. `system_step_copy_cases` has `restarted` as its last disjunct and `system_step_copy_cases_other` is the lemma without it. `restart_twin` (`System_Unresolved_Answers`) is the takeover of the same state, for statements that read only store, register, root, finalize, delete and unresolved data. `System_Handed_Copy`: `restart_copy_extends`, `restart_copy_extends_success`, `restart_copy_extends_holder`, `copy_related_restart`, `restart_not_held`. `System_Zombies`: the world step `master_restarts`, `restart_reachable`, `restart_keeps_repository`, `restart_drops_queues`, `restart_repository_never_corrupted`, `restart_no_published_snapshot_lost`, `restart_no_generation_lost`, `restart_removes_nothing`. `Repositories_Headline`: `repositories_restart_reachable`.

## The repository object's view

Imported by no other theory: a world beside the system like the remote reader's, so every system theorem applies to the system of a reachable view world (`view_world_ok_reachable`).

- `Repository_View` (`repository_view`, `view_best_effort`, `view_start`, `view_reads`, `view_cache_after`, the steps `view_apply_metadata`, `view_apply_generation`, `view_load`, `view_reset_after_failed_load`, `view_restart`, `view_step`) and `System_Repository_View` (`view_world`, `state_roots`, `view_world_step`, `view.reachable`, `roots_consistent`, `view_world_ok`, `view_read_is_root`, `view_read_at_register_is_safe_data`, `create_task_checks`, `view_create_indices_ok`, `view_finalize_guard_implied`, `view_restore_start_safe`). `system` and `system_step` are unchanged; the view is a world like the remote reader's.
