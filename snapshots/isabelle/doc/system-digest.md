# Digest of the System_* theories (read this, then read only line ranges)

Line numbers are as of the M5-R split and drift; `grep -rn NAME doc/index` gives the current range (see `doc/theory-index.md`). The theories form one import chain in `ROOT` order.
Every clause or link is a `system => bool` definition `C`, with `C_initial` (for `system_initial`) and `C_step` (assumes `system_guarantee sys`, the earlier links, `system_step participants sys sys'`).

## State, views, steps
- `System_State` (131 lines): `system_shared` L60 (store, statuses, shard results, metadata; extends `repository_ghosts`), `system` L68 (the components' local states, `system_common`, the ghosts `system_created`,
  `system_minted_indices`), `protection_view` L106, `component` L122 (Sip, Shard, Root, Finalize, Delete, Removal, Restore).
- `System_Views` (435): per component `<c>_view`/`<c>_inject` (shard L19, root L42, finalize L61, delete L85, restore L106), `removal_shared_of` L135, the footprints `<c>_footprint_state` L170 to L200,
  `snapshot_status_blobs` L161, `system_protected` L203 (union of the footprints and the status blobs).
- `System_Steps` (460): `system_initial` L67, `system_guarantee` L86 (the SIP guarantee plus every component's guarantee), `sip_local_event` L105, `event_snapshots` L138, `event_indices` L148,
  `entry_indices` L156, `safe_data_indices` L162, `create_indices_ok` L174, `record_shard_result` L188, `restore_starts_safe` L210, **`system_step participants sys sys'`** (inductive, L220 to L435: `sip_alone`, then one rule per
  component step and per joint event), `system_any_step` L439, `system_reachable` L444, `others_step` L454.
- `System_Frame` (337): the frame lemmas (`system_step_frame_locals` L114, `..._metadata`, `..._results`, `..._snapshot_statuses`; `sip_moved`, `shard_moved`, `root_moved` L189 to L207), and `*_closure`-style facts that a component that moves keeps its guarantee.
- `System_Writers` (491): `<c>_writes` L16 to L86 (who writes the shared part), `snapshot_status_published` L88, `system_step_writer` L97, `record_read_uuid_used` L230.
- `System_Step_Writes` (389): `new_blob_written` L24, `uuids_used_after` L35, `system_guarantee_no_overwrite` L67, **`system_step_store`** L70 (what any step does to each blob).
- `System_Discharge` (547): the rely obligations that follow from `system_step_store`: `obligation_<component>_<conjunct>` (shard_fresh L49, root_roots_unwritten L122, finalize_metadata_unwritten L148, ...), `system_dc_g2`.

## The links (the facts that connect components), one chain
- `System_Entry_Links` (287): `blob_derived_snapshot` L15, `entry_snapshots` L26, `live_entries_created` L79 (the entries name only created snapshots), `entry_grows` L124 with `hand_over_shard_grows`, `start_queued_shards_grows`.
- `System_Write_Slot_Links` (747): `finalize_position_snapshot` L143, `finalize_position_emitting` L180, `delete_position_emitting` L217, `link_finalize_created` L294, `link_finalize_slot` L394, `link_delete_slot` L402.
- `System_Snapshot_Status_Links` (561): `link_snapshot_statuses` L17, `step_entries_started` L265, `step_entry_snapshots`, `store_new_blob` L443 (every new blob of a step is named after a snapshot or UUID of a writer), `shard_record_snapshot_status` L550.
- `System_Store_Links` (276): `link_store` L16 (blobs named after a snapshot belong to a minted snapshot), `link_entries_minted` L207, **`snapshot_links`** L243 (conjunction of all the links above) and `snapshot_links_step` L260.
  `link_store_step` L40 is the model for a long per-rule proof (`system_step.cases` and one `case` per component).
- `System_Delete_Listed` (678): `delete_position_listed` L46, `present_blob_dead` L248, **`live_delete_listed`** L344, `has_active` L474, `system_snapshot_statuses_new` L623, `shard_result_removes_snapshot_statuses` L667.

## The live set (the clauses L1a, L1b, L3, L4 and their friends)
- `System_Live_Clauses` (368): the names the other components hold (`removal_record_blobs` L47, `shard_record_indices` L54, `finalize_indices` L66, `delete_indices` L93), the clauses **`live_used_uuids`** (L1a) L109,
  **`live_fresh_snapshots`** (L1b) L115, **`live_containers`** (L3) L122, **`live_root_blobs`** (L4) L131, **`live_publications`** L212, `live_publications_step` L236, the safe generation only grows (`system_step_safe_generation`).
- `System_Live_Roots` (369): `removal_root_in_list`, `removal_internal_lists`, `delete_removals_root_below`: the removal lists and the root blobs (L4 pieces).
- `System_Live_Uuids` (341): `removal_internal_blobs`, `cleanup_blob_uuid`, `delete_removals_uuid` (L1a pieces).
- `System_Live_Set` (345): `listable_blobs` L18, `removal_internal_listable`, `delete_removals_derived`, **`live_set`** L323 (the conjunction: used_uuids, fresh_snapshots, containers, root_blobs, publications, snapshot_links, delete_listed), `live_set_initial` L333.
  `live_set` now lives in `System_Dropping_Containers`. The step lemma for the whole set is `system_guarantee_and_live_set` in `System_Closure`; no live-set hypothesis remains.

## The L3 clause and the restore links (done)
- `System_Record_Links`: `link_records_active`. `System_Restore_Links` (restores and the master), `System_Register_Restore_Data` (`link_old_data`), `System_Restore_Rows` (`link_restore_rows`): `link_restores`, `link_delete_targets`, `link_old_data`, `link_restore_rows` (each with `_initial`, `_step`), the lemma `link_restore_data_holds`, `register_data`, `register_data_kept`, `system_step_register_cases`, `system_step_restore_cases`.
- `System_Dropping_Containers`: `live_minted`, `link_store_minted`, `link_runs_minted`, `dropping`, `dropping_containers` (+ `_initial`, `_step`, `_live_containers`), `system_step_new_blob_live` (a new blob's container is a live index), and **`live_set`** with `live_set_initial` at the end.
- `System_Removal_Obligations`: derived rely obligations (`obligation_removal_containers_unwritten`).

## L3 groundwork (older notes)
- `System_Container_Links` (411): `link_snapshot_statuses_init` L17, `restore_indices` L143, `register_indices` L178, `live_indices` L182, growth lemmas `live_indices_entries` L206, `live_indices_records` L231, `live_indices_restores` L277, `finalizer_step_shape`.
- `System_Index_Growth` (236): `delete_step_indices` L40, `finalizer_step_indices` L156 (component level: the indices a delete or finalize names grow only when it reads the data at its expected generation).
- `System_Root_Data_Link` (306): `link_root_data` (the root write in flight carries the data of the awaiting operation), `link_root_data_initial` L83, `link_root_data_step` L113.
- `System_Register_Indices` (153): `root_step_generation_change` L11, `register_indices_step` L69. Plan and remaining links: `steps/M5-9-report.md`.

## The held-generation links (M5.6; in ROOT after `System_Chosen_Generations`, which holds `live_set_base`)
- `System_Held_Generations`: `held_generation`, `generation_blobs`, K1 `link_held_ok`, K2 `link_held_unlisted` (+ `_initial`, `_step` lives in `System_Held_Containers`).
- `System_Held_Containers`: removal tail shapes, K2c `link_held_containers`, K3c `link_held_pending_containers`, `pending_blobs`, `pending_containers`, `link_held_unlisted_step`.
- `System_Copy_Links`: L_fc `link_finalize_copy`, L_fd `link_delete_copy`, `link_held_cleanup` (K3a).
- `System_Cleanup_Links`: L_rw `link_rewrites_fresh`, `link_held_cleanup_step`, `delete_no_records`.
- `System_Snapshot_Status_Records`: `link_snapshot_statuses_exact`, `link_records_init`.
- `System_Flight_Removals`: `link_flight_removals`, `link_held_pending_blobs` (K3), and **`live_set`** (`live_set_base` plus the twelve clauses above; `live_set_initial`).
- `System_Shard_History` (after `System_Flight_Removals`): `generation_entries`, `generation_extends`, `success_files`, `shard_chain_ok`, **`link_shard_chain`** (D72), its steps (`sip_step_chain`, `chain_transfer`, `shard_chain_ok_report`, `shard_chain_ok_finalize`, **`link_shard_chain_step`**) and `chain_covered`.
- `System_Success_Blobs` (after `System_Shard_History`): `link_success_blobs`, `success_origin`, `link_success_blobs_step`, `chain_results_ok`, and **`live_set`** = `live_set_held` (the former `live_set`), `link_shard_chain` and `link_success_blobs`.
- `System_Create_Safety` (after `System_Unconditional`): the use-case theorems at the system layer (`repository_never_corrupted`, `index_blobs_write_once`, `blobs_never_overwritten`, `generation_monotonic`, `blobs_immutable`, `finalize_start_guards_implied`).
- `System_Closure`: `live_set_base_step` and `live_set_step` (the latter needs only `finalize_closure`, not `system_closure`, so it precedes the obligation for the removal lists).

## Obligations and closure
- `System_Obligations`: `obligation_snapshot_status_previous` is a theorem (K1 and `link_snapshot_statuses_exact`); the locale `system_obligations` is removed (M5.6 done, D66), so no hypothesis remains. History: it had one hypothesis, `obligation_removal_listed_blobs_unprotected`
  (the finalize and delete list halves and the container obligations are theorems: `System_Confinement` lemma P, `System_Closure` `live_set_step`) (`..._containers_unwritten` is now a lemma of `System_Removal_Obligations`); derived `obligation_shard_snapshot_statuses` L103.
- `System_Closure`: the `<c>_environment` lemmas, `<c>_closure`, `live_set_base_step`, `live_set_step`, `obligation_removal_container_blobs_unprotected`. Then `System_Listed_Footprints`, `System_Listed_Steps` and `System_Listed_Blobs` (the two-state proof of `obligation_removal_listed_blobs_unprotected`: `newly_ok`, `protected_new`, per-component `<c>_part`), then `System_Unconditional` (`removal_environment`, `removal_closure`, `system_closure`, `system_guarantee_and_live_set`, `system_guarantee_holds`, `system_guarantee_holds_unconditional`).

## Per component (contract theory prefix; position type; step relation; guarantee; footprint)
| Component | Prefix | Position | Step | Guarantee | Footprint |
| --- | --- | --- | --- | --- | --- |
| SIP (master's entries) | `Snapshots_In_Progress*` | `snapshot_entry`, `deletion_entry`, `sip_state` | `sip_step` L466 | `sip_guarantee` | none (blob free) |
| SH shard snapshotter | `Shard_Snapshotter_*` | `shard_snapshot` | `shard_snapshotter_step` L301 | `shard_guarantee`, `shard_position_ok` L480 | `shard_footprint_state` (System_Views) |
| RP root protocol | `Root_Protocol_*` | `root_write` | `root_protocol_step` L244 | `root_guarantee` | `root_footprint_state` |
| FN finalizer | `Finalizer_*` | `finalize_position` | `finalizer_step` L356 | `finalizer_guarantee`, `finalize_position_ok` L614 | `finalize_position_footprint` |
| delete | `Delete_Snapshots_*` | `delete_position`, `delete_run`, `shard_progress` | `delete_step` L490 | `delete_guarantee`, `delete_position_ok` L741 | `delete_position_footprint` |
| removal tails | `Removal_Tails_*` | removal records (`removal_local`) | `removal_step` L222 | `removal_guarantee` | removal lists via `removal_shared_of` |
| restore | `Restore_Snapshot_*` | `restore_master_position`, `restore_shard_position`, `restore_run` | `restore_step` L429 | `restore_guarantee` | `restore_footprint_state` |
(Each contract theory holds the datatypes, the step and the guarantee; `_Rely` the rely, `_Steps` and `_Writes` the per-rule guarantee lemmas, `_Footprint` the footprint where there is one.)

## The proof pattern for a clause preserved by every rule
1. Open `System_Store_Links.thy` L40 (`link_store_step`) or `System_Live_Clauses.thy` L236 (`live_publications_step`) as models.
2. `from assms ... have` the facts about the step you need: `system_step_sip_events`, `system_step_safe_generation`, `system_step_store`, the frame lemmas (`System_Frame`), `system_step_writer`.
3. `proof (cases rule: system_step.cases)` and treat each rule; the component's own step is handled by `<c>_step_guarantee` and the position-level lemmas (`finalizer_step_*`, `delete_step_*`, `shard_step_*`).
4. If one big `auto` times out, split by conjunct or by position (CLAUDE.md, proof tips). New clauses are appended to `live_set` and to `snapshot_links` last.

- `System_Data_Wellformed`: `data_wellformed`, `link_data_wellformed` (in `live_set`). `System_Confinement`: lemma P `protected_blob_index_live`.

## Joint commits (M5-AC)
`root_publish_finalize` (Root, Finalize, SIP) and `root_publish_delete` (Root, Delete, SIP) change the register and the master's safe generation in one step, so `link_register_safe` (`System_Generation_Links`) is the equality of the two in every state and
`link_register_safe_step` (`System_Generation_Step`) is short. The SIP events are `Receive_finalize_response`, `Receive_delete_published` (commit) and `Receive_delete_done` (removal of the entry); the SIP rules are `finalize_snapshot_done`, `publish_delete_snapshots`,
`finish_delete_snapshots`. `link_report_copy` (`System_Held_Containers`) is the delete's copy at `Report_deleted`.

## M6.1 additions (after `System_Create_Safety`)
- `System_Sound_History`: `link_history_sound` (not in `live_set`: proved by induction over `system_reachable`, `history_sound_at_safe_generation`, D75), `history_sound_finalize`, `names_step`, `delete_start_guards_implied`.
- `System_Snapshot_Safety`: `finalized`, `delete_started`, `safe_data_step` (what a step does to the data at the safe generation: kept, finalize commit, delete commit), `created_snapshot_restorable`, `finalized_stays`, `no_lost_updates`, `finalize_start_blobs_absent`.
- `finalize_data_from_entry` (System_Shard_Generation_Links) now has the argument `existing` and says the snapshot is new and `new_data = add_snapshot snapshot (entry_shard_results entry) metas existing`.

## M6.2 to M6.5 additions (use-case theorems, no new links)
- `System_Delete_Safety` (after `System_Snapshot_Safety`): `delete_is_all_or_nothing`, `snapshot_leaves_only_by_delete`, `delete_leaves_others`, `delete_publishes_removed_data`, `removal_removes_only_unprotected`, `protected_set_covers_safe_data`, `protected_set_covers_root_write`, `removal_keeps_safe_data_blobs`.
- `System_Concurrent_Safety`: `active_shard_snapshots`, `at_most_one_active_shard_snapshot`, `shard_snapshots_queued_behind_active`, `generation_hand_over`, `shard_generations_fresh`, `finalizes_serialised`, `concurrent_snapshots_safe`.
- `System_Scheduling_Safety`: the predicates `at_most_one_active_shard_snapshot`, `no_delete_overlap`, `cleanup_exclusive`, `at_most_one_root_writer` (over `system`), `scheduling_exclusion`, `delete_waits_for_snapshots`, `snapshot_during_delete_queued`, `held_generation_never_listed`, `dedup_blobs_not_removed`; helper lemmas `sip_guarantee_of_reachable`, `links_of_reachable`.
- `System_Restore_Safety`: `restore_writes_nothing`, `restore_footprint_present_and_kept`, `restore_reads_present_blobs`, `restoring_snapshot_not_delete_target`, `restoring_snapshot_stays`.

## M6.6 additions (after `System_Restore_Safety`)
- `System_Generation_Safety`: `generations_ordered` (the safe generation is not the corrupted sentinel and is at most the pending generation), `safe_generation_never_decreases` (over `system_any_step\<^sup>*\<^sup>*`), `finalized_snapshot_shards_immutable` (one step: a finalized snapshot with no delete started keeps its shards and references in the data at the safe generation), `finalized_snapshot_blobs_present`, `finalized_snapshot_blobs_never_change` (one step).
- `System_Headline` (last theory): the README section 4 theorems over `system_reachable`, each by citing the use-case theory; the assumptions in prose at its top. The monolith (`System`, `Safety`, `Integrity_*`, ...) no longer exists; the tags `m2`, `m3` keep it.
