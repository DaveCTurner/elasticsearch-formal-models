# M5.6 attempt report (formerly M5.7 to M5.9): preservation of the live set and the unconditional closure

Status: in progress, stopped at a committed building point. The session builds clean, no `sorry`. `system_guarantee_and_live_set` still uses **one** locale hypothesis for the live set
(`obligation_live_set_preserved_l3`) and the six rely obligations of `System_Obligations` remain hypotheses, so `system_guarantee_holds` is not yet unconditional.

## Per clause
- **L4** (`live_root_blobs_step`): proved. Pieces: `sip_step_safe_generation`, `removal_root_in_list`, `removal_internal_lists`, the new clause `live_publications`. D26.
- **L1a** (`live_used_uuids_step`): proved. The evidence is carried by the components (D27): `shard_generations_used` in `finalize_position_ok`, `delete_list_uuids_used` and `rewrite_blobs_in_shards` in `delete_position_ok`.
- **L1b** (`live_fresh_snapshots_step`): proved, under L3 (it uses `live_containers` for the blobs a tail finds in a dropped container). D33. New pieces:
  - `System_Entry_Links`, `System_Write_Slot_Links`, `System_Marker_Links`, `System_Store_Links` (the former `System_Snapshot_Links`, split by link family; `snapshot_links` and `snapshot_links_step` are in `System_Store_Links`): `snapshot_links` = `live_entries_created`, `link_finalize_created`, `link_finalize_slot`, `link_delete_slot`, `link_markers`, `link_store`, each preserved by every step
    (`snapshot_links_step`). The shard snapshotter needed no new clause (`shard_assigned` is in every position). D32. `store_new_blob`, `finalizer_step_new_snapshot_blob`, `shard_step_new_snapshot_blob`.
  - `live_delete_listed` (conjunct of `live_set`): the blobs a delete has listed are named after minted snapshots with no entry (`present_blob_dead`, `delete_step_listed`).
  - `executing_queued` (D31): a conjunct of `sip_guarantee`: while a delete executes, every shard of every entry is queued.
- **Clause definitions corrected** (D34): `finalize_indices`/`delete_indices` are empty after the report (the old L3 was false: a finalize that has reported keeps its data while a later delete drops its index).
- **A11 re-encoded on the delete side** (D36 to D40; supersedes D35): the create-side guard is gone. `Delete_published result preserved` carries the index ids of the entries at the commit; `delete_removals .. preserved`
  drops `removed_containers .. - preserved`; `delete_position_ok` says `exists preserved` after the commit. A create resolves index ids as the Java does (`create_indices_ok`: an id of the safe data, an id of an entry, or fresh
  outside the ghost `system_minted_indices`), and does not run between the register commit and the master's safe-generation update (the create reads the data current at its step). `link_entries_minted` (entries' indices are minted) is proved
  (`snapshot_links`). `sip_step_entry_indices`, `sip_step_active_stays`, `system_markers_new`, `shard_result_removes_markers` are proved and available.
- **L3 status (second session):** in `System_Container_Links`: `link_markers_init` (A) proved; `live_indices` defined; the growth lemmas for entries (`live_indices_entries`, with the create guard), shard records
  (`live_indices_records`, from A) and restores (`live_indices_restores`, from the D42 guard) proved; `finalizer_step_shape` proved. Still to do: `delete_step_shape` (a first attempt with one big `auto` timed out; prove it case by case),
  the growth lemmas for the finalize, the delete and the register's data (the latter needs only the guarantee and the commit guards), links B, C1, C2, D, E, F, G, the restated clause, its proof, then L2 and the obligations.
- **L3 status (third session):** theories `System_Index_Growth`, `System_Root_Data_Link` and `System_Register_Indices` (formerly the session `Snapshots_Growth`, now merged into `Snapshots`: `delete_step_indices`, `finalizer_step_indices` in `System_Index_Growth`; `link_root_data*` in `System_Root_Data_Link`; `root_step_generation_change`, `register_indices_step` in `System_Register_Indices`; iterate with `process_theories -d . Snapshots.<Theory>`). Proved:
  `delete_step_indices` and `finalizer_step_indices` (component level: the indices a delete or a finalize names grow only when it reads the data at its `expected` generation, or, for the finalize, when it starts with the
  results of its snapshot), `link_root_data` with `link_root_data_initial` and `link_root_data_step` (the data of the root write in flight is the `new_data` of the finalize or delete at `Await_publication`; link D),
  `root_step_generation_change`, and `register_indices_step`: `register_indices sys' subseteq register_indices sys union finalize_indices sys union delete_indices sys` under the guarantee and `link_root_data`.
  `finalize_indices` now also names, at `Write_snapshot_metadata`, the metadata indices and the indices of the existing data (System_Live_Clauses).
  Still to do for LIM, in this order: (B) `system_results (snapshot entry) key /= None -> shards entry key /= None` for every entry, with `system_results snapshot key /= None -> snapshot in system_created`
  (the shard_result rule records only keys the entry holds as `Shard_init`; the entry's shard keys never change, `hand_over_shard` keeps them; the finalize start then gives results indices within `entry_indices`);
  (C) at a finalize at `Read_existing_data _ _ e` or a delete at `Read_old_data _ e`, `e = generation register` (so `safe_data_indices store e` is within `register_indices`; needs: register generation = safe generation unless a
  finalize is at `Report_finalized` or a delete at `Report_deleted`, from `link_finalize_slot` and `link_delete_slot`, since `Finalize_start` and `Delete_start` carry the safe generation and the starts require a free slot);
  then LIM for the finalize and the delete (`finalizer_step_indices`, `delete_step_indices`), the restated `live_containers`, its proof, L2, the obligations. Links E, F (existing/run_old is the data at expected) and G are as in D43;
  F is no longer needed for growth because the indices of the data read are carried in `finalize_indices`/`delete_indices` from the read onwards.
- **L3**: not proved (hypothesis `obligation_live_set_preserved_l3`; `live_containers` still has the create-side form and must be restated). **Plan as worked out in the second session (D43):**
  - Define `live_indices sys` = `entry_indices` + `shard_record_indices` + `finalize_indices` + `delete_indices` + `restore_indices` (new: the requested indices of the restore runs) + `safe_data_indices store (generation register)`.
    Restated L3: a container left of a record is not in `live_indices` and is in `system_minted_indices`; the same for the containers of the delete's removals at `Emit_removal_list` (a virtual record, D15), where `delete_indices` is empty.
  - Core lemma LIM: `live_indices sys' subseteq live_indices sys union event_indices event` for every step (6 set lemmas, one per component). L3 for old records is then one line with `create_indices_ok` (a create takes an id of the safe data, of an entry, or an unminted id;
    the guard `generation register = safe_generation` makes `safe_data_indices` the register's), and `live_indices subseteq minted` is a free consequence.
  - Links LIM needs (each a conjunct of a `container_links` definition, preserved by every step, style of `snapshot_links`): (A) `link_markers_init` DONE (a marker names an entry whose shard is `Shard_init`; gives shard records subseteq entry indices);
    (B) results of a snapshot name keys of its entry; (C1) the register's generation is the safe one except while a finalize is at `Report_finalized` or a delete at `Report_deleted` (then it is the published one); (C2) a finalize or delete position that has not reported
    has `expected = safe_generation`; (D) the root operation's data is the `new_data` of the finalize or delete at `Await_publication`; (E) at `Report_deleted` the entries are within the `preserved` set of `removals` (no create in that window, D40);
    (F) `existing` / `run_old` equal the data at `expected` (use `roots_are_written_data` and `root_written_data`, which a root step never overwrites, instead of editing the finalizer or delete guarantee);
    (G) restores: the rows of a run's snapshot are in the data at the register's generation and in the position data, the snapshots of a run are in `restores`, a started deletion's snapshots are the delete's targets and avoid the runs (SIP `restores_not_deleted`).
    The restore links are needed only to show that a delete's dropped containers are not requested by a restore (the rows of a snapshot that is not a target survive in the new data).
  - Obligations from L3 (no step induction): a state lemma P that a footprint blob in container `i` has `i` in `live_indices` (needs data of the store to have `shard_generations` only for indexed indices, from the writers' data), applied at `sys'` with L3 of `sys'`
    (`others_step Removal` leaves the records alone); a writer lemma W (a new blob in container `i` has `i` in `live_indices sys`: shard in a record key, finalize in a metadata index, delete in a shard of the old data, root none) for `containers_unwritten`,
    and for the store clause `a present blob's index is minted`. The listed-blob obligation and the two emission obligations use L1, L4 and the links.
  - D42 (guard on the restore start) was needed because `restore_start` takes the generation as a parameter.
- **Candidate separate issue (not added to `JAVA_ISSUES.md`):** `SnapshotsService.submitCreateSnapshotTask` (`SnapshotsService.java:372-390`) captures the `RepositoryData` before the cluster-state task and only resubmits when the `RepositoryMetadata`
  changed (lines 2073-2093); `BlobStoreRepository.cacheRepositoryData` is called after the commit task (line 3269), but `getRepositoryData` falls back to loading the new generation when the cache is behind `latestKnownRepoGen`. I could not find a window
  where a create resolves against data older than the safe generation of the state its task sees, but the guarantee depends on the metadata comparison, so the maintainer may want to confirm it.
- **L2** and the derivation of the six obligations (`obligation_removal_*`, `obligation_marker_published`, the two emission obligations) from the clauses and "a writer's new blobs have indices named by its state": not started.

## Java check (index id resolution)
`RepositoryData.resolveNewIndices` (`RepositoryData.java:584-598`): an index name uses the id in the data of the safe generation, else the id of an in-flight entry (`SnapshotsService.java:2241-2244` passes the running entries' indices),
else a fresh id. So two concurrent creates of a new index name get the **same** id, the second following the first's entry. The model takes the index ids of a create as arbitrary keys, a superset (the same id and a different id are both
possible), and the clauses count entries and shard records (`entry_indices`, `shard_record_indices`) as reaching an index id between the create and the finalize, so a following create is not in conflict with the guard (the guard only removes
ids of dropped containers, which no entry names, L3).

## Build
`cd snapshots/isabelle && python3 -I ../../ZenWithTerms/isabelle-simple/format_isabelle.py *.thy && /Applications/Isabelle2025-2.app/bin/isabelle build -o threads=1 -o timeout=1000 -o quick_and_dirty=false -D .`
final line: `0:01:57 elapsed time, 0:01:51 cpu time, factor 0.96`.

## Fourth session (M5.6): links B and C and LIM proved
- **Link B** `link_results` (`System_Result_Links`): `link_results_initial`, `link_results_step` (assumes `system_guarantee`, `live_entries_created`, `link_results`). New relation `entry_keeps` (same snapshot, same shard keys) with `sip_step_entries_keeps`.
- **Link C** (`System_Generation_Links`, `System_Generation_Step`): `link_register_safe` and `link_expected_safe` with `_initial` and `_step` lemmas (the second needs `link_finalize_slot`, `link_delete_slot`; the first also `system_guarantee`), and
  `expected_is_register_generation(1,2)`. Component facts: `finalize_published`/`delete_published`, `finalizer_step_published|expected|reported|root_published|quiet`, `delete_step_shape` and the `delete_step_*` lemmas, `sip_step_safe_cases`, `root_step_published`, `slots_exclusive`. D50.
- **LIM, item (3)** (`System_Live_Indices`): `finalizer_step_live`, `delete_step_live`, `system_step_finalizer`, `system_step_deleter`, and `live_indices_step`: under the guarantee, the slot links, `link_register_safe`, `link_expected_safe`, `link_results`, `link_markers_init`, `link_root_data`, an index of `live_indices sys'`
  is in `live_indices sys` or is not in `system_minted_indices sys`.
- `container_links` (in `System_Live_Indices`) is the conjunction of `link_markers_init`, `link_root_data`, `link_results`, `link_register_safe`, `link_expected_safe`, with `container_links_initial` and `container_links_step` (assumes `system_guarantee`, `snapshot_links`, `container_links`); it is not yet part of `live_set`.
- **Still to do, in order:** (a) add `container_links` to the live set (`live_set_initial`, `system_guarantee_and_live_set`);
  (b) restate `live_containers` (L3) on the delete-side A11 basis, with a virtual record for a delete at `Emit_removal_list`, and prove it from `live_indices_step`, `create_indices_ok` and the delete's `preserved` (link E for `Report_deleted`; restore link G where a restore requests a dropped container);
  (c) derive the six rely obligations and the two emission obligations; (d) L2; (e) drop the locale hypotheses and state `system_guarantee_holds_unconditional`.
- **Locale hypotheses remaining: seven** (unchanged). Build: `isabelle build -o threads=1 -o timeout=1000 -o quick_and_dirty=false -D .` finishes clean (about two minutes, one session; `process_theories` cannot be used for new theories because the session `Snapshots` is not found as a logic from a Draft session with this ROOT).
- Pitfalls found: in `cases rule: system_step.cases` the case variables are in order of first occurrence in the rule (`finalize_request request sip_after finalize_after`); `proof` with a chained disjunction on a negated goal picks `notI`: use `elim disjE` or `consider`; a free variable named `generation` clashes with the record field.
