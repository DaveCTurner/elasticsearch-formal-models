# M5.6 attempt report (formerly M5.7 to M5.9): preservation of the live set and the unconditional closure

Status: in progress, stopped at a committed building point. The session builds clean, no `sorry`. `system_guarantee_and_live_set` still uses **one** locale hypothesis for the live set
(`obligation_live_set_preserved_l3`) and the six rely obligations of `System_Obligations` remain hypotheses, so `system_guarantee_holds` is not yet unconditional.

## Per clause
- **L4** (`live_root_blobs_step`): proved. Pieces: `sip_step_safe_generation`, `removal_root_in_list`, `removal_internal_lists`, the new clause `live_publications`. D26.
- **L1a** (`live_used_uuids_step`): proved. The evidence is carried by the components (D27): `shard_generations_used` in `finalize_position_ok`, `delete_list_uuids_used` and `rewrite_blobs_in_shards` in `delete_position_ok`.
- **L1b** (`live_fresh_snapshots_step`): proved, under L3 (it uses `live_containers` for the blobs a tail finds in a dropped container). D33. New pieces:
  - `System_Snapshot_Links` (new theory): `snapshot_links` = `live_entries_created`, `link_finalize_created`, `link_finalize_slot`, `link_delete_slot`, `link_markers`, `link_store`, each preserved by every step
    (`snapshot_links_step`). The shard snapshotter needed no new clause (`shard_assigned` is in every position). D32. `store_new_blob`, `finalizer_step_new_snapshot_blob`, `shard_step_new_snapshot_blob`.
  - `live_delete_listed` (conjunct of `live_set`): the blobs a delete has listed are named after minted snapshots with no entry (`present_blob_dead`, `delete_step_listed`).
  - `executing_queued` (D31): a conjunct of `sip_guarantee`: while a delete executes, every shard of every entry is queued.
- **Clause definitions corrected** (D34): `finalize_indices`/`delete_indices` are empty after the report (the old L3 was false: a finalize that has reported keeps its data while a later delete drops its index).
- **Guard extended** (D35, JAVA-10): the create guard also covers the interval in which a delete is started (`Delete_started`) and has no request yet (`started_delete_dropped_indices`).
- **L3**: not proved (hypothesis `obligation_live_set_preserved_l3`). Plan, in dependency order:
  1. entries gain indices only through a create (a lemma over the rules of `sip_step`, shard keys of an entry are fixed; `entry_indices sip' <= entry_indices sip + event_indices event`);
  2. a marker names an entry whose shard is `Shard_init` until the report (extend `link_markers`), so a shard record's index is an entry index (records have markers, `shard_record_marker`);
  3. the entries avoid the guard set of the delete in flight: clause `entry_indices sip Int delete_guard_indices .. = {}`, preserved because the guard is non-increasing along the delete's positions (needs: `data_indices` of `remove_snapshots` does not depend on the shard updates; present containers only shrink
     while a delete executes, since no shard snapshot or finalize writes then: `executing_queued` and `link_markers`), so at `Emit_removal_list` the entries avoid `snd removals`, the containers of the new record;
  4. finalize positions: results indices are entry indices (needs a link `system_results S` keys are shard keys of the entry of S), and the indices of the data at the safe generation avoid the containers of every record (a clause
     preserved by the commits: the new data's indices come from the existing data and the entry of the snapshot; needs `existing` = data at expected carried through `Await_publication` .. in `finalize_position_ok`, as D27 did for UUIDs).
- **L2** and the derivation of the six obligations (`obligation_removal_*`, `obligation_marker_published`, the two emission obligations) from the clauses and "a writer's new blobs have indices named by its state": not started.

## Java check (index id resolution)
`RepositoryData.resolveNewIndices` (`RepositoryData.java:584-598`): an index name uses the id in the data of the safe generation, else the id of an in-flight entry (`SnapshotsService.java:2241-2244` passes the running entries' indices),
else a fresh id. So two concurrent creates of a new index name get the **same** id, the second following the first's entry. The model takes the index ids of a create as arbitrary keys, a superset (the same id and a different id are both
possible), and the clauses count entries and shard records (`entry_indices`, `shard_record_indices`) as reaching an index id between the create and the finalize, so a following create is not in conflict with the guard (the guard only removes
ids of dropped containers, which no entry names, L3).

## Build
`cd snapshots/isabelle && python3 -I ../../ZenWithTerms/isabelle-simple/format_isabelle.py *.thy && /Applications/Isabelle2025-2.app/bin/isabelle build -o threads=1 -o timeout=1000 -o quick_and_dirty=false -D .`
final line: `0:01:49 elapsed time, 0:01:46 cpu time, factor 0.98`.
