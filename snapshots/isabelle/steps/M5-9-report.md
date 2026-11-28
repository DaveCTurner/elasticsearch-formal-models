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
- **A11 re-encoded on the delete side** (D36 to D40; supersedes D35): the create-side guard is gone. `Delete_published result preserved` carries the index ids of the entries at the commit; `delete_removals .. preserved`
  drops `removed_containers .. - preserved`; `delete_position_ok` says `exists preserved` after the commit. A create resolves index ids as the Java does (`create_indices_ok`: an id of the safe data, an id of an entry, or fresh
  outside the ghost `system_minted_indices`), and does not run between the register commit and the master's safe-generation update (the create reads the data current at its step). `link_entries_minted` (entries' indices are minted) is proved
  (`snapshot_links`). `sip_step_entry_indices`, `sip_step_active_stays`, `system_markers_new`, `shard_result_removes_markers` are proved and available.
- **L3**: not proved (hypothesis `obligation_live_set_preserved_l3`, whose definition `live_containers` is still the one written for the create-side guard, so it must be restated). New basis, in dependency order:
  1. restated clause: for a record and `i` in its containers left: `i` is in no entry (`entry_indices`), no shard record (via marker -> entry with an active shard, `shard_record_marker`, plus `link_markers_init` below), no finalize or delete position that writes
     or protects (before its report), no restore position, and not in the data of the register's generation (`repository_data_at store (generation register)`); also a minted id.
  2. new clauses needed: `link_markers_init` (a marker names an entry whose shard is `Shard_init` until the report: the lemmas `sip_step_active_stays`, `system_markers_new` and `shard_result_removes_markers` are in `System_Snapshot_Links`);
     indices of the data at the register's generation are minted; `existing = data at expected` carried through the finalize positions after the write (as D27 carried the UUIDs) and for the delete, so a commit's new data has indices of the old data and of the snapshot;
     every present container's id is minted.
  3. at `root_publish_delete`: a container left is `removed_containers - preserved`, so it is in no entry (entries are in `preserved`), not in the new data (removed), minted (present); `create_indices_ok` then keeps it out of every later entry
     (not an id of the safe data, not an id of an entry by induction, not fresh because minted) until the record is received, and the finalize commit keeps it out of the data (new data = existing + the snapshot's indices).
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
