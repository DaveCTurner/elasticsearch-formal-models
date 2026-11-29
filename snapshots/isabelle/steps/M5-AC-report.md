# M5-AC report: the SIP commit is atomic with the register's safe-generation update (done)

## What changed in the step relation

- `root_publish_finalize`: participants Root, Finalize, SIP. SIP takes `Receive_finalize_response (Finalize_done snapshot g)` (`finalize_snapshot_done`: remove the entry, `rebase_entries`, `rewrite_generations`, safe generation, start ready deletes).
  `finalize_report`, the position `Report_finalized`, the event `Finalize_reported` and `finalize_report_done` are removed. Matches `BlobStoreRepository.java:3221-3262`.
- `root_publish_delete`: participants Root, Delete, SIP. New SIP event `Receive_delete_published generation shard_generations` (rule `publish_delete_snapshots`, `publish_delete_state`): re-base the entries and the deletes from the old to the new safe generation,
  set `repository_shard_generations` to the new data's, the safe generation, and `write_task := Write_deleting generation`. The delete entry stays, as in the Java (the commit task only re-bases; the filter of a delete is the identity).
- `delete_report`: `Receive_delete_done generation` (rely `write_task = Write_deleting generation`, no shard generations) runs `finish_delete_state`: remove the entry, its ids from the other deletes, start the first queued entry of each shard from the repository's
  shard generations, start a ready delete (`RemoveSnapshotDeletionAndContinueTask`, `SnapshotsService.java:1115-1160`). Re-basing is no longer in this step.
- `delete_position_old (Report_deleted ..) = None` (the master's copy moves at the commit).

## Links and guards

- `link_register_safe` is now `generation (system_metadata ..) = safe_generation (system_sip ..)` in every state (initial, one `_step`, the step lemma lost the two slot hypotheses: `System_Generation_Links` 335 to 299 lines,
  `System_Generation_Step` 453 to 388). `expected_is_register_generation` is a one-liner. `link_expected_safe` stays (a delete or finalize that has not sent its write expects the safe generation); its step has joint cases.
- D40 (`create_indices_ok`) and D42 (`restore_starts_safe`): the equality conjuncts are dropped (the guards read the safe data only). The lemmas that used them (`live_indices_entries`, `live_indices_restores`, `restore_row_source`,
  `link_restore_rows_step`, `restore_part`) take the equality as a hypothesis, supplied by `link_register_safe`.
- New link `link_report_copy` (appended to `live_set`, `System_Held_Containers`): a delete at `Report_deleted` has the master's copy equal to `delete_done_shard_generations new_data`. It replaces the window argument of the held generations at the report
  (`sip_delete_done_held`, `link_held_pending_delete_report`, `link_held_pending_containers_step`, `link_held_pending_blobs_step`); `held_step` now names the delete at `Await_publication` (the commit step introduces the new held generations).
- The delete's `preserved = entry_indices (system_sip sys)` is the state before the commit step; the commit re-bases without changing any entry's shards (`sip_step_publish_entry_indices`), so `dropping_commit` is unchanged in substance.
  The finalizer's `finalize_results_covered` (D65) is untouched.

## Statement comparison (`scripts/compare_statements.py f554c66`)

2231 declarations before, 2246 after; 128 added, 113 removed. Every difference is one of: the SIP datatype, `sip_step`, `sip_rely_input` and `finish_delete_state` (the new event and rule, the split of the delete's end); the SIP invariant lemmas
(`queueing_preserved`, `shape_preserved`, ... each with a second case for `publish_delete_snapshots`); step lemmas of the links restated for the joint rules (`system_step_sip_generations`, `system_step_copy_cases`, `system_step_register_cases`, `link_*_step`,
`live_set_step`, `dropping_commit`); `delete_position_old`; `live_set` (one clause appended). No clause of `live_set` changed meaning; `system_guarantee_holds_unconditional` is not in the difference list; no sorry, no locale hypothesis.

## Lines

Net: the delete side added about 340 lines (1190 insertions, 850 deletions since the finalize commit): the second case of every `Snapshots_In_Progress_*` invariant, `link_report_copy` and the restated step lemmas, against 101 lines saved in the two generation theories.
The finalize side (previous run) removed `finalize_report` and its lemmas. The gain is fidelity and the removal of a window, not size.

## Unexpected

- A looping proof (the first version of the helper for `sip_step_started_kept`, with `metis` over `image`) made the 300-second session timeout fail with no location. A throwaway session in `wip/ROOT` (parents by `directories`) located it in seconds;
  `timeout` in `build` and `process_theories` is per session, not per command. `wip/` is not committed.
- Two builds started at once corrupt the heap database (`SQLITE_READONLY_DBMOVED`); two stale `poly` processes of an earlier run (4.8 hours old, not mine) were left alone.
- `case (rule ..)` of `sip_step.cases` has no parameters when the event is concrete (`case publish_delete_snapshots`).
- Not done (as instructed): the marker rename (D64) and the M5-R reorganisation.

## Build
`isabelle build -b -o threads=8 -o parallel_proofs=1 -o timeout=300 -o quick_and_dirty=false -D .` finished clean (`Finished Snapshots`, 44 seconds).
