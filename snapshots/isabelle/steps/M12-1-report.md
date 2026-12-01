# M12.1 report (part 1 done; parts 2 to 4 open)

Plan: four parts, each merged to the main branch when green (WIP branch `m12-1-wip`).

1. OPEN-1 `link_restore_snapshot_in_data`: DONE. `System_Restore_Safety.link_restore_snapshot_in_data` (a running restore's snapshot is finalized, in the data at the safe generation; proof by induction over `system_reachable` from `restore_run_source`, `restore_starts_safe` and `restoring_snapshot_stays`; helpers `sip_step_marker_safe`, `new_run_frame`). Consumer `System_Headline.repository_cleanup_list_keeps_restore_snapshot_blobs`. `repository_cleanup_keeps_restorable_blobs` unchanged. D135.
2. OPEN-4 idempotent finalize (FN-G4, MT-G1): not started.
3. OPEN-5 no partial metadata for a snapshot with an entry: not started.
4. OPEN-6, OPEN-7 clone records, shard snapshots, unissued writes of a dropped operation: not started.

## Notes for parts 2 to 4 (analysis only, nothing built)

Part 2 (OPEN-4). `Await_publication` already computes `new_data` with `finalize_add_snapshot`, so the data-level lemmas (`data_indices_`, `data_wellformed_`, `reachable_blobs_`, `data_generations_used_finalize_add_snapshot`) exist for the idempotent case. What blocks it: `finalize_read_existing_data` requires `snapshot notin snapshots existing`; `finalize_data_from_entry` (System_Shard_Copy) has the conjunct `snapshot_id notin snapshots existing` and `new_data = add_snapshot ...`; `link_finalize_data` has the `Write_snapshot_metadata` clause `snapshot_id notin snapshots existing`. Consumers of that fact: `System_Shard_Generation_Links` (lines about 129-175, 242-285, 336-388), `System_Sound_History_Names` (157), `finalize_read_existing_not_member` and `finalize_data_from_entry_def` users in System_Copy_Links, System_Handed_Copy, System_Generation_Safety, System_Snapshot_Safety, System_Sound_History, System_Unresolved_Steps, System_Unresolved_Shape. Plan: replace by `new_data = finalize_add_snapshot ...` plus, for the branch with the snapshot present, an agreement clause (the entry's successes equal the data's `delete_done_shard_generations` at those keys) carried by `link_finalize_data` for a `Read_existing_data` position at the data of `expected`.
The agreement is the open question, and it may be false. After a takeover with the finalize's root write landed, the adopted data D lists S while the entry S stays (completed, first completed entry). If a delete of another snapshot T that shares a shard with S begins before the re-finalize (`begin_delete_snapshots` needs only an idle or choosing slot, no completed-entry check) and publishes D' from D, D' lists S with a shard generation s' that differs from the entry's success s; the re-finalize then returns D' unchanged (FN-G4) while `finalize_snapshot_state` sets the register to s (stale, unreferenced by D'). Whether the resolution rebases the delete onto D first, and whether the Java orders the finalization of a completed entry before a queued delete after a takeover, was not checked; it needs the answer from `SnapshotsService` (the model's SIP rules do not forbid the order). No Java issue is added; this is for the coordinator to decide.
Part 3 (OPEN-5) and part 4 (OPEN-6, OPEN-7) are not started. For part 4: `System_Zombies` and `cluster_state_frozen` hold the deposed-world facts.

## Build

`isabelle build -b -o threads=8 -o parallel_proofs=1 -o timeout=300 -o quick_and_dirty=false -D .` ends `Finished Snapshots` after part 1 (main branch, no WIP branch used for part 1 because it adds only a theorem and one lemma, no rule).
