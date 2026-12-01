# M12.1 report (in progress)

Plan: four parts, each merged to the main branch when green (WIP branch `m12-1-wip`).

1. OPEN-1 `link_restore_snapshot_in_data`: DONE. `System_Restore_Safety.link_restore_snapshot_in_data` (a running restore's snapshot is finalized, in the data at the safe generation; proof by induction over `system_reachable` from `restore_run_source`, `restore_starts_safe` and `restoring_snapshot_stays`; helpers `sip_step_marker_safe`, `new_run_frame`). Consumer `System_Headline.repository_cleanup_list_keeps_restore_snapshot_blobs`. `repository_cleanup_keeps_restorable_blobs` unchanged. D135.
2. OPEN-4 idempotent finalize (FN-G4, MT-G1): not started.
3. OPEN-5 no partial metadata for a snapshot with an entry: not started.
4. OPEN-6, OPEN-7 clone records, shard snapshots, unissued writes of a dropped operation: not started.
