# M9.1 report: failed and missing shard statuses and the data node's failure event

STATUS: IN PROGRESS, NOT GREEN. Branch `m9-1-wip` is checked out; main (`2026/11/27/snapshots-model`) is unchanged and green. A successor with the same step id continues from the failing state listed under "Failing state".

## Java read first (decisions of the model)
- A FAILED status reported by the data node carries `snapshotStatus.generation()`, the generation the shard snapshot STARTED from (`SnapshotShardsService.notifyUnsuccessfulSnapshotShard`), and no result. JAVA-1 answer: nothing reads that generation afterwards. The master hands the shard over at the report with the generation the INIT held (`tryStartNextTaskAfterSnapshotUpdated` uses `updatedState.generation()`), `InFlightShardSnapshotStates` counts only SUCCESS, and `ShardGenerations.Builder.put(.., status)` records `null` for a failed status (the data keeps the old generation). So the model's `Shard_failed` has NO generation; the hand-over uses the INIT's generation `previous`.
- Finalize: `endSnapshot` lists `shardFailures` for every FAILED or MISSING shard and finalizes the snapshot (state PARTIAL); the model does not carry `partial`: an entry whose shards are all terminal is `completed` and finalizes with results for the successful shards only (`entry_shard_results` is `None` for anything but `Shard_success`). `finalize_snapshot_state` leaves the repository's shard generation of a failed shard alone and rewrites nothing for it.
- MISSING comes from `initShardSnapshotStatus` (primary unassigned) or `processExternalChanges` (queued shard of a deleted index).

## Built (committed on the WIP branch)
- `Shard_Snapshot_Status`: `Shard_failed` (no generation), `Shard_missing`.
- `Snapshots_In_Progress`: `terminal_status`, `completed` = every shard terminal, `chain_status` (the chain view: a failed shard stays `Shard_failed`, a missing shard is left out), rule `update_shard_snapshot_failed` (INIT becomes failed, `hand_over_shard` with the INIT's generation), the failure outcome of `sip_rely_input`, lemmas `completed_terminal`, `completed_not_init`, `completed_not_queued`.
- `Shard_Snapshotter_Contract`: `answer_shard_status`, `fail_read_history`, `fail_write_generation`, `fail_upload_data`, `fail_write_shard_level_snapshot_blob`, `fail_shard_snapshot`, and the failure event in `shard_snapshotter_step` (record ends, no generation, blobs left as orphans, a failed write may leave a complete or partial blob, BC-G3/JAVA-4).
- Repaired theories (build green up to here, checked with `process_theories`): `Snapshots_In_Progress_Queueing` (`chain_before` now also requires a valid chain link, `completed_link`, `queueing_update_failed`, `sorted_after_failure`, `init_after_failure`), `_Commit` (`queueing_finalize` for a finished shard that is none, missing, failed or success; `rewrite_link`, `latest_generation_skip_failed`), `_Exclusion`, `_Write_Slot`, `_Guarantees`.

## Not built (decisions to review)
- `mark_shard_missing` (queued shard of a deleted index becomes `Shard_missing`) and a missing status at creation: the constructor exists and every repaired clause handles it, but no rule produces it yet. Adding the rule needs one more case in each `sip_step` case analysis.
- The unification of the data node's INIT status type (`data_node_status`) with `Shard_Snapshot_Status` (M5-R): not done, no abort constructor is needed before M9.3.

## Failing state (what the next run starts from)
`process_theories -d . -l HOL-Library -o threads=4 -o timeout=3000 -o parallel_proofs=0 -o quick_and_dirty=false Snapshots.<Theory>` (it reports every failing command, one theory at a time; `*** exception THM` lines are errors too). Last theory checked: `Snapshots_In_Progress_Generations` (in progress: `generations_fresh` finalize step and later lemmas treat the finished entry as all successes; the `update_shard_snapshot_failed` copies were generated from the success cases by script and need the same repair). Not yet looked at: `Snapshots_In_Progress_Held`, `Shard_Snapshotter_*` (Rely, Steps, Writes, Guarantees, Footprint: new failure rules need guarantee cases), and every System_* theory (about 90 `shard_result` and `update_shard_snapshot_status` case analyses; the failure event needs `link_*` clauses for orphans, `completed` with failed shards in finalize guards, `finalize_start_guards_implied`, `delete_start_guards_implied`, `link_history_sound`, `link_shard_chain`).

## Predicted breakage (confirmed so far)
`completed`-based lemmas assumed all-success (Commit, Exclusion, Write_Slot, Guarantees, Generations); chain shape lemmas assumed `Shard_success*` before a started shard (now `completed_link`). Everything else in the prediction list of the plan is still open.

## Not done: the fault pass, `failed_shard_not_claimed`, docs, decisions, README rows, theory index.

Build: no full build is green on this branch yet.
