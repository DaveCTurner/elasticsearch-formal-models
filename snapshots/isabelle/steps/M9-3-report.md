# M9.3 report: the abort of an in-progress snapshot by a delete, ABORTED and PAUSED statuses, the resume (JAVA-2)

STATUS: IN PROGRESS (plan). Item 1 (abort) first, completely; item 2 after.

## Java read first
- `SnapshotDeletionStartBatcher.Executor.execute` and `abortRunningSnapshots`: a delete request resolves its targets, then, in the same cluster-state task, aborts every target entry whose state is STARTED (`Entry.abort`), then adds the targets that still need cleanup to a WAITING or STARTED deletion entry.
- `Entry.abort`: every non-completed shard becomes ABORTED if it has a node (INIT, WAITING, PAUSED) or FAILED if not (QUEUED); an entry whose shards were all QUEUED is removed outright (no deletion target, never finalized); an entry with no active shard left becomes SUCCESS and finalizes (the write task is triggered); otherwise it is ABORTED.
- The data node (`SnapshotShardsService`, case ABORTED) stops the running shard snapshot and reports FAILED (or has already finished and reports SUCCESS); `applyShardSnapshotUpdate` applies a report to an ABORTED shard exactly as to INIT. An update for an ABORTED shard that pauses for node removal becomes FAILED.
- `removeFailedSnapshotFromClusterState`: a failed finalization removes the snapshot from the delete entries.

## Plan (item 1)
1. Model: a flag `aborted` on `snapshot_entry` (Java state ABORTED); the aborted statuses of active shards are `Shard_init` (the data node's stop is among the record's outcomes; the master accepts success or failure exactly as the Java). Queued shards of an aborted entry become `Shard_missing` (terminal, no generation, no chain position: same effect as the Java's FAILED with a null generation). Entry all queued: removed.
2. Rules: the three delete-request rules apply `abort_entries` and use `cleanup_targets`; a new rule when no target remains; `delete_request_allowed` drops the entry clause; `publish_snapshot_statuses` refuses an aborted entry; `finalize_snapshot_failed` removes the snapshot from the delete entries.
3. Repair on branch `m9-3-wip` with the temporary `Snapshots_Base` split; re-prove scheduling_exclusion, delete_waits_for_snapshots, snapshot_during_delete_queued, failed_shard_not_claimed and the headline statements.
4. Item 2 (PAUSED, resume) after item 1 is merged.
