# M9.3 report: the abort of an in-progress snapshot by a delete (SIP-G8); the pause and the resume (JAVA-2) verdict

STATUS: item 1 (the abort) DONE, merged, full build green (134 theories, no sorry). Item 2 (PAUSED, resume) NOT built: verdict from the Java in D121, build plan below. Decisions D119 to D121.

## Java read first
- `SnapshotDeletionStartBatcher.Executor.execute` / `abortRunningSnapshots` and `SnapshotsInProgress.Entry.abort`: the delete request aborts the STARTED target entries and adds the remaining targets to a delete entry in one cluster-state task. Active shards (node set) become ABORTED, queued shards FAILED (null generation); all queued: the entry is removed outright (no finalization, no delete target); no active shard left: the entry is SUCCESS and the write task is triggered.
- `SnapshotShardsService` (case ABORTED) and `applyShardSnapshotUpdate`: the data node stops and reports FAILED (or a SUCCESS that finished first); the master applies a report to an ABORTED shard as to an INIT one.
- `removeFailedSnapshotFromClusterState` removes a failed snapshot from the delete entries (not modelled, D119).

## Built (item 1)
- `Snapshots_In_Progress`: entry flag `aborted`; `abort_status`, `abort_entry`, `abort_removes`, `abort_entries`, `cleanup_targets`; rules `delete_snapshots_add_to_waiting` and `delete_snapshots_new_entry` changed, `delete_snapshots_aborted_only` new; `delete_request_allowed` no longer refuses a target with an entry; `drops_queued`, `abort_entries_chain` (the chains of the abort are the old chains with queued links dropped).
- Proof facts: `queueing_drop_queued` (Queueing), `generations_fresh_abort`, `held_abort`, `write_slot_exclusion_abort`, `follow_after_abort`, `abort_entries_queued`, `abort_entries_init`, `abort_entries_keep_init`, `shard_chain_ok_abort`, `chain_facts_abort`, `abort_entry_grows`, `abort_entry_settled`, `abort_entry_started`. `publish_snapshot_statuses` refuses an aborted entry.
- Repaired: the SIP chain (Exclusion, Write_Slot, Guarantees, Generations, Held, Queueing) and `System_Entry_Links`, `System_Settled_Links`, `System_Delete_Listed`, `System_Snapshot_Status_Records`, `System_Shard_Chain`, `System_Shard_Chain_Master`. Every other theory, `scheduling_exclusion`, `delete_waits_for_snapshots`, `snapshot_during_delete_queued`, `failed_shard_not_claimed` and all headline and use-case statements pass UNCHANGED.

## Modelling decisions
- D119: abort inside the delete-request task (one atomic update, as the Java). D120: no `Shard_aborted` constructor (flag on the entry; an aborted shard is `Shard_init`); a queued shard of an aborted entry is `Shard_missing` (terminal, no generation, no chain place). The aborted entry finalizes as any completed entry (failed and missing shards are not in the data, D112), then the waiting delete runs.
- Differences kept: the Java race of a node that saw INIT before the abort may still start (over-approximation); `removeFailedSnapshotFromClusterState`'s removal from the delete entries is not modelled (the change broke the deletion-shape proofs; a delete with a never-finalized target is simply not startable).

## Item 2 (not done)
D121: by the Java, the first node of a PAUSED shard cannot send a success after it reported PAUSED (local stage machine: `pauseIfNotCompleted` only from INIT or STARTED, success only through FINALIZE); the master resumes with the same generation and compares no node id. So no JAVA-2 trace is expected and none was found. Build plan: an event-none sub-rule `pause_shard_snapshot` (record ends, no blob effect, published status kept) next to `abandon_shard_snapshot`, the resume being the existing start; no node id, no constructor. About ten theories of the shard-snapshotter layer.

## Java issues
None. JAVA_ISSUES.md is unchanged.

## Method
Temporary ROOT split (`Snapshots_Base` = theories before `Snapshots_In_Progress`), `wip/rest.sh` (with `CT=60`: a per-command timeout of 60 s, without it a looping `auto` runs for the full timeout), `wip/errs.py`, new `wip/err1.py FILE LINE N` (prints one error block). Real ROOT restored before the merge. `wip/rest/` is scratch.

## Build
`isabelle build -b -o threads=8 -o parallel_proofs=1 -o timeout=300 -o quick_and_dirty=false -D .`: Finished Snapshots, 134 theories.
