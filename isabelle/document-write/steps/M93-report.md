# M93 report — FIDELITY_GAPS A3 (ack per write, per-copy replication)

## Built

- `Replication_Operation`: per-copy state `rop_copies : allocation_id ⇀
  copy_action` (replica-pending, fail-shard-pending, mark-stale-pending,
  replicated, removed, no-longer-primary) replaces the pending counter and the
  optional `start_*` acquisitions. `mark_primary_applied targets unavailable`
  records the group and takes every copy's ref; `record_replica_response`,
  `complete_fail_shard`, `complete_mark_stale` and `fail_no_longer_primary`
  each need that copy pending. `replication_may_ack_iff`,
  `replication_may_ack_resolved`, `may_ack_blocks_copy_steps`,
  `copy_steps_keep_group`, `copy_steps_preserve_well_formed`,
  `replica_failure_keeps_operation_alive`, `removal_keeps_operation_alive`.
- `Local_Checkpoint_Tracker` / `Replica_Apply`: marking and applying keep
  processed seqnos; `replica_apply_step_processes_op`.
- `Replication_Tracker`: in-sync growth lemmas for every tracker step.
- System: `sys_replications` (one operation per write) replaces
  `sys_replication` / `sys_op_write` / `sys_replication_reset`;
  `sys_replicas` (one engine per allocation id) replaces `sys_replica`;
  ghost `sys_retired_allocations`. `sys_mark_primary_applied` samples
  `system_replication_targets` / `system_unavailable_in_sync`;
  `sys_replica_apply_success` applies `replica_op_of_receipt w` on the copy's
  engine; `sys_replication_record_failure`, `sys_replication_no_longer_primary`,
  `sys_replication_complete_fail_shard` / `_mark_stale` (remove from in-sync,
  retire). Tracker steps that add in-sync ids refuse retired ids. Replica
  permit steps take the allocation id. `system_ack_ok st w` and
  `sys_ack_write` are per write; `system_guarantee_holds` no longer mentions
  the ack. Crash clears `sys_replications`.
- Reachable invariant `system_replication_ok` (induction over every step);
  `acked_write_replicated_or_removed`, `system_step_creates_replication`,
  `system_step_new_replication_group`, `no_ack_right_after_mark_primary`,
  `system_step_keeps_replication_group`, `system_step_ack_event`.
- `Predicates_System`: `system_acked st w`, `reachable_acked st w`.
- `Safety`: per-write forms of the ack lemmas;
  `acked_write_on_in_sync_copies`; witnesses `a3_replication_witnesses`.
  Removed: `system_guarantee_no_silent_ack`, `system_acked_implies_ack_ok`.

## Build

MCP: full session (ROOT, 39 theories) — 0 errors.
