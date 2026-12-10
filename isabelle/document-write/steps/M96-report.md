# M96 report — FIDELITY_GAPS A4 part 3 (peer recovery driven by routing)

## Built

- `Operation_Permits`: `permit_available` and `permit_available_iff_acquire`.
- `Replication_Tracker`: `rt_tracked`; `initiate_tracking`;
  `begin_mark_allocation_in_sync` refuses unknown, untracked and pending
  ids; `update_local_checkpoint_may_notify` refuses unknown ids;
  `activate_primary_mode` tracks the primary; `remove_in_sync` untracks and
  clears pending; `remove_unknown_allocations` untracks; replica-mode
  `update_from_master` and `tracker_as_replica` track exactly the in-sync
  ids. Invariant `tracker_tracking_ok` with a preservation lemma for every
  operation the System uses; `*_sets` lemmas bounding how each operation
  grows the in-sync, pending and known id sets.
- `Recovery`: the private file/translog component (`recovery_state`, its
  phases, `recovery_fail`, the `Safe_Commit` import) is replaced by the
  per-target `peer_recovery` (phase, failed flag, source, primary
  relocation) with `recovery_running` and `recovery_marked`.
- `Shard_Failure`: `initialize_replica`, `start_replica` and their field
  and id lemmas; `copies_failed_with` makes failing or unassigning the
  routing primary take its initializing replicas; `reassign_shard_copy`
  removed.
- System: state `sys_recoveries` (per target) replaces `sys_recovery`;
  ghosts `sys_used_allocations` and `sys_peer_allocations`.
  `system_replication_targets` is tracked ∩ assigned − acting primary;
  `system_initializing_copies`. Steps `sys_master_initialize_replica`,
  `sys_recovery_start`, `sys_recovery_initiate_tracking` (seeds the
  target's engine), `sys_recovery_mark_in_sync`, `sys_recovery_finalize`,
  `sys_recovery_done`, `sys_recovery_fail`, `sys_master_start_replica`.
  `sys_tracker_update_from_master` applies the
  master's in-sync set and initializing copies; `sys_master_start_relocation`
  and `sys_assign_shard_copy` need fresh ids, and the latter fires only when
  the routing has no primary; the relocation block needs the target's
  recovery finalized and the master's completion needs it done. Removed:
  the private recovery steps, `sys_reassign_shard_start_recovery`, the
  free `sys_tracker_begin_mark_in_sync` and `sys_tracker_interrupt_pending`,
  `sys_recovery_post_recovery` and the `system_guarantee_holds` conjunct
  `system_listeners_allowed_after_recovery`; the primary's own
  `sys_primary_post_recovery` stays. New reachable invariants
  `system_tracking_ok`, `system_used_ok` and `system_peer_recovery_ok`;
  theorem `peer_copy_in_sync_only_after_recovery`;
  `system_step_new_replication_group` restated for tracked targets, and its
  coverage of the in-sync copies now needs reachability
  (`system_tracking_ok`). Every reachable invariant re-proved over the new
  steps.
- `Safety`: `two_copy_state`, `advance_gcp_stays`, `a4_recovery_witness`.
  `a3_replication_witnesses` and `a4_failover_witness` start from its
  two-copy state; `a4_relocation_witness` runs q through its recovery and
  gains part (5).
- Docs: FIDELITY_GAPS A4, A9, A12, B11, B12, B14, B16, B17; decisions
  D31–D37; open decisions O9–O13 (O2, O5 and O6 updated); TRACEABILITY;
  contract status.

## Against the plan (`M96.md`)

- Built as planned: items 1–5, the per-target recovery, the seeded target
  engine, in-sync entry only through the mark, the relocation guards, the
  removed listener step.
- "A recovery whose target the routing no longer lists as initializing can
  only fail": not built. Java's source keeps going until it applies the
  routing, and the model does the same; only the master's start refuses
  such a copy (D32, O13).
- `system_tracking_ok` is the tracker invariant only. Every pending id has
  a marked recovery by `system_peer_recovery_ok`, not one "from the acting
  primary". The separate in-sync growth step lemmas are covered by
  `peer_copy_in_sync_only_after_recovery`.
- Non-vacuity: the recovery witness has no write before the recovery; the
  relocation witness (5) shows a tracked target whose engine has processed
  an acked write. No run has two recoveries at once or a mark that waits.
  A write sampled while r is tracked follows from witness (1) and
  `system_step_new_replication_group`, not from a run.

## Build

MCP: full session (ROOT, 39 theories) — 0 errors; no `sorry` or `oops`.
