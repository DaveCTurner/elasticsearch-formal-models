# M95 report — FIDELITY_GAPS A4 part 2 (relocation driven by routing)

## Built

- `Relocation`: state slimmed to the phase (blocked, drained, handoff
  started) and the target id; the private in-flight count, searcher,
  listeners, tracker, the fail phase and their lemmas removed.
- `Shard_Failure`: `srv_relocation_target` on the routing view;
  `start_primary_relocation`, `complete_primary_relocation` and
  `complete_primary_relocation_fields`; `fail_shard_copy` and
  `unassign_shard_copy` clear the relocation and take the target with a
  failed or unassigned source (`relocation_peers`,
  `relocation_after_removal`).
- `Operation_Permits`: `abandon_block_operations`.
- `Replication_Tracker`: `activate_with_primary_context` with its field
  lemmas and `activate_with_primary_context_preserves_tracker_gcp_ok`; flag
  lemmas `begin_mark_keeps_flags`, `notify_keeps_flags`,
  `interrupt_keeps_flags`, `update_from_master_keeps_flags`,
  `activate_primary_flags`.
- System: `system_writes_finished`, `system_resync_in_progress`,
  `replica_engine_of_primary`, `system_complete_relocation_handoff`; steps
  `sys_master_start_relocation`, `sys_relocation_block_operations`,
  `sys_relocation_drain`, `sys_relocation_start_handoff`,
  `sys_relocation_complete_handoff`, `sys_relocation_abort_handoff`,
  `sys_relocation_fail_blocked`, `sys_relocation_fail_drained`,
  `sys_master_complete_relocation`. Removed: `sys_start_relocation`, the
  private relocation steps (begin/end write, force refreshes, fail, old
  block/drain/handoff), and the free `sys_permits_begin_block` /
  `_acquire_block` / `_release_block` and `sys_tracker_start_handoff` /
  `_abort_handoff` / `_complete_handoff` (D30); lemma
  `system_relocation_fail_keeps_primary` removed with them. New reachable
  invariants `system_primary_processed_ok` and `system_relocation_ok`;
  `system_step_new_accepted_needs_permit`; theorem
  `relocation_blocks_writes`. `system_step_preserves_replication_ok` now
  also uses the write-receipt and primary-processed invariants. Every
  reachable invariant re-proved over the new steps.
- `Safety`: `a4_failover_witness` adjusted (routing without a relocation
  target); new `a4_relocation_witness`.
- Docs: FIDELITY_GAPS A4, A9, A10, B10, B11, B12, B14, B16; decisions
  D26–D30; open decisions O6–O8; TRACEABILITY; contract status.

## Build

MCP: full session (ROOT, 39 theories) — 0 errors; System 3756/3756 and
Safety 1584/1584 commands finished.
