# M99 report — FIDELITY_GAPS A4 part 6 (failure and promotion in one routing change)

## Built

- `Shard_Failure`:
  - Subsection "Failure with promotion (M99)": `copy_failure_applies`,
    `active_primary_fails`, `promotion_candidates`, `promoted_copy`,
    `fail_and_promote`; lemmas `promoted_copy_candidate`,
    `promoted_copy_None`, `promoted_copy_named`, `fail_and_promote_fields`,
    `fail_and_promote_primary`, `fail_and_promote_term`,
    `fail_and_promote_in_sync`, `fail_and_promote_new_primary`.
  - Subsection "Node failure (M34, M99)": `fail_copies_in_turn`
    (abbreviation), `fail_node_copies` with a choice per copy and the term
    capped at one above; `fail_copies_in_turn_props`,
    `fail_node_copies_in_sync`, `fail_node_copies_term`,
    `fail_node_copies_new_primary`; `fail_node_empty`,
    `fail_node_singleton_success` and `fail_node_failed_outcome_noop`
    restated.
  - Subsection "A promoted copy stays started (M99)": `relocation_target_ok`
    and `started_primary_ok`, and the lemmas
    `fail_and_promote_relocation_target_ok`,
    `fail_and_promote_promoted_started`,
    `fail_and_promote_keeps_started_primary`,
    `fail_and_promote_started_primary_ok`, the fold versions, and
    `fail_node_copies_relocation_target_ok`,
    `fail_node_copies_promoted_started`,
    `fail_node_copies_started_primary_ok`, `unassign_started_primary_ok`.
  - `fail_shard_copy_shrinks`, `fail_and_promote_ids`; `fail_node_copies_ids`
    restated. Removed: `promote_replica_to_primary`,
    `promote_replica_sets_primary`, `promote_replica_ids`,
    `fail_node_copies_primary` and the old `fail_node_copies_term`.
  - The unassign subsection cites `IndexRoutingTable.removeReplica`.
- `System`:
  - `sys_fail_shard_copy` applies `fail_and_promote aid choice`;
    `sys_fail_node_copies` applies `fail_node_copies aids choice`;
    `sys_unassign_shard_copy` needs `srv_primary (sys_routing st) ≠ Some
    aid`; `sys_master_promote_replica` is gone.
  - `system_step_routing_cases`: no promote case; the fail cases carry the
    choice; the unassign case carries its guard; the initialize-replica,
    start and start-relocation cases carry the guard facts the new
    invariants need.
  - `fail_shard_copy_not_serving`, `system_step_routing_term_mono`, the
    peer-recovery invariant, the in-sync lemmas and
    `system_step_new_routing_primary` follow the new steps.
  - New: `system_step_preserves_relocation_target_ok`,
    `system_reachable_relocation_target_ok`, theorem
    `failure_promotes_started_copy`,
    `system_step_preserves_started_primary_ok`,
    `system_reachable_started_primary_ok`, theorem
    `started_copy_has_started_primary`.
- `Safety`: `a4_reallocation_witness` (s3) and `a4_last_copy_failure_witness`
  take `fail_and_promote`; the latter's statement gains
  `srv_primary_term (sys_routing st) = Suc (Suc t)`. `a4_failover_witness`
  replaces its fail step and promote step (old s11, s12) with one
  `fail_and_promote p (Some r)` step from s10 to s12, using
  `promoted_copy_named`; s13 onward is unchanged.
- Docs: D48 (replaces D25 and D38; D27 note); O5 resolved, O15 note;
  FIDELITY_GAPS A4 (M94 note, before M99, attempted M99, not met after
  M99) and B13; TRACEABILITY; contract status (Shard_Failure, System);
  README §4.

## Against the plan (`M99.md`)

- Built as planned: items 1–4.
- Added the invariants `relocation_target_ok` and `started_primary_ok` and
  the theorems `failure_promotes_started_copy` and
  `started_copy_has_started_primary`. The plan asked that no state have a
  started replica and no primary; removing the separate step does not show
  that, so it is proved. Promoting a copy that fails in the same change
  would have been a divergence. Of the copies that fail with the primary,
  only the relocation target could have been a candidate, and the first
  invariant says it is not started.
- `system_step_routing_cases` carries more guard facts, so the new
  invariants can be proved by routing case.

## Build

MCP: full session (ROOT, 39 theories) — 0 errors; no `sorry` or `oops`.
