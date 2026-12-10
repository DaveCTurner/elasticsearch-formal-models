# M97 report — FIDELITY_GAPS A4 part 4 (primary allocation, store recovery, start)

## Built

- `Shard_Failure`: `initialize_primary` (assign the id, make it the routing
  primary, term + 1) with `initialize_primary_fields` and
  `initialize_primary_ids`. `in_sync_after_removal` replaces the plain
  removal in `fail_shard_copy` and `unassign_shard_copy`: the master's
  in-sync set is kept when removing the copy would empty it, or when the
  copy is the active primary and no other copy is active. New lemmas
  `in_sync_after_removal_subset`, `_keeps` and `_nonempty`, the fail, unassign
  and node-departure versions (`fail_shard_copy_in_sync_nonempty`,
  `fail_shard_copy_serving_in_sync`, `fail_node_copies_in_sync`,
  `unassign_shard_copy_in_sync`, `complete_primary_relocation_in_sync`),
  and term and primary lemmas (`routing_term_unchanged`,
  `fail_node_copies_term`, `complete_primary_relocation_term`,
  `removal_keeps_primary`, `fail_node_copies_primary`).
- System:
  - Steps: `sys_master_initialize_primary` (no routing primary, no active
    copy, empty in-sync set, fresh unretired id), `sys_recover_from_store`
    (initializing routing primary, empty in-sync set, not yet the acting
    primary; installs `system_recover_from_store`, with
    `empty_store_baseline` as the durable state), `sys_master_start_primary`
    (initializing routing primary that is the acting primary with listeners
    enabled). `sys_assign_shard_copy` is removed.
  - Guards: `sys_tracker_activate_primary` needs the acting primary to be
    the serving routing primary with its pending term equal to the routing
    term and no promotion, and no longer sets `sys_primary_aid`.
    `sys_start_promotion` needs the copy to be serving.
  - Invariants: `system_terms_ok` (pending and promotion terms at most the
    routing term; `system_reachable_terms_ok`), `system_serving_in_sync_ok`
    (active copies in-sync in the routing;
    `system_reachable_serving_in_sync`). The operation term never decreases
    on reachable states (`system_reachable_operation_term_monotone`); the
    M92 step lemma takes `system_terms_ok` as a premise. Every reachable
    invariant is re-proved over the new steps.
  - Step lemmas and theorems: `system_step_routing_cases`,
    `system_step_routing_term_mono`, `system_step_master_in_sync_nonempty`
    and `system_steps_master_in_sync_nonempty`,
    `system_step_new_routing_primary`, theorem
    `in_sync_never_empty_after_start`, corollary `new_primary_after_start`,
    `system_step_new_acting_primary`.
- `Safety`: `one_copy_state`, `index_created_witness`,
  `a4_reallocation_witness`, `a4_last_copy_failure_witness`;
  `advance_gcp_stays` moves before them. `a4_recovery_witness`,
  `a3_replication_witnesses`, `a4_failover_witness` and
  `a4_relocation_witness` start from `index_created_witness`, so the recovery,
  failover and relocation witnesses need `0 < t`.
- Docs: FIDELITY_GAPS status paragraph, A2, A4, A10, B12, B13; decisions
  D38–D45, and D46 (David: prefer Java where the model diverges), with D25
  and D34 updated and the index completed from D22; open decisions gain a
  "Resolve in" column naming each entry's gap, O14–O16 are added, O5 is
  updated, and O13 is resolved; TRACEABILITY; contract status
  (Shard_Failure, System, new Safety section for the index creation
  witnesses).

## Against the plan (`M97.md`)

- Built as planned: items 1–4 and the docs.
- "A new routing primary always has a higher term than the one before,
  except when a relocation completes" holds per step
  (`system_step_new_routing_primary`). After a start it also says the new
  primary was an active in-sync copy (`new_primary_after_start`).
- "A4 (close only if the bar holds)": not closed. The review found that a
  store-recovered copy can ack before it is started and a later empty-store
  allocation clears the acks (A4 "Not met (a)", D40, O14); M98 fixes it.
  Under D46, D38's term timing and D25's two-step failover are divergences
  too (A4 "Not met (d)", O5); M99 resolves them.

## Build

MCP: full session (ROOT, 39 theories) — 0 errors; no `sorry` or `oops`.
