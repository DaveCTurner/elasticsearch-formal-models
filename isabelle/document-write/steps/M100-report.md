# M100 report — FIDELITY_GAPS A5 (replica translog and replica after-write)

## Built

- `Translog`: `translog_operation` is a datatype (`Translog_index` id seqno
  term version source, `Translog_delete` id seqno term version,
  `Translog_no_op` seqno term); the theory imports `Predicates` and
  `Version_Type`. New lemmas `translog_append_fields`,
  `translog_sync_up_to_fields`, `translog_sync_keeps_covers`,
  `translog_sync_up_to_covers`.
- `Primary_Write`, `Engine_NoOp`: the primary and no-op appends write the
  concrete operation instead of `undefined`.
- `Replica_Apply`:
  - `res_translog` in `replica_engine_state`; `translog_op_of_replica_op`,
    `replica_translog_location`, `replica_add_to_translog`,
    `replica_mark_persisted_from_translog`, `replica_sync_translog`.
  - `apply_replica_op` goes Lucene → translog → version map → processed →
    persisted for an op from the translog; the skip and stale paths append
    too (`InternalEngine.java:1398-1452`, `:2489-2522`).
  - Lemmas: field lemmas for each new function, `replica_apply_step_translog`,
    `replica_translog_location_Some`, `replica_apply_step_translog_fields`,
    `lcp_mark_persisted_processed_fields`, `lcp_mark_persisted_has_processed`.
- `System`:
  - State: `sys_replica_after_writes :: allocation_id ⇒ write_receipt ⇀
    after_write_action`, empty initially and cleared at hand-over, store
    recovery and crash, as `sys_replications` is.
  - `replica_engine_of_primary` takes the copy's translog; recovery's
    tracking start and the relocation handoff pass the copy's own entry's
    translog. `engine_of_replica` carries the copy's translog into the
    primary engine.
  - Steps: `sys_replica_write` (replaces `sys_replica_apply` and
    `sys_replica_apply_success`), `sys_replica_after_write_sync`,
    `_sync_fail`, `_refresh`, `_refresh_fail`, `sys_replica_respond_success`;
    `replica_write_after_write` builds the copy's action.
  - Invariant `system_replica_after_writes_ok` with `replica_write_logged`,
    `_okD`, `_okI`, `_initial`, helper lemmas (`replica_write_after_write_logged`,
    `replica_write_keeps_logged`, `replica_sync_keeps_logged`,
    `replica_sync_logs_synced`, `replica_write_logged_flags`,
    `system_replica_after_writes_update_record`, `_engine_reset`, `_cong`,
    `_update_op`), `system_step_preserves_replica_after_writes`,
    `system_reachable_replica_after_writes_ok`,
    `system_reachable_replica_after_write_live`.
  - `system_replication_ok`'s step lemma takes the new invariant (a copy
    is replicated only after processing, via its finished action) and
    `system_replication_ok_processed_mono`; the permit and primary-write
    helpers keep the new state.
  - `replica_holds_durably` and theorem `acked_write_durable_on_replicas`.
- `Safety`: the A3 and failover witnesses take the replica write and
  response steps (durability is the initial ASYNC there, so the copy's
  action is finished at once); the recovery and relocation witnesses pass
  the copy's translog to `replica_engine_of_primary`. New
  `a5_replica_durability_witness`.
- Docs: D50, D51; O6 note, O18; FIDELITY_GAPS A5 (attempted, theorems, bar
  check, limits, closed), A3 limit (b), A7, A9 (c), B11, B14, B19;
  TRACEABILITY; contract status (Translog, Replica_Apply, System, new
  Safety / replica durability); README §4.

## Against the plan (`M100.md`)

- Built as planned: items 1–3 and 5–6, and item 4 apart from the theorem
  below.
- `system_step_replica_success_event` was not stated as a step lemma. Its
  content is the second half of `system_replica_after_writes_ok` (a copy is
  replicated for a live write only with a finished action), proved over
  every step; with the first half it gives the event form on reachable
  states, and the ack theorem needs the state form (D50).
- The relocation handoff keeps the source's replica-entry translog, which is
  not the translog Java's source keeps; it follows the D26 shortcut and is
  recorded under O6, D50 and A5 limit (f).

## Build

MCP: full session (ROOT, 39 theories) — 0 errors; no `sorry` or `oops`.
