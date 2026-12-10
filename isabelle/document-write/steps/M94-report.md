# M94 report — FIDELITY_GAPS A4 part 1 (failover driven by routing)

## Built

- `Replica_Apply`: `ro_content` on replica ops; `res_lucene` on replica
  engines; `apply_replica_op` writes Lucene (index with doc values, or
  delete); skipped and stale ops leave Lucene.
- `Recovery`: replay runs on an engine whose Lucene is `rec_target_lucene`
  and writes the result back.
- `Shard_Failure`: `srv_primary_term` on the routing view;
  `promote_replica_to_primary` (sets the routing primary, increments the
  term), `promote_replica_sets_primary`.
- `Primary_Promotion`: state slimmed to phase, target term and resync stream
  (`pps_cluster`, `pps_lcp` and the CS bump and gap-fill phases removed);
  `fill_seq_no_gaps_lcp` (processed and persisted to max) with
  `fill_seq_no_gaps_lcp_closes` / `_max`; `start_primary_replica_sync start
  max`.
- `Replication_Tracker`: `tracker_as_replica`, `tracker_as_replica_fields`,
  `tracker_as_replica_gcp_ok`.
- System: `sys_primary_aid` (acting primary); `engine_of_replica`;
  `system_hand_over_primary`; steps `sys_master_promote_replica`,
  `sys_start_promotion` (handover), `sys_promotion_activate` (blocked
  section). `sys_tracker_activate_primary` limited to the routing primary
  before any promotion, with the engine's processed checkpoint. Group
  (`system_replication_targets`, `system_unavailable_in_sync`) skips
  `sys_primary_aid`. Removed: CS term-bump / bump-failed promotion steps, gap
  NoOp / finish / composite fill steps, free-start resync step, free
  `sys_bump_terms_under_block`. Every reachable invariant re-proved
  (`system_gcp_ok`, `system_replication_ok`, `system_occ_history_ok`, write
  and search receipts, operation term monotone).
- `Safety`: `a3_replication_witnesses` adjusted (activation sets the acting
  primary); new `a4_failover_witness`.
- Docs: FIDELITY_GAPS A4, A5, A9, A10, B2, B8, B10, B11, B15; decisions
  D22–D25; open decisions O4, O5; TRACEABILITY; contract status.

## Build

MCP: full session (ROOT, 39 theories) — 0 errors; System 3600/3600 and
Safety 1164/1164 commands finished.
