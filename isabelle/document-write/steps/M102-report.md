# M102 report — FIDELITY_GAPS A6 part 2 (restart a crashed copy from its store)

## Built

- `Translog`: `translog_op_seq_no`, `translog_op_doc`, and `translog_reopen`
  (same operations and synced frontier, next generation, offset 0) with
  `translog_reopen_fields`.
- `Shard_Failure`: `initialize_existing_primary aid` assigns `aid` again,
  clears its failure, makes it the primary and raises the term, with
  `initialize_existing_primary_fields` and `initialize_existing_primary_ids`.
- `System`:
  - Close at promotion: `closed_primary_stores` and `closed_primary_copies`.
    `system_hand_over_primary` writes the replaced acting primary's store
    (its commit and the synced part of its translog) and adds it to
    `sys_crashed_copies`.
  - Restart: `store_lcp`, `store_replay_locations`, `replay_max_seq_no`,
    `store_engine`, `replay_compare`, `replay_outcome`, `replay_replica_op`,
    `replay_translog_op`, `restart_engine`, `restarted_primary` and
    `system_restart_from_store`.
  - Steps:
    - `sys_master_initialize_existing_primary aid`: no routing primary, no
      started copy, `aid` in the master's in-sync set.
    - `sys_restart_from_store aid locs`: `aid` is the routing's initializing
      primary, the in-sync set is non-empty, no copy acts as primary, `aid`
      has crashed, and `locs` lists the store's replay set once.
    - `sys_master_start_primary` also needs the shard's pending term to be
      the routing term.
  - Every invariant re-proved over the new steps. Statements changed:
    `system_step_new_routing_primary` and `new_primary_after_start` (a new
    routing primary can come from an existing store),
    `system_step_new_acting_primary` (or from a restart),
    `system_step_crashed_inert` (or the copy restarts).
  - New invariant `system_idle_ok` (`system_idle_ok_initial`,
    `system_step_preserves_idle_ok`, `system_reachable_idle_ok`): with no
    acting primary there is no primary mode, promotion, relocation,
    replication operation, accepted or acked write. `takeover_keeps_writes`
    uses it for the restart and keeps its statement.
  - New subsection "The replay of a restart": `replay_fold`,
    `restart_engine_replay_fold`, and the `replay_replica_op_*`,
    `replay_translog_op_*` and `replay_fold_*` lemmas (a replayed seqno is
    processed, a processed seqno stays processed, the replay appends nothing
    to the translog, and it changes only the documents it names).
- `Safety`:
  - `crash_keeps_durable_stores`, `crash_resets_primary_node` and
    `crashed_copy_inert` cover the promotion's close and the restart.
  - New: `existing_store_primary_enabled`, `restart_from_store_enabled`,
    `restart_replays_store`, `a6_synced_ack_state` (the acked, synced
    one-copy state) and `a6_restart_witness`.
  - Witnesses that start a primary show the new pending-term guard
    (`primary_terms_initial_def`).
- Docs:
  - FIDELITY_GAPS A6 "Since M102";
  - D53; O16 resolved; O19 updated; O20 and O21 new;
  - TRACEABILITY: two new rule rows (existing-store allocation, restart), one
    theorem row, and the promotion, start, takeover, crash and crash-theorem
    rows updated;
  - contract status: primary allocation, new primaries, takeover, stores and
    crashes, T3, Auto_Id commit user data, the A5 rely, and Safety /
    crashes;
  - README §4 and assumption A4.

## Against the plan (`M102.md`)

- Built as planned: items 1–7.
- Additions:
  - `restart_from_store_enabled`, for the restart step's own guard. It
    needs the store's replay set to be finite, which no invariant gives yet
    (O21).
  - `sys_master_start_primary`'s pending-term guard. Without it the master
    could start an older, still running shard of an id it allocated again,
    which Java's `ShardStartedTaskExecutor` refuses (D53).
  - `a6_synced_ack_state` is split out of the witness.
- Changed while building:
  - `initialize_existing_primary_ids` claimed
    `routing_ids (initialize_existing_primary aid st) = routing_ids st ∪ {aid}`,
    which is false when the old routing primary is named only as the
    primary. It now states `⊆ routing_ids st`, which is all the
    `system_peer_recovery_ok` case needs.
- The plan's theorem list maps to:
  - the master step enabled whenever its guard holds →
    `existing_store_primary_enabled`;
  - the facts on any step that restarts a crashed copy →
    `restart_replays_store`;
  - a crashed copy takes no step until it restarts → `crashed_copy_inert`;
  - a step that crashes or closes a copy keeps every durable store →
    `crash_keeps_durable_stores`.

## Build

MCP: full session (ROOT, 39 theories) — 0 errors; no `sorry` or `oops`.
