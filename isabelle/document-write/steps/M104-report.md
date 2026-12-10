# M104 report — FIDELITY_GAPS A6 part 4 (T1 and T2 across restarts for the writes a store keeps)

## Built

- `System`:
  - Ghost fields `sys_own_stores` (the copies whose store is of their own
    line) and `sys_kept_writes` (the history writes the acting engine took
    over at its restart), both empty at first.
    - The empty-store recovery adds the copy to `sys_own_stores` and drops
      the copy that acted before. A promotion's hand-over drops the promoted
      copy, a relocation handoff drops source and target, and the start of
      recovery tracking drops the target.
    - The restart sets `sys_kept_writes` to `restart_kept_writes`: the
      history writes whose operation is in the store's translog
      (`store_has_op`, `receipt_translog_op`) when the copy is of its own
      line, else none. The primary's crash, the hand-over and the store
      recovery empty it; the relocation handoff, whose target takes the
      source's engine (D26), keeps it.
  - The restart opens the listeners' searcher on the restarted engine's
    Lucene (`restart_searcher`); reads stay off until the post-recovery
    refresh.
  - The frame lemmas for the primary write and the replica permit carry the
    two fields.
- New theory `Restart_Durability` (between `System` and
  `Predicates_System`):
  - Bounds and shapes: `lcp_bounded`; `translog_bounded`,
    `translog_closed`, `translog_seqnos_unique`, `translog_seqs_at_most`;
    the latest operation of a document (`latest_upto`, `latest_op`); what
    Lucene shows (`lucene_shows`, `lucene_reflects`, `lucene_logged`,
    `lucene_settled`).
  - `store_consistent` (a store) and `engine_store_ok` (a live engine and
    its store), kept by the primary write, syncs, the flush, the gap fill
    and the crash (`engine_store_ok_write`, `_sync`, `_flush`,
    `_fill_gaps`, `_crash`).
  - The replay of a consistent store: the invariant `replay_inv` and its
    fold (`replay_inv_step`, `replay_inv_fold`, `restart_engine_inv`); what
    the restarted engine shows (`replay_final_shows`, `replay_final_no_doc`,
    `restart_engine_reflects`, `restart_engine_seqs`); the restarted engine
    is consistent with its new commit (`restart_engine_store_ok`); and
    `restart_kept_shown`.
  - Reachable invariants `system_own_stores_ok`, `system_kept_writes_ok`
    and `system_kept_search_ok`, each with its step lemma over every step
    case.
- `Safety`:
  - `one_copy_state`, `a6_ack_state` and `a6_synced_ack_state` say the copy
    is the only own-line copy; the crash and recovery-tracking literals set
    the new fields.
  - New subsection "Acks across a restart": `restart_keeps_durable_acks`,
    `store_commit_has_op`, `restart_keeps_committed_acks`,
    `kept_write_realtime_visible`, `kept_write_search_visible`,
    `acked_request_write_durable_in_replica_stores`,
    `acked_request_write_survives_replica_crash` and the witness
    `a6_async_replica_loss_witness`.
  - `a6_restart_witness` has a second part: the restart step itself, from a
    crashed own-line store holding a synced ack, keeps the write, and after
    the post-recovery refresh a search returns it.
    `a5_replica_durability_witness` part 2 also shows the REQUEST theorem's
    premises (in-sync, live, not acting, REQUEST after-write action).
- Docs:
  - FIDELITY_GAPS A6 "Since M104"; B9, B10 and B11 notes on the stores
    outside the own line;
  - D55 (David's checkpoint directive) and D56;
  - O19 retargeted to B9, B10 and B11; O20 to B19; O21 to the A6 closure;
  - TRACEABILITY: three new rows, two updated;
  - contract status: Safety / crashes (four rows and the rely) and the
    System stores and crashes row;
  - README §4 and assumption A4.

## Against the plan (`M104.md`)

- Built as planned: items 1 to 4.
- `store_consistent`'s clauses are: the translog's seqnos are unique, it is
  bounded and closed (reopened at a fresh generation), the commit's local
  checkpoint is at most its max seqno, every document of the commit has its
  operation at a synced location (`lucene_logged`), and a document whose
  operations are all at or below the local checkpoint shows the latest of
  them (`lucene_settled`). The plan's "commit's seqnos at most its max
  seqno" is the local checkpoint bound plus `translog_bounded`.
- The plan's replay lemma is `replay_final_shows` and, for history writes,
  `restart_kept_shown`.
- Added beyond the plan: `store_commit_has_op` and
  `restart_keeps_committed_acks` (the commit half of "a write the store
  keeps"), `acked_request_write_survives_replica_crash` (the crash half of
  D52's REQUEST item) and the extension of `a5_replica_durability_witness`.
- The plan named the decision D55; that number went to David's checkpoint
  directive, so M104's is D56.

## Build

MCP: full session (ROOT, 40 theories) — 0 errors; no `sorry` or `oops`.
Checkpoints pushed under D55: `8a85074c` (System and `Restart_Durability`)
and `99d74f17` (Safety theorems and witnesses).
