# M103 report — FIDELITY_GAPS A6 part 3 (a write history and ack record that crashes keep)

## Built

- `System`:
  - Fields `sys_history` and `sys_ack_history`, empty at first. An accepted
    primary write joins `sys_history` (`system_apply_primary_write_history`)
    and `sys_ack_write` adds the write to `sys_ack_history`. No other step
    writes them; the crash, the promotion's close, the restart and the store
    recovery leave them alone.
  - Invariant `system_history_sets_ok` (`system_step_history_mono`,
    `system_step_preserves_history_sets_ok`,
    `system_reachable_history_sets_ok`): the engine's accepted writes lie in
    the history, its acked writes in the ack record, and the ack record in
    the history.
  - Invariant `system_history_terms_ok` (`system_history_terms_ok_frame`,
    `system_step_preserves_history_terms_ok`,
    `system_reachable_history_terms_ok`), with the history predicates
    `history_unique`, `history_terms_below`, `history_terms_at_most` and
    `history_seqs_at_term`. Its eight clauses: (seqno, term) unique; history
    terms at most the routing term and the operation term; in primary mode a
    history write at the operation term has a seqno at most the engine's max
    seqno; an idle promotion means no primary mode and history terms below
    its term; an acting primary out of primary mode with no promotion has an
    operation term above every history term; while the routing primary is
    initializing, history terms, a promotion's term and the operation term
    in primary mode are below the routing term; an empty master in-sync set
    means an empty history. Helpers: `routing_initializing`, the
    `*_initializing` lemmas for the master's fail and unassign changes,
    `system_step_initializing_primary`, `bump_terms_under_block_operation`,
    `activate_primary_mode_mode`, `activate_with_primary_context_mode`,
    `handoff_keeps_primary_mode`, `resync_steps_not_idle`,
    `system_apply_primary_write_preserves_promotion`.
  - `system_step_enters_primary_mode`: a step that enters primary mode keeps
    the history and is either the promotion's activation at the promotion's
    term or the activation of an acting primary with no promotion at its
    current terms.
  - Provenance: `receipt_translog_op`, `version_in_history`,
    `versions_in_history`, `translog_in_history`, `lvm_in_history`,
    `lucene_in_history`, `replica_in_history`, `engine_in_history`,
    `store_in_history` and the invariant `system_provenance_ok`
    (`system_step_preserves_provenance_ok`, `system_reachable_provenance_ok`):
    every version map entry (current, old, tombstones), Lucene doc value and
    index or delete translog operation of the primary engine, every replica
    engine and every store comes from a history write. About thirty helper
    lemmas carry it through the primary accept (`engine_in_history_accept`),
    the replica apply, the restart's replay (`replay_fold_in_history`,
    `restart_engine_in_history`), the commit, the crash and the hand-over.
    `system_current_version_in_history`: the current version of an id is the
    version of a history write.
  - Text: the M90, M94, M97, M101 and M102 notes now say that the engine's
    write sets restart and the run's history and ack record do not.
- `Safety`:
  - `a6_ack_state` (the acked, unsynced one-copy state) is split out of
    `a6_synced_ack_state`, which now adds the sync to it.
  - New subsection "The write history across crashes": `history_keeps_writes`,
    `ack_record_in_history`, `history_seqno_term_unique`,
    `primary_mode_entry_above_history`, `system_step_history_new`,
    `writes_after_primary_mode_ends_use_higher_term`,
    `writes_after_crash_use_higher_term`,
    `seqno_occ_accept_names_history_write`, `seqno_occ_on_history`,
    `seqno_occ_names_history_write`, `seqno_occ_unknown_rejected` and the
    witness `a6_history_witness`.
- Docs:
  - FIDELITY_GAPS A6 "Since M103";
  - D54 (invariant names corrected to the two built);
  - O19 narrowed to T1 and T2 across restarts (M104); O20 and O21 moved to
    M104; O4 notes that the history now spans engines;
  - TRACEABILITY: two new theorem rows (history and terms; T3 over the
    history), and the T1, T2, T3, crash and crash-theorem rows updated;
  - contract status: Safety / T3 (two rows), Safety / crashes (three rows
    and the rely), and the System failover, stores and crashes, and T3
    rows;
  - README §4 and assumption A4.

## Against the plan (`M103.md`)

- Built as planned: items 1, 3, 4 and 5.
- Item 2's single invariant `system_history_ok` is two invariants:
  `system_history_sets_ok` (the set inclusions, which need
  `system_write_receipts_ok`) and `system_history_terms_ok` (uniqueness and
  the term bounds, which need `system_terms_ok`, `system_guarantee_holds`,
  `system_unstarted_ok` and `system_relocation_ok`). The clauses are the
  plan's.
- The plan's theorem list maps to:
  - `history_keeps_writes` → as named, plus `ack_record_in_history`;
  - `history_seqno_term_unique` → as named;
  - `primary_mode_entry_fresh_term` → `primary_mode_entry_above_history`;
  - `writes_after_primary_mode_ends_use_higher_term` → as named, plus the
    step lemma `system_step_history_new` and the corollary
    `writes_after_crash_use_higher_term`;
  - `current_version_from_history` → `system_current_version_in_history`
    (`System`);
  - `seqno_occ_names_history_write`, `seqno_occ_unknown_rejected` → as
    named, plus `seqno_occ_accept_names_history_write` (any version type)
    and `seqno_occ_on_history` (the iff over the history);
  - `a6_history_witness` → as named, from the new `a6_ack_state`.
- Provenance leaves no-op translog entries free: a no-op names no document,
  so no version can come from it.

## Build

MCP: full session (ROOT, 39 theories) — 0 errors; no `sorry` or `oops`.
