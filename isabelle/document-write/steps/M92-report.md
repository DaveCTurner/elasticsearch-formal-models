# M92 report — FIDELITY_GAPS A2 (T3 on the accepted-write history)

## Built

- Term fence: `sys_primary_write_locked` (and `primary_write_locked_intro`)
  require `pt = pts_operation (sys_terms st)`, Java's
  `getOperationPrimaryTerm()` (`IndexShard.java:1039,1350`).
  `primary_op_term_bounded` (`pt ≤ pts_operation`) and its lemmas are removed.
- Lucene doc values: `lucene_meta` per doc (seqno, primary term, version);
  `lucene_index_doc` sets it, `lucene_delete` clears it, `lucene_disk_copy`
  copies it. The primary index path writes it.
- OCC on the resolved current version: `resolve_doc_version` reads the
  version map, else the Lucene doc values (`resolveDocVersion`,
  `InternalEngine.java:1158-1187`). `primary_write_ok`, `plan_as_primary`,
  `primary_if_seq_ok`, `primary_version_ok` and the assigned version
  (`primary_assigned_version`) all read it. New `primary_cas_ok_iff`.
- Receipts carry `wr_term` and `wr_version`; `write_receipt_of` takes the term
  and assigned version.
- Ghost `sys_restored_versions`: the version each id resolves to right after
  the last crash; set by `sys_crash`, empty initially.
- Reachable invariant `system_occ_history_ok` (`System.thy`, induction over
  every step, using `system_write_receipts_ok` for fresh seqnos): accepted
  seqnos unique; every accepted term ≤ operation term; a higher seqno never has
  a lower term; each id's current version is that of its last accepted write,
  else the restored version. `system_step_operation_term_monotone`;
  `system_step_new_accepted_write`.
- T3 in `Safety`: `seqno_occ_correct_on_reachable`,
  `seqno_occ_unwritten_on_reachable`, `seqno_occ_system_write_on_reachable`,
  `accepted_write_uses_operation_term_on_reachable`,
  `accepted_seq_no_unique_on_reachable`, `accepted_terms_monotone_on_reachable`,
  `accepted_term_le_operation_term_on_reachable`; witnesses
  `seqno_occ_correct_on_reachable_witness` and
  `append_only_cas_on_reachable_witness`;
  `crash_restored_version_from_durable_lucene`. The single-step
  `seqno_occ_correct` and the M24/M41 frame lemmas now read the resolved
  version. Removed: the M41 `seqno_occ_correct_on_reachable` (reachability
  unused), `crash_clears_primary_occ_ok` and `crash_rejects_prior_if_seq_no`
  (false once a crash restores doc values, as in Java), the term-bound lemmas,
  and the map-only `live_*` helpers.

## Build

MCP: full session (ROOT, 39 theories) — 0 errors.
