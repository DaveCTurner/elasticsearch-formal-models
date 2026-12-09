# M1 report

## Built

- `Identifiers.thy`: `document_id`, `allocation_id`, `index_uuid`, `shard_id`,
  `seq_no` (with `unassigned_seq_no` / `no_ops_performed`), `primary_term`,
  `translog_location`; assigned-seqno lemmas.
- `Transition_System.thy`: `transition_system` locale with `reachable` and
  `invariant_rule`.
- `Doc_Id_Lock.thy`: same-id exclusion skeleton (`doc_id_locks_disjoint`).
- `Predicates.thy`: frozen shapes for `acked`, `refreshed_for`,
  `realtime_visible`, `search_visible`, `serving_*`, live seqno/term,
  `occ_match`; `document_content`.
- ROOT lists the four foundations theories; README §4 sketches remain the
  frozen T1–T3 shapes (unproved).

## Findings

- OCC match is both seqno and primary term (`occ_match_def`).
- Visibility consts stay opaque until composition; names are fixed.

## Open questions / JAVA issues

- None.

## Build

MCP bulk `check` on `ROOT`: foundations theories `checked`, 0 errors.

## M1-R readiness

Ready: shared types only; no Cluster_State / Lucene / subject components in M1
scope.
