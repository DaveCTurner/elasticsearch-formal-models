# M51 report

## Built

- `Replica_Apply`: `op_vs_lucene_doc_status`, `replica_indexing_strategy`
  (skipLucene / appendOnly / staleOp / processNormally);
  `plan_indexing_as_non_primary` using MSU gate + version-map compare;
  engine state carries `res_msu`.
- Lemmas: append-only when MSU allows; stale/normal by compare; skip if
  processed; apply updates live; stale preserves live.
- `Recovery` eng0 includes `res_msu = msu_initial` (carry/advance later).

## Build

MCP: `Replica_Apply`, `Recovery`, `System`, `Safety` checked, 0 errors.

## M51-R readiness

Ready.
