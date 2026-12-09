# M75 report — FIDELITY_GAPS A5/B3 (+ A1 spine)

## Built

- `primary_engine_state`: `pes_lucene`, `pes_translog`, `pes_msu`,
  `pes_last_translog_loc`; request carries `pwr_content`.
- `apply_primary_accept`: Lucene index/delete → translog append → map put →
  mark processed; MSU advances unless append-only `Lucene_add_document`.
- `lucene_delete` on abstract Lucene store.
- `sys_capture_baseline` / `sys_crash` use primary Lucene/translog.

## Build

MCP: Lucene, Primary_Write, System, Safety — 0 errors.

## Remaining

A1 T1/T2 still take visibility as premises (M76). maybePut (B2) not yet.