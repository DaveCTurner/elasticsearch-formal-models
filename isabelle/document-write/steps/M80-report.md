# M80 report — FIDELITY_GAPS A1 (T1/T2 wiring)

## Built

- `system_apply_primary_write`: sync realtime map+translog from primary; on
  accepted index, `engine_index_tracked` into listener and realtime searchers.
- `sys_primary_write_locked` uses that apply helper.
- T2 `system_acked_id_live`: ack + primary live + maps equal (not realtime hit).
- T1 `system_acked_refreshed_indexed`: index-gen + Lucene content ingredients
  (not `engine_visible = Some` as premise).

## Build

MCP: System, Safety — 0 errors.
