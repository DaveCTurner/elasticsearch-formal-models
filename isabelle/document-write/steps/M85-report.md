# M85 report — FIDELITY_GAPS A3 (after-write clear / op reset)

## Built

- `sys_after_write_clear` when `after_write_may_respond`.
- `sys_replication_reset` when `replication_may_ack`, re-initializing from
  `card (rt_in_sync …)`.

## Build

MCP: System, Safety — 0 errors.
