# M89 report — FIDELITY_GAPS A5 (post_write_refresh / persisted)

## Built

- `sys_after_write_sync` also `lcp_mark_persisted` on primary processed checkpoint.
- `sys_after_write_finish_refresh` requires a location and runs
  `post_write_refresh policy loc` on `sys_listeners`.

## Build

MCP: System, Safety — 0 errors.
