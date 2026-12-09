# M84 report — FIDELITY_GAPS A3 (in-sync removal)

## Built

- `remove_in_sync` on Replication_Tracker (+ gcp_ok preservation).
- `sys_replication_complete_mark_stale` / `complete_fail_shard` also remove the
  allocation from `rt_in_sync`.

## Build

MCP: Replication_Tracker, System, Safety — 0 errors.
