# M86 report — FIDELITY_GAPS A3 (fan-out from in-sync)

## Built

- Dropped `replica_id`; replication pending/results keyed by `allocation_id`.
- `rop_targets` on the op; `mark_primary_applied` samples `rt_in_sync`.
- Fan-out / mark-stale / fail-shard / record-response return `option`,
  gated on target membership; System steps require `Some`.
- Reset after ack re-inits with the current in-sync set (not only its card).

## Build

MCP: Replication_Operation, System, Safety — 0 errors.
