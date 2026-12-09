# M87 report — FIDELITY_GAPS A5 (replica apply + success)

## Built

- `sys_replica_apply` updates `sys_replica` via `replica_apply_step`.
- `sys_replica_apply_success` applies then records `Replica_success` (targets-gated).
- `sys_replication_record_failure` for `Replica_failure` only.
- Removed free any-response `sys_replication_record_response`.

## Build

MCP: System, Safety — 0 errors.
