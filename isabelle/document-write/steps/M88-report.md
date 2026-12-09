# M88 report — FIDELITY_GAPS A5 (replica permit effects)

## Built

- `res_global_checkpoint` on `replica_engine_state` (Recovery constructions updated).
- `system_replica_permit_view` / `system_apply_replica_permit`.
- `sys_replica_permit_acquire` step; apply/success require `op_active > 0`.

## Build

MCP: Replica_Apply, Recovery, System, Safety — 0 errors.
