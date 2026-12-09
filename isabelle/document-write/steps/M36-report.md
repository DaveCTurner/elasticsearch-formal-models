# M36 report

## Built

- `reassign_shard_copy`: allocate new aid into assigned/serving/in-sync via CS RMW.
- System `sys_reassign_shard_start_recovery`: reassign + `sys_recovery := Some (recovery_initial …)` when no recovery in flight.

## Build

MCP: `Shard_Failure`, `System`, `Safety` checked, 0 errors.

## M36-R readiness

Ready.
