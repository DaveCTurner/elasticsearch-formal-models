# M33 report

## Built

- `Shard_Failure.thy`: routing view; `fail_shard_copy` via CS RMW; remove from
  serving/in-sync; clear primary if same; no silent serving lemmas.
- System: `sys_routing`, assign + fail steps; characterizing lemma at System.

## Build

MCP: `Shard_Failure` and `System` checked, 0 errors; `Safety` rechecked.

## M33-R readiness

Ready.
