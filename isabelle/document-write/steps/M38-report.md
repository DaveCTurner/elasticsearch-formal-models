# M38 report

## Built

- `Crash_Durability.thy`: durable baseline (flushed Lucene + translog frontier +
  persisted LCP); `capture_baseline` / `restore_after_crash` / `crash_step`;
  lemmas that crash clears the version map and restores LCP at persisted.
- System `sys_baseline` + `sys_capture_baseline` / `sys_crash` steps; crash
  restores primary from baseline and clears held locks / realtime state.

## Build

MCP: `Crash_Durability`, `System`, `Safety` checked, 0 errors.

## M38-R readiness

Ready.
