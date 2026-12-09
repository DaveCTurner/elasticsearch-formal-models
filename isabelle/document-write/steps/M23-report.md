# M23 report

## Built

- `Relocation_failed` phase and `relocation_fail` abort.
- Out-of-phase drain/refresh/handoff are no-ops.
- Abort before handoff keeps primary mode; abort after force-refresh keeps the
  EXTERNAL generation advance (T1/T2 survival).

## Build

MCP: `Relocation` checked, 0 errors; `System`/`Safety` rechecked green.

## M23-R readiness

Ready.
