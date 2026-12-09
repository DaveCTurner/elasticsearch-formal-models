# M47 report

## Built

- `Auto_Id`: commit userdata (= maxUnsafe), restore-from-commit,
  propagate-from-primary; lemmas recovering unsafe across commit/restore.
- `Crash_Durability`: baseline carries `db_max_unsafe_auto_id`; volatile
  engine carries `ve_auto_id`; capture/restore round-trip.
- System capture/crash wire uses primary `pes_auto_id`.

## Build

MCP: `Auto_Id`, `Crash_Durability`, `Primary_Write`, `System`, `Safety`
checked, 0 errors.

## M47-R readiness

Ready.
