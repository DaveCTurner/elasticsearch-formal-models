# M27 report

## Built

- `sys_held_doc_ids` on `system_state`; empty at `system_initial`.
- `system_step` alphabet: `sys_acquire_doc_lock`, `sys_release_doc_lock`,
  `sys_primary_write_locked` (requires `holds_doc_id_lock` on `pwr_id`).
- Characterizing lemmas: `acquire_doc_lock_holds`,
  `acquire_doc_lock_step_holds`, `primary_write_locked_intro`.
- Reachable guarantee still holds (lock steps preserve tracker/replication/
  listeners).

## Build

MCP: `System` checked, 0 errors; `Safety` rechecked green.

## M27-R readiness

Ready.
