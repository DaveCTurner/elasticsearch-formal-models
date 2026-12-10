# M106 report — FIDELITY_GAPS A7 (the primary's after-write action belongs to one write) and A7 closure

## Built

- `System`:
  - `sys_after_write :: after_write_action option` became
    `sys_primary_after_writes :: write_receipt ⇀ after_write_action`.
    `system_ack_ok st w` reads `w`'s own action; with none it needs ASYNC.
  - Steps: `sys_after_write_start` (accepted, replicated, not acked, no
    action yet, a permit held, a location holding the write's operation in
    the primary's translog, durability read now), `_finish_core`, `_sync`
    (syncs the primary's translog up to the action's location under a
    permit), `_sync_fail` (new), `_finish_refresh`, `_refresh_fail` (new).
    `sys_after_write_clear` is gone.
  - The hand-over, store recovery, restart and crash drop every action;
    `system_writes_finished` (the relocation drain) needs every started
    action to have nothing pending.
  - Text: the ack text and a bullet in the crash/sync block cite
    `TransportWriteAction.java:304-322`, `:433`, `:442-457`, `:459-467` and
    `ReplicationOperation.java:203`.
- `Restart_Durability`:
  - M105's finite-translog invariant became `system_translogs_bounded`
    (every operation and the synced point before the next location, for
    the primary engine's, every replica engine's and every store's
    translog); `system_translogs_finite` and `system_reachable_translogs_finite`
    remain as corollaries, so M105's statements are unchanged.
  - New final subsection: `primary_write_logged`,
    `system_primary_after_writes_ok` with `_okD`, `_frame`, `_update`,
    `_initial`, `system_step_preserves_primary_after_writes_ok`,
    `system_reachable_primary_after_writes_ok` and
    `reachable_acked_request_primary_synced`.
- `Safety`:
  - `system_request_without_after_write_blocks_ack` reads the write's own
    action; the other witnesses use the renamed field.
  - `a5_replica_durability_witness`: (2) also gives the primary's REQUEST
    action for the acked write; new (3), the primary's REQUEST sync
    blocking an ack the replica allows. The run starts the action at
    `Translog_location 1 0 1`, finishes its core part and syncs it.
  - New subsection "The primary's REQUEST durability":
    `acked_request_write_durable_on_primary`, `crash_keeps_own_store`,
    `acked_request_write_survives_primary_crash`, `crashed_keeps_own_store`,
    `acked_request_write_kept_by_primary_restart`,
    `failed_primary_after_write_not_acked`,
    `failed_primary_after_write_stays_failed`.
- Docs:
  - FIDELITY_GAPS: status line, A7 header (CLOSED), "Since M106", bar check,
    limits and closure; A6 limit (a) points to M106;
  - D58; O23 (no-action ack and the refresh policy, A8); O24 (closure for a
    second look); O7, O18 and O22 updated;
  - TRACEABILITY: three new rows, three updated;
  - contract status: System row for the primary after-write, the A5 witness
    and rely, the A6 rely, and a new section "Safety / primary durability";
  - README §4 (three theorems) and assumption A4.

## Against the plan (`M106.md`)

- Built as planned: items 1 to 4.
- Added beyond the plan: the failure theorems
  (`failed_primary_after_write_not_acked`, `_stays_failed`), witness part
  (3), and `crashed_keeps_own_store`, which lets the restart corollary keep
  the primary down for any number of steps. A first version took the
  restart as the very next step after the crash, which the restart's
  guards (the master must allocate the copy again first) never allow; it
  would have been vacuous.
- The plan's "durability read when built" holds for started actions; a
  write with no action is acked under ASYNC as if its action were built at
  the ack (D58, O23).

## Build

MCP: full session (ROOT, 40 theories) — 0 errors; no `sorry` or `oops`.
Checkpoint pushed under D55: `873dd77a` (the per-write action, the bounded
invariant and the first Safety theorems).
