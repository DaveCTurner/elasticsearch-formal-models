# M101 report — FIDELITY_GAPS A6 part 1 (node crash with per-copy durable stores)

## Built

- `Translog`:
  - `translog_durable` (the operations at synced locations) with
    `translog_durable_fields`, `translog_durable_ops` and
    `translog_durable_unsynced`;
  - `translog_last_location` (the last appended location, or an empty
    translog), with `translog_sync_last_covers` and
    `translog_durable_sync_last`.
- `Crash_Durability`:
  - `durable_baseline` now has the commit's `db_local_checkpoint` (renamed
    from `db_lcp_persisted`) and `db_max_seq_no`.
  - `capture_baseline` is the commit: flushed Lucene at the flushed
    generation, the durable translog, the processed checkpoint, the max
    seqno and the auto-id commit user data.
  - `empty_store`; `store_after_crash db tr` keeps `db`'s commit and the
    durable part of `tr`.
  - The in-place restore (`durable_baseline_of`, `restore_after_crash`,
    `crash_step` and their lemmas) is gone.
- `Primary_Write`: `apply_primary_accept_translog`.
- `System`:
  - State: `sys_stores :: allocation_id ⇒ durable_baseline` replaces
    `sys_baseline`, and `sys_crashed_copies` is new. Both start empty
    (`empty_store`, `{}`).
  - `primary_commit`: the primary engine's commit.
  - Steps:
    - `sys_primary_flush` replaces `sys_capture_baseline`.
    - `sys_primary_translog_sync` and `sys_replica_translog_sync` are new.
    - `sys_crash_primary` and `sys_crash_replica` replace `sys_crash`.
    - `sys_after_write_sync` also syncs the primary's translog up to the
      action's location.
    - Recovery's tracking start writes the target's store.
    - Store recovery writes `empty_store`.
  - Liveness guards on the copy's own steps: the replica permit, write,
    after-write sync and refresh, and success response; recovery start,
    tracking, mark, finalize and done; promotion; store recovery; and the
    relocation target at the handoff.
  - New lemmas: `primary_realtime_get_translog_update`,
    `primary_current_version_translog_update`, the stores-update simp
    lemmas (renamed), `system_apply_primary_write_preserves_crash_fields`
    and `system_apply_replica_permit_preserves_crash_fields`.
  - Every existing invariant is re-proved, with new cases for the crash,
    sync and flush steps.
  - New subsection: `copy_translog`, `system_durable_store`,
    `store_has_op`, the invariant `system_crashed_ok` with
    `system_crashed_ok_initial`, `system_step_preserves_crashed_ok` and
    `system_reachable_crashed_ok`, and `system_step_crashed_inert`.
- `Safety`:
  - `one_copy_state` and `two_copy_state` add `sys_crashed_copies st = {}`;
    `one_copy_state` also adds the primary's empty store.
  - Every witness carries the no-crash fact through its states. The
    tracking states write the target's store, and the A5 witness's
    after-write sync syncs the primary's translog.
  - The in-place restore lemmas are removed
    (`crash_restored_version_from_durable_lucene`,
    `crash_clears_held_doc_locks`); `_stable_under_baseline` is renamed
    `_stable_under_stores`.
  - New: `crash_enabled`, `crash_keeps_durable_stores`,
    `crash_resets_primary_node`, `crashed_copy_inert` and
    `a6_crash_durability_witness`.
- Docs:
  - D52 and O19;
  - FIDELITY_GAPS A6 "Since M101" note;
  - TRACEABILITY: store recovery row, plus five new rows replacing the
    `sys_crash` row;
  - contract status: Translog, the System crash row, the T3 row, Auto_Id
    commit user data, and a new Safety / crashes section;
  - README §4 and assumption A4.

## Against the plan (`M101.md`)

- Built as planned: items 1–5 and 7.
- Item 6 is built under these names:
  - `system_crash_keeps_durable_stores` → `crash_keeps_durable_stores`;
  - `crash_primary_ends_primary` → `crash_resets_primary_node`.
- Additions:
  - `crash_resets_primary_node` lists every reset in-memory part, not only
    the acting primary, primary mode and permits.
  - `crash_enabled` shows that a crash can happen in any state.
  - The witness's lost write is acked, not only accepted, so ASYNC's
    window is shown for an ack.
- `store_has_op` was added so the witness can say "the store holds the
  operation" without naming a location.

## Build

MCP: full session (ROOT, 39 theories) — 0 errors; no `sorry` or `oops`.
