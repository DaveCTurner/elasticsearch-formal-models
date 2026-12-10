# M98 report — FIDELITY_GAPS A4 part 5 (primary permits need primary mode)

## Built

- System:
  - Guards: `sys_permits_try_acquire` grants a permit at once only in
    primary mode (`acquired ⟶ rt_primary_mode (sys_tracker st)`); a permit
    delayed by a block is still queued as before. `sys_primary_write_locked`
    needs primary mode as well as an active permit, because the other
    copies' replica permits share `sys_permits` (A9, A10).
    `primary_write_locked_intro`
    gains the premise.
  - Lemmas and theorems (new section "Primary permits need primary mode"):
    `try_acquire_permit_delayed`, theorem `primary_permits_need_primary_mode`,
    `system_step_leaves_primary_mode`, the invariant `system_unstarted_ok`
    (`system_unstarted_ok_initial`, `system_step_preserves_unstarted_ok`,
    `system_reachable_unstarted_ok`), theorem
    `unstarted_shard_has_no_writes`, corollary `takeover_keeps_writes`.
- `Safety`:
  - The index creation subsection (`advance_gcp_stays`, `one_copy_state`,
    `index_created_witness`) moves, unchanged, before T2; the reallocation
    and last-copy-failure witnesses stay under "A4 — primary allocation".
  - `acked_write_witness` starts from `one_copy_state p (Suc t)` and writes
    at term `Suc t`; `acked_write_reachable` is unchanged on top of it.
    `acked_refreshed_write_reachable` refreshes with
    `sys_public_shard_refresh`, since listeners are enabled after the start.
    `seqno_occ_correct_on_reachable_witness` and
    `append_only_cas_on_reachable_witness` assume `0 < t` and start from
    `index_created_witness`.
  - `a4_recovery_witness`, `a3_replication_witnesses`, `a4_failover_witness`
    and `a4_relocation_witness` discharge the new premises (the permit step
    now has two, and each write shows primary mode).
- Docs: D47 (index row, and D40 points to it); O14 resolved; FIDELITY_GAPS
  A4 (before M98, attempted M98, not met after M98) and A10 (`Not met`
  narrowed, M94 and M97 notes, since M98); TRACEABILITY; contract status
  (System guarantees, Rely, index creation witnesses); README §4.

## Against the plan (`M98.md`)

- Built as planned: items 1–4.
- `takeover_keeps_writes` covers accepted as well as acked writes, which the
  M97 plan for M98 asked of a store recovery ("discards no accepted or acked
  write"); a relocation handoff keeps both, and a store recovery finds both
  empty.
- `system_step_leaves_primary_mode` was added to back D47's claim that the
  write's check is Java's for primary permits.

## Build

MCP: full session (ROOT, 39 theories) — 0 errors; no `sorry` or `oops`.
