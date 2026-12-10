# M105 report — FIDELITY_GAPS A6 part 5 (a crashed copy can always restart) and A6 closure

## Built

- `Restart_Durability`, new final subsection "Finite translogs":
  - `translog_finite tr` (finitely many operations) and the reachable
    invariant `system_translogs_finite`: the primary engine's translog,
    every replica engine's and every store's.
  - `translog_finite_simps` (initial, sync, reopen, append),
    `translog_finite_durable`, `translog_finite_fields` (the engines' and
    stores' constructors), `translog_finite_replica` (replica append, apply
    step, sync).
  - `system_step_preserves_translogs_finite`, with explicit cases for the
    fifteen steps that update the primary engine, a replica engine or a
    store (primary write, replica write and syncs, flush, primary syncs,
    crashes, hand-over, store recovery, restart, recovery tracking,
    relocation handoff, replica permit), and
    `system_reachable_translogs_finite`.
  - `reachable_store_replay_finite`: every store's replay set is finite on
    reachable states.
- `Safety`, new final subsection "A crashed copy can always come back":
  - `reachable_restart_enabled`: on reachable states the restart needs only
    its own guards;
  - `allocate_and_restart_crashed_copy` (the master's existing-store
    allocation, then the restart), `crashed_in_sync_copy_restarts` and
    `crashed_copy_restart_keeps_acks` (with M104's
    `restart_keeps_durable_acks`).
- Docs:
  - FIDELITY_GAPS: status line, A6 header (CLOSED), "Since M105", bar check,
    limits and closure; A7 note for the primary's REQUEST durability;
  - D57; O21 resolved; O22 (closure for a second look); O4 retargeted to A9;
  - TRACEABILITY: one new row, two updated;
  - contract status: Safety / crashes (one new row, two updated);
  - README §4 and assumption A4.

## Against the plan (`M105.md`)

- Built as planned: items 1 to 4.
- Added beyond the plan: `allocate_and_restart_crashed_copy`, the shared
  two-step lemma behind both Safety theorems.
- The invariant needs no premise from other invariants: each step's new
  translogs are built from the old ones by append, sync, `translog_durable`
  or `translog_reopen`, or are `translog_initial`.

## Build

MCP: full session (ROOT, 40 theories) — 0 errors; no `sorry` or `oops`.
Checkpoint pushed under D55: `1aa5bc0e` (the invariant and the Safety
theorems).
