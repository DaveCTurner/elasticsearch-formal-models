# M2.5 report

## What was built
- Ghosts (`Blob_Store_Repository`): `written_repository_data :: generation => repository_data option`, set by `write_index_blob` on `Write_succeeded` (the pending generation is written as soon as its blob is), and `finalization_generations :: snapshot_id => generation option`, set by `set_safe_generation` on success. Helpers `written_generations` (domain), `snapshots_in`, `finalization_generation`. No rule's guard reads them (checked by grep: they occur only on the right of `:=` and in the two initial-state equations). `restore_step_fields` gained the two equalities.
- Clauses (`Restore_Invariants`), joined as `finalization_history` and appended to `restore_invariant`: `finalizations_recorded` (every finalized snapshot has a generation, above `empty_repo_gen` and not above the safe generation), `index_blobs_recorded` (each root blob in the store is the recorded data), `written_not_above_pending`, `written_data_keeps_finalized` (a snapshot with finalization generation G is in every written generation >= G).
- Preservation (`Restore_Finalized_Snapshots`, section "The history of the root blobs"): `finalization_history_frame` (steps that touch no ghost, only raise the generations and add no root blob), one `*_preserves_finalization_history` lemma per rule, `protocol_data_keeps_finalized`, `system_step_preserves_finalization_history`.
- `finalized_in_repository` was **replaced**, not kept: it is the corollary `finalized_in_safe_data` (the safe generation is a written generation >= the finalization generation, with its blob recorded). Keeping it as a clause would have been a weaker duplicate. Its old preservation lemmas are deleted; `finalize_data_keeps_finalized_restorable` and `set_safe_generation_keeps_finalized_restorable` now use the corollary.
- `Safety`: `no_lost_updates` in the plan's form (variable named `root_generation` because `generation` is a record field), `reset_step`, `generation_monotonic` (reachable state, `system_step`), `reachable_run`, `generation_read_never_decreases` (reachable state and `system_step^**`). `pending_generation_at_least_generation` kept. `created_snapshot_restorable` re-proved via the corollary.
- The five earlier theorems keep their statements and are re-proved.

## Decisions
- `reset_step` is the empty relation (`False`), documented with the Java's reset paths (M0 notes section 3). The model has none: `mark_repo_corrupted` is unreachable. `generation_monotonic` therefore proves the disjunct-free statement.
- The ghost update at `write_index_blob` overwrites. No freshness fact is needed: every finalized snapshot is in any data written there.
- A new clause family was not created; the clauses live in the restore family, as they are about finalized snapshots.

## What the proof uses, and what a stale master would break
1. `operation_generations`: the safe generation equals the finalize's expected generation from its start to its end (single master, one finalize at a time).
2. `protocol_extends_data`: the data written keeps every snapshot of the data at the expected generation (the Java's local `genId == expectedGen` check on its copy).
3. `finalizations_recorded`/`index_blobs_recorded`: the data at the safe generation is the recorded data and holds every finalized snapshot.
4. In `set_safe_generation`: pending equals the claimed generation, so nothing written lies above it.
A stale master or zombie breaks 1: its expected generation is below the safe one, so the data it writes lacks later snapshots. Step 3 of `writeIndexGen` (`generation == expected`) rejects it only after its blob is written, so the clause over *written* generations fails for the pending one unless the written ghost excludes rejected writes or the check moves before the write. The faults milestone must choose; JAVA-6 is the related change.

## Nitpick/Quickcheck record (order actually worked)
1. Helpers and clause definitions written and committed (no proof, not in the invariant).
2. Nitpick (cards 1-3, 90 s, `max_potential = 0`) on the one-step preservation of the four clauses for each of the 19 rules, hypotheses: the clauses, `generation_invariant`, `integrity_invariant`, `finalize_extends_repository`: no counterexample for any. Two controls (dropping `generation_invariant` and `finalize_extends_repository` from the hypotheses of `set_safe_generation`, and `generation_invariant` from those of `write_index_blob`) also found none, so the evidence is weak. Quickcheck not run.
3. Only then the proofs; the clauses did not change.

## Smoke test
Not done: no explicit two-snapshot run was built in a scratch session (the earlier 34-step run was not kept). The theorem instantiation is therefore untested on a concrete run.

## Open questions
None for the Java; no `JAVA_ISSUES.md` entry. For M2.6: `Restore_Finalized_Snapshots` is now about 1300 lines; the history section could move to its own theory in the review step. `snapshots_in` of an unwritten generation is empty. `delete_started` is still empty.

## Build
`cd snapshots/isabelle && /Applications/Isabelle2025-2.app/bin/isabelle build -o threads=1 -o timeout=60 -o quick_and_dirty=false -D .`
Final line: `Finished Snapshots (0:00:36 elapsed time, 0:00:36 cpu time, factor 1.00)`. No `sorry`.
