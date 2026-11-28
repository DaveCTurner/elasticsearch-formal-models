# M2-R report

## What changed (each its own commit, each after a full build)

- Imports: `Snapshots.X` qualifiers removed (d0deaa3).
- `Repository_Data` (1189) split into `Repository_Data` (735) and `Repository_Data_Cleanup` (468: restore-read kinds, cleanup
  list, deleting cleanup blobs, `store_extends`) (5137075).
- `Blob_Store_Repository` (1031) split into records and state (442) and four independent rule theories: `_Snapshot_Shard`
  (162), `_Finalize` with the cleanup (104), `_Write_Index_Gen` (210), `_Restore_Reads` (152) (ddb1b51).
- `Protection_Invariants` (1803) split into clauses (305), `_Data_Node` (521), `_Finalize` (194), `_Write_Index_Gen` (351),
  `_Cleanup` (378), `_Step` (105); `Integrity_Step` imports `Protection_Step` (a086d5c).
- `Restore_Finalized_Snapshots` (1359) split into `Restore_Finalize_Extends` (442), `Restore_Finalization_History` (649),
  `Restore_In_Progress_Snapshots` (226), `Restore_Later_Snapshots` (83) (3dc530b, e236c3d deletes the old file).
- `Generation_Preservation` (839) split into `_Data_Node` (244) and the master's rules (604) (763f4dd).
- Speed (e61c5ac): `get_repository_data_preserves_finalization_history` took 5.1 s (`auto` with `if_splits`); the read leaves
  the store unchanged, proved first, and the frame lemma then needs only `auto`.
- `status_clauses_frame` uses a named, commented `unchanged_key` instead of `undefined` (1b1a245). Comments saying "later
  milestone"/"will" now say what is not modelled (16fba85). Every theory has an overview.
- ROOT and CONVENTIONS.md section 2 updated in each split commit; TRACEABILITY.md headings and two open questions (215057a);
  README.md section 4 and DESIGN.md sections 9, 15 describe what the model proves (b2157d7).

## Sizes and times (one thread, `-o timeout=60`)

Theories 32 before, 46 after. Over 700 lines before: 1803, 1359, 1189, 1031, 839, 775, 753, 728, 711, 709. After: none over 775
(`Integrity_Snapshot_Shard` 775, `Restore_Invariants` 754, `Repository_Data` 735, `Shard_Generation_Preservation` 728,
`Integrity_Write_Index_Gen` 711, `Shard_Generation_Master` 709, left alone). Sum of command times 30.5 s before, 26.5 s after.
Slowest theory before: `Restore_Finalized_Snapshots` 10.1 s (one command 5.04 s). After: `Shard_Generation_Master` 4.0 s,
`Restore_Finalization_History` 3.4 s; slowest command 1.46 s. Full build 51 s before, 48 to 52 s after: the families form one
chain, so a split helps incremental rebuilds of a late theory, not the total.

## Evidence that meaning is unchanged

A script compared the text of every `lemma`, `theorem`, `definition`, `primrec`, `fun`, `lemmas`, `record`, `datatype` up to its
proof (comments removed) at ff7dfdb and at HEAD: 636 before, 636 after, none added, removed or changed. So `intact`,
`restorable`, `system_step`, `initial_state`, `system_invariant` and every theorem of `Safety.thy` are text-identical. `Safety.thy`
differs only in comments, `System.thy` and `System_Invariant.thy` only in `imports`. Only two proofs were rewritten (above).
Smoke test (scratch session, not committed): a 36-step run (two snapshots of one index and shard, the second reusing the first's data blob, then the two cleanup deletes) proved `system.reachable` with both snapshots finalized, `in_flight = None`, `cleanup_in_flight = {}`, the data blob present and both snapshots `restorable` at generation 1. Every snapshot-path rule fired, with `read_shard_generation` in the second snapshot; `mark_repo_corrupted` and the restore rules are not on the path.

## Proposals not made

- Twelve lemmas of `Restore_Finalization_History` (seven each in `Generation_Preservation_Data_Node`, `Protection_Data_Node`)
  repeat one `by (rule ..._frame[OF assms(1)]) (use assms(2) in <auto simp: RULE_def ...>)`. A `method` needs the `HOL-Eisbach`
  session in `ROOT`, which changes the `process_theories -l HOL-Library` workflow in CLAUDE.md. Not done.
- Rename the record selectors (proposal of M1-R stands).

## Nitpick

"Outside the fragment" (M2.6) is imprecise. Records, maps, sets and datatypes are fine: `blob_store state = Map.empty`,
`finalized state = {}` and `repository_data` goals give a counterexample in 1 s. The cause is the record update
`state' = state<| in_flight := None |>` on the 15-field `repository_state`, which every rule definition contains: at default
scopes the outcome is `unknown` within seconds, and at `card 1-3` it says `none` even for a trivially satisfiable goal, so
"no counterexample" there means nothing. No cheap fix without restating one-step goals over frame lemmas
(`in_flight state' = ...`) instead of rule definitions; no clause was changed.

## Model versus plan (not resolved, now documented)

- Shard generation blobs list data files, DESIGN.md section 15 said snapshots; the lower bound is an inclusion on files.
- The cleanup is a record with a list fixed at `set_safe_generation`, one blob deleted per step; the Java bulk delete is coarser,
  and a failed or partial delete is not modelled.
- `no_lost_updates` is for one master; a stale master breaks it (M2.5 report). `delete_started` and `reset_step` are empty, so
  `generation_monotonic` has no exception. `readable_generations` is the safe generation only.

## For M3

- A delete's lemmas: data level in `Repository_Data_Cleanup`; clause preservation in a new `Protection_*` theory imported by
  `Protection_Step` and the matching `Restore_*`, `Shard_Generation_*`, `Snapshot_Immutability` theories; the rule in its own
  `Blob_Store_Repository_<method>` theory imported by `System`. The families are one chain, so a change to `Repository_Data`
  rechecks everything.
- `Shard_Generation_Master`, `Shard_Generation_Preservation`, `Integrity_Snapshot_Shard`, `Restore_Invariants` (700 to 780
  lines) will pass 800 with a delete rule: split by rule group first.

Build: `cd snapshots/isabelle && /Applications/Isabelle2025-2.app/bin/isabelle build -o threads=1 -o timeout=60 -o quick_and_dirty=false -D .`
Final line: `Finished Snapshots (0:00:48 elapsed time, 0:00:49 cpu time, factor 1.01)`. No `sorry`.
