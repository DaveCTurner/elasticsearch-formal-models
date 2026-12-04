# M3-R report: review and refactor of M3

## What changed (each its own commit, each after a full build)

- 85074c2: two dead lines in `queueing_finalize` (a `have ... True` and an unused `executing_new`).
- df140b9: twelve lemmas of the SIP theories that nothing uses (checked by name across all theories), 84 lines.
- 6845e35: `queueing_sorted`, `queueing_follow`, `queueing_hand_over` (the clauses of `queueing` one shard at a time) replace the
  unfolding that four preservation lemmas repeated.
- Exclusion (3a33570): `no_init_after_start_ready` replaces the same six lines in two cases of `delete_excludes_work_preserved`.
  Write_Slot (7cb1f05): `rebase_ready_deletions_origin` replaces a repeated chain of three lemmas in two preservation lemmas.
- fc342ff: comments. `Boundary_Events` says what is not modelled instead of "the later phase"; the SIP overview cites `TRACEABILITY.md`,
  not a step note; `write_shard_generation_blob` says why the Java's duplicate-name abort has no guard.
- Traceability (59d1351): 13 SIP rows, two open questions, exclusions. Plan documents (b8d212b): `DESIGN.md` M3.1 no longer "running";
  the framework guide says the SIP machine uses the labelled form with `'shared = unit`. No theory was split: the six SIP theories
  are 282 to 624 lines (2911 in all, 2963 before) and the largest of the model is unchanged (`Shard_Generation_Preservation` 805).

## Times (one thread)
Slowest theories before and after: `Shard_Generation_Master` 4.79 s and 4.81 s, `Restore_Finalization_History` 4.56 s both,
`Restore_Invariants` 3.19 s and 3.18 s. The SIP theories take 7.3 s in all, 7.1 s after. Full build 1:00 before and after.

## Evidence that meaning is unchanged
A script compared the text of every `lemma`, `theorem`, `definition`, `primrec`, `fun`, `lemmas`, `record`, `datatype`, `inductive`,
`locale` up to its proof, comments removed, at ad6be90 and at HEAD: 838 before, 831 after. Removed: the twelve unused lemmas. Added: the
five lemmas above. Nothing changed. So `intact`, `restorable`, `system_step`, `initial_state`, `system_invariant`, every theorem of
`Safety.thy`, `sip_step`, `sip_rely_input`, `sip_guarantee`, `sip_guarantee_holds` and `sip_g1` to `sip_g10` are text-identical. The
only proofs rewritten are the preservation lemmas named above.

## Framework definitions that no theory uses (kept)
`Rely_Guarantee`: `local_step_composite`, `environment_step_composite`, `rely_preserves`, `environment_step_local_only`,
`_shared_only`, `_local_and_shared`, `_with_mixed_part` (`composite_step_cases` is used inside the theory). `Contract_Events`: locale
`contract_refinement` with `refines_initial`, `_internal`, `_visible`, `_environment`, `refinement_holds`; `joint_event_step` with
`_first_side`, `_second_side`, `_intro`. Used: `labelled_rely_guarantee`, `guarantee_initial`, `_local_step`, `_environment_step`,
`guarantee_holds`. The guide and DESIGN.md section 18 expect M4.1 and M4.2 to use all of them except possibly
`local_step_composite` and `environment_step_composite` (trivial; prune after M4 if unused). `Boundary_Events` types no theory
uses: `shard_marker`, `root_write_request`, `root_write_result`, `task_result`, `delete_response`.

## Proposals not made (meaning or design)

- Interface mismatches: `Receive_delete_done` carries the new safe generation and shard generations because `delete_response` has no
  fields. Proposal: give `Delete_done` those two fields (the Java has them in the response's `RepositoryData`) and use
  `delete_response` in `sip_event`. The machine reads shard results from its own state, not from `Finalize_start`; proposal: drop
  the contract text that says `finalize_request` carries them. `Boundary_Events` has no type for the cleanup start and result, the
  create and delete requests; `sip_event` has its own. Proposal: move them there when a second theory needs them (M5).
- `delete_snapshots_new_entry` allows a redundant second delete entry where the Java does nothing (a started delete covers all
  targets): an over-approximation, open in TRACEABILITY.md.

## Discrepancies between model and plan, not resolved

Contract SIP-G3 (queueing while any delete exists) holds in the Java only for an executing delete; `META_DATA` does not exist; cleanup is
rejected, not queued (M3-4 report). The contract text is for M3-C.

## For M4

`Snapshots_In_Progress_Queueing` (624) and `_Write_Slot` (570) will grow when abort and failed shards add statuses: split by status
family first. `Repository_Data` (794) and `Shard_Generation_Preservation` (805) are near 800. A change to `Repository_Data` rechecks
the SIP theories, because `Boundary_Events` imports it only for the type `repository_data` in `root_write_request`.

Build: `cd snapshots/isabelle && /Applications/Isabelle2025-2.app/bin/isabelle build -o threads=1 -o timeout=60 -o quick_and_dirty=false -D .`;
final line `0:01:00 elapsed time, 0:00:58 cpu time, factor 0.95`. No `sorry`.
