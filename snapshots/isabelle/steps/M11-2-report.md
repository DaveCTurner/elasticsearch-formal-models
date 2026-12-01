# M11.2 report: new-master takeover with an operation in flight (WORK IN PROGRESS)

Branch `m11-2-wip` (NOT merged; main `2026/11/27/snapshots-model` is the last green state). Build red. ROOT is the real ROOT (split recipe below).

## The rule (done, in `System_Steps`)

`system_takeover` (a `[simp]` definition) and the rule `master_takeover` (participants Sip, Root, Finalize, Delete): slot :=
`Write_idle`; finalize, delete := None; the root write in flight is dropped (`Write_root_blob`/`Commit_root` joins
`root_inflight`); the blobs the dropped finalize/delete may have written join `system_orphans` (`takeover_orphans`). Entries,
deletions, cleanup, register, store, shard records stay. `master_takes_office` (System_Zombies) performs it (`takeover_at_rest`
and `master_clone_position` removed). `same_except_slot`, `system_takeover_same_sip` are in System_Steps.
Abstractions (docs pass): (1) data nodes' shard snapshots and the old master's clone records are not dropped (they report to
the master of the day; the Java reruns the clone, not modelled). (2) later writes of dropped operations are not modelled, only
root writes in flight land late. Both lose executions, not safety (M12 store-weakening sweep must cover them).

## Theories repaired on `m11-2-wip`

System_Steps, Frame, Writers, Held_Containers, Entry_Links, Write_Slot_Links, Snapshot_Status_Links, Register_Indices, Store_Links
(`orphans_held`, `pending_entry`, `pending_entry_step`), Delete_Listed, Unresolved_Answers/Shape (`takeover_failed_data` joins `system_unresolved`
when generation < pending; `new_member_cases` takes two takeover disjuncts; its callers in Unresolved_Steps ~257 and Sound_History ~505 are NOT done).
- Weakened step lemmas (first disjunct `same_except_slot (system_sip sys) (system_sip sys')` instead of sip equality; users
  patched): `system_step_sip_result`/`system_step_sip_indices`/`system_step_shard_sip` (Container_Links, Record_Links),
  `init_survives`, Success_Blobs, Shard_History, Scheduling_Safety; `system_step_sip_generations` now assumes
  `not same_except_slot` (Chosen_Generations_Flight; users Chosen_Generations, Held_Generations, Handed_Copy);
  `system_step_not_both` has a third disjunct. Explicit `master_takeover` cases elsewhere; `wip/inscase.py` inserts one.

## Java finding re-verified, guard A21, alternative B (D131, D132)

Re-verified at 305a80f (`steps/M11-1-java-notes.md`, last section): CONFIRMED. Candidate JAVA-16 (`JAVA_ISSUES.md`), Q8 (`doc/questions-for-maintainer.md`), assumption A21
in the README table and `System_Headline` prose (A16 gone). `takeover_allowed` (System_Steps) is the second premise of `master_takeover` (fact (2) is still `system_takeover`).

Built and checked in `System_Chosen_Generations`: `no_success`, `completed_holder` (a completed entry holds `Shard_success g` at the key and no EARLIER entry has a success there),
`copy_related`, `split_two`, `queueing_init_before`, `hand_over_shard_split`, `start_queued_shards_split`, `abort_entries_holder`, `rebase_entries_split`,
`sip_step_completed_holder` (persists through every sip step but finalize response and delete publish; needs `queueing`), `finalize_state_holder` (three outcomes: the finalized
entry names g; the holder persists at g; an earlier holder is rewritten to the finalized success `new` and holds `new`), `commit_leaves_no_rewritten_generation`, `finalize_state_not_held`.
Checked: Copy_Links (`holder_commit_not_held`, `link_held_cleanup_report`), Handed_Copy (`holder_finalize_response`, `handed_resolve_case`, `link_handed_copy_step` restated as
`copy_related sys' key (D' key)`: rsg' = D' trivial, else holder branch via `holder_finalize_response`, else the old plain proof), Unresolved_Answers, Unresolved_Shape.
Pitfall found: `write` is an OUTER keyword (`obtain write where` is a syntax error: use `root_op`); `rule` with chained facts consumes them (use `apply` and `using ... apply simp_all`).

## Next, in order

1. `System_Unresolved_Steps:226`: `link_unresolved_copy_step` (as `link_handed_copy_step`: `rest` is now `copy_related`; the unresolved member's copy_related is kept by `handed_resolve_case`-style
   reasoning: rsg = g trivial, extends/unheld by `extends_transfer`/`unheld_generation_step`, holder by `sip_step_completed_holder`; the takeover case: the new member data is S's `new_data`,
   its key where S has a success is the holder (A21 gives no earlier success; `link_finalize_data_await` gives the data/entry link), elsewhere the old relation; finalize-done and delete-publish as in handed).
   Then `System_Listed_Steps:270` (takeover case: the root answer in `root_inflight` shape) and `:559` (`blob_name in system_protected (removal_shared_of sys) or newly_ok sys sys' blob_name`);
   about 12 later theories not reached (consumers `System_Sound_History_Names:309`, `new_member_cases` callers `System_Unresolved_Steps ~257`, `System_Sound_History ~505`, `System_Cleanup_Links`, `System_Held_Containers`, `System_Closure`).
2. `sh wip/go.sh` (3.5 minutes a run now: Chosen_Generations is early), `sh wip/err.sh Theory line` (the log keeps only the tail of a long goal: use `wip/fast.sh Theory` after `T=900 CT=100 sh wip/rest.sh <predecessor>`).
3. D128 base-session change (below), `system_guarantee_holds_unconditional`, headline theorems, fault pass, docs (master-takeover.md, status.md, invariants, digest, fault-plan, README 3 to 5), decisions D133+,
   real ROOT (`git checkout ROOT`), full build, ff-merge, theory index.

## Base-session work not yet started (needed for the re-finalize, D128)

The re-run of a finalize for the same snapshot starts with `snap-S`/`meta-S` possibly present (the zombie's). The finalizer
contract requires them absent: `finalize_position_ok` (`Read_existing_data` and `Write_snapshot_metadata`: `outstanding` absent),
and `finalize_write_metadata_blob` sets `overwrote_blob` when the blob is present. Plan (D128, no new assumption): the content
of a metadata blob is a function of its name (`metadata_blob_content`), so a re-write is idempotent. Relax the absence clauses to
`absent or equal to metadata_blob_content`, set `overwrote_blob` only when the content differs, keep the rely (the environment
writes these names only with that content or removes them) in `Finalizer_Contract, _Rely, _Steps, _Footprint, _Faults, _Guarantees`
(base session, ~6 theories), and `System_Snapshot_Safety.finalize_start_blobs_absent`, `System_Create_Safety` (restate
`index_blobs_write_once`/`blobs_never_overwritten` for the same snapshot's own blobs). Then `system_guarantee_no_overwrite`.

## Scratch tooling (`wip/`; untracked `wip/rest/` is generated)

Split ROOT (never commit; `git checkout ROOT` restores): keep ROOT lines 0-2 renamed `session Snapshots_Base = HOL + sessions
"HOL-Library" theories` plus the quoted lines before `"System_Steps"`; `isabelle build -b -o threads=8 -o parallel_proofs=1
-o timeout=300 -o quick_and_dirty=false -d . Snapshots_Base`; then `sh wip/go.sh` (about 1 min), `sh wip/err.sh Theory line`.

Java issues: JAVA-16 (candidate, recorded). Abstractions 1 and 2 need the coordinator's acceptance or a further step.

Build: not green (last green: main, `Finished Snapshots (134 theories)`).
