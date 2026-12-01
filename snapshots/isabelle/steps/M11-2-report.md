# M11.2 report: new-master takeover with an operation in flight (WORK IN PROGRESS)

Branch checked out: `m11-2-wip` (NOT merged; the main branch `2026/11/27/snapshots-model` is the last green state).
The full build is red on this branch. ROOT is the real ROOT (the Snapshots_Base split is scratch, recipe below).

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

Built earlier: System_Steps, System_Frame, System_Writers, System_Held_Containers, System_Entry_Links, System_Write_Slot_Links,
System_Snapshot_Status_Links, System_Store_Links, System_Register_Indices (see below for the rule changes). This run:

- `System_Store_Links`: `metadata_held` is `position OR orphans_held`; `orphans_held` (new) is "present metadata blobs are
  in `system_orphans`" AND `pending_entry (system_sip sys) S` (new SIP-level definition: an entry of S is completed and no
  delete executes). `pending_entry_step` (all 21 `sip_step` rules, with `pending_entry_finalize_state`) proves it kept;
  at a takeover from a finalize position it follows from `write_slot_exclusion` and `delete_excludes_work`.
  `system_step_minted` has a takeover disjunct. `System_Delete_Listed.metadata_held_not_deleting` closes `present_blob_dead`
  (item 1 of the old Next list is DONE).
- `takeover_failed_data` (System_Steps) joins `system_unresolved` at a takeover when generation < pending: the data the
  finalize/delete awaits while the root write is in progress or failed. `snd ` takeover_inflight` is no longer unioned in.
  `System_Unresolved_Answers.r3_takeover` (unresolved_blobs_adoptable), `link_unresolved_shape_step` and `new_member_cases`
  (two new disjuncts, new assumptions `roots`, `old`) have takeover cases; the callers of new_member_cases are NOT finished.
- Weakened step lemmas (first disjunct `same_except_slot (system_sip sys) (system_sip sys')` instead of sip equality; users
  patched): `system_step_sip_result`/`system_step_sip_indices`/`system_step_shard_sip` (Container_Links, Record_Links),
  `init_survives`, Success_Blobs, Shard_History, Scheduling_Safety; `system_step_sip_generations` now assumes
  `not same_except_slot` (Chosen_Generations_Flight; users Chosen_Generations, Held_Generations, Handed_Copy);
  `system_step_not_both` has a third disjunct (Cleanup_Links). Explicit `master_takeover` cases: Generation_Step (two),
  Root_Data_Link, Shard_Generation_Links, Register_Restore_Data, Unresolved_Frame/Answers; `wip/inscase.py` inserts one.

## GENUINE BLOCKER (design decision needed): `link_unresolved_copy` after a takeover

`link_unresolved_copy` (System_Chosen_Generations) says: for D in `system_unresolved`, for every key, `repository_shard_generations`
(rsg) equals D's generation or D's generation is OLDER than rsg (`generation_extends ... D rsg`) and unheld. The failed finalize
keeps this by copying the entry's successes into rsg (`finalize_snapshot_state ... (safe_generation state)`, which also removes
the entry). A takeover leaves rsg alone and the entry in place, so for the awaited D (now unresolved) with a success `s` of the
entry, rsg < s and `s` is held by the entry: false. Real fix needed on the ADOPTION side: the Java new master reads
RepositoryData afresh, so adopting a landed D must refresh rsg from D (model: `resolve_safe_generation` copies D's shard
generations, a base `sip_step` change with the data as parameter), or take over with a preload of rsg (breaks
`success_chain_ordered`?). Decide, then finish `System_Unresolved_Steps` (`new_member_cases` callers there, in
Sound_History (done, untested), Unresolved_Shape rows/shape users (line ~441, 651)).

## Next, in order

1. Decide the blocker; implement; finish the four `new_member_cases` callers (System_Sound_History edited, untested).
2. `wip/go.sh` repeatedly (about 1 minute each now; failing places, then `sh wip/err.sh Theory line`). Last run failed at
   System_Unresolved_Shape:375 (fixed by new_member_cases, unbuilt) and System_Listed_Steps:559 (needs a takeover case:
   goal `blob_name in system_protected (removal_shared_of sys) or newly_ok sys sys' blob_name` after takeover); about 15 further
   theories are not reached. `wip/fast.sh Theory` checks one theory on the Snapshots_Rest heap (build the heap first with
   `T=900 CT=100 Q=false sh wip/rest.sh <predecessor>`), about 10 s.
3. Base D128 (below), `system_guarantee_holds_unconditional`, headline theorems, fault pass, docs, real ROOT, full build,
   ff-merge, theory index.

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

## Java issues

None found. The blocker is a model question (the Java reads RepositoryData afresh). Abstractions 1 and 2 need the
coordinator's acceptance or a further step.

## Build

Not green. Last green: main branch, `Finished Snapshots (134 theories)`.
