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

## Alternative B (D131) built so far, and the Java finding that stops it

Built (committed, `System_Chosen_Generations`): `completed_holder` (a completed entry holds `Shard_success g` at key), `copy_related sys key g`
(= rsg key = g, OR extends and unheld, OR completed_holder); `link_handed_copy` and `link_unresolved_copy` now say `copy_related ... (D key)`;
`copy_related_executing` (while a delete executes the holder disjunct is empty, so consumers needing extends get the old two disjuncts);
`sip_step_completed_holder` (a completed holder persists through every `sip_step` except finalize response and delete publish);
`finalize_state_holder`; `commit_leaves_no_rewritten_generation`. In `System_Handed_Copy` (UNTESTED: the theories before it still fail):
`chain_earlier_extends`, `system_step_holder_cases`, `holder_finalize_response` (copy_related after a finalize response).

FINDING (a real Java defect, needs the coordinator): the consumers of the new disjunct (`System_Copy_Links.link_held_cleanup_report:741`,
`System_Sound_History_Names:309`) fail, and the failure is a reachable execution, not a proof gap. Entries E0 < E (list order), E0 has success s0 at
a shard, E has success u (built on s0), E finalizes; E0 completes while E's finalize is in flight; the master changes after E's root write landed
(response lost). The cluster state still has E0 (success s0) and E (success u): the commit's `rewrite_generations` (E0's s0 := u) never ran. The new
master takes the FIRST completed entry (E0, `runNextRepositoryDataWriteTask`), reads the data D (which contains E, shard generation u) and finalizes
E0: `RepositoryData.addSnapshot(E0)` does `ShardGenerations.builder().putAll(this.shardGenerations).update(updated)`, so the shard goes back
to s0 (`RepositoryData.java:358-399`), and the old generation u is obsolete, so its blob is on the cleanup list. E's re-finalization is then a no-op
(`addSnapshot` returns `this` when the id is present). Result: E is listed with shard generation s0, which does not list E's files; the next delete
of another snapshot rewrites the shard from s0 and removes E's data blobs; u's blob is deleted. In the model: `history_sound_finalize`
and `link_held_cleanup_report` fail for exactly this interleaving. It needs only: takeover while a finalize is at `Await_publication` and an
earlier (still running or completed) entry has a success at a key where the finalized entry has one.
Recommendation (my guess at D132, not done): a guard on `master_takeover`: if `system_finalize` is `Await_publication` for S, no entry before S has a
success at a key where S has a success (call it A21); record the interleaving as a Java issue candidate (JAVA_ISSUES.md NOT edited: tell
the coordinator first). With the guard the holder relation is strengthened to `completed_holder` AND no entry before the holder has a success
at the key (persists: such an entry's key status is failed or missing by `shard_queueing`, terminal), which makes the E0 < E case a contradiction
in the consumers and keeps `holder_finalize_response` as is. Alternative: no guard, the headline theorems restated to exclude this interleaving.

## Next, in order

1. Coordinator decision on the finding (guard A21 or restated theorems). Then strengthen `completed_holder`, finish `copy_relation_step`
   (new statement: `copy_related sys key g` before and after, cases as now; split `copy_related` into the plain disjuncts, old proof renamed, and the holder
   branch by `system_step_holder_cases`/`holder_finalize_response`), the takeover cases (`link_finalize_data_await`: the key where D key is S's success
   is the holder), the finalize-done and delete-publish cases of `link_handed_copy_step` and `link_unresolved_copy_step` (S has no success at key:
   rsg and D key unchanged, the holder persists by `finalize_state_holder`), the consumers (Copy_Links:741, Sound_History_Names:309, Cleanup_Links,
   Handed_Copy:613, Held_Containers, Closure), `new_member_cases` callers System_Unresolved_Steps ~257 and System_Sound_History ~505.
2. `sh wip/go.sh` repeatedly (about 1 minute; `sh wip/err.sh Theory line`). Last run failed first at System_Copy_Links:741; then
   System_Unresolved_Shape:399 and System_Listed_Steps:559 (a takeover case: `blob_name in system_protected (removal_shared_of sys) or newly_ok
   sys sys' blob_name`); about 15 further theories not reached. `wip/fast.sh Theory` checks one theory on the Snapshots_Rest heap
   (`T=900 CT=100 sh wip/rest.sh <predecessor>`; the theory order is NOT the ROOT order for the early ones: Chosen_Generations is imported by Held_Generations, Held_Containers, Copy_Links, Shard_Chain, Shard_History, so the consumers must be repaired before Handed_Copy can be checked).
3. Base D128 (below), `system_guarantee_holds_unconditional`, headline theorems, fault pass, docs, real ROOT, full build, ff-merge, theory index.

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

Java issues: none found. The blocker is a model question (the Java reads RepositoryData afresh). Abstractions 1 and 2 need the
coordinator's acceptance or a further step.

Build: not green (last green: main, `Finished Snapshots (134 theories)`).
