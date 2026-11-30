# M11.2 report: new-master takeover with an operation in flight (WORK IN PROGRESS)

Branch checked out: `m11-2-wip` (NOT merged; the main branch `2026/11/27/snapshots-model` is the last green state).
The full build is red on this branch. ROOT is the real ROOT (the Snapshots_Base split is scratch, recipe below).

## The rule (done, in `System_Steps`)

`system_takeover sys sys'` (a `[simp]` definition) and the `system_step` rule `master_takeover` with participants
{Sip, Root, Finalize, Delete}: slot := `Write_idle`; `system_finalize`, `system_delete` := None; the root write in flight is
dropped (a write at `Write_root_blob`/`Commit_root` joins `root_inflight` and, above the safe generation, `system_unresolved`,
`takeover_inflight`); the blobs the dropped finalize and delete may have written join `system_orphans` (`takeover_orphans`:
the two metadata blobs of the finalize's snapshot, `failed_finalize_orphans`, `failed_publish_orphans`, the delete's shard
generation blobs). Entries, deletions, cleanup, register, store, shard records are unchanged. `master_takes_office` of
`System_Zombies` now performs `system_takeover` (the guard `takeover_at_rest` and `master_clone_position` are removed).
`same_except_slot` and `system_takeover_same_sip` are in `System_Steps`; `finalize_position_snapshot` moved there.

Abstractions (to document in the docs pass): (1) the data nodes' shard snapshots AND the old master's clone records are not
dropped: they go on and report to the master of the day (the Java fails the old master's report and runs the clone again;
that second run, which would find its `snap-` blob present, is not modelled; `pending_snapshot_blobs_owned` would otherwise
break). (2) Writes of the dropped operations that have not happened yet are not modelled (only what they wrote so far is
orphaned): the old operation's later blob writes do not land after the new master's re-run. Only root writes in flight land
late (existing `root_inflight`). Both lose executions, not safety, but are weaker than the brief.

## Theories repaired on `m11-2-wip` (each builds in the Snapshots_Rest session)

System_Steps, System_Zombies (not yet built: depends on the rest), System_Frame (new: `sip_guarantee_write_idle`,
`takeover_inflight_ok`, `takeover_root_fault_guarantee`, `system_step_root_cases` has a last disjunct `system_takeover`),
System_Writers, System_Held_Containers, System_Entry_Links (`entry_snapshots_slot` simp; `system_step_sip_created` has a
second disjunct `system_takeover`), System_Write_Slot_Links (`system_step_sip_events` has a second disjunct
`system_takeover ... Finalize_component, Delete_component in participants`; a patch script `wip/patch_sip_events.py` converts
the users), System_Snapshot_Status_Links (`system_step_finalize_position` has a fourth disjunct; `finalize_holds_after`
assumes `not system_takeover`), System_Store_Links (`link_store` is weakened by `metadata_held`: a snapshot with an entry and
a metadata blob in the store has a finalize position OR the blobs are in `system_orphans`; `link_store_metadata_step`,
`system_step_orphans_grow`), System_Register_Indices (`system_step_inflight`: the takeover block added, NOT yet built).

## Known failing places at the last build (everything after them is unbuilt)

1. `System_Delete_Listed.present_blob_dead` (line 270, and the Global_metadata case below it): `link_store` now has the orphan
   alternative, so a present `snap-S` with `S` in the entries no longer implies a finalize position, hence the slot is no longer
   `Write_finalizing`, so `Write_deleting` is not contradicted. DESIGN POINT: strengthen the orphan alternative of
   `metadata_held` with `entry of S is completed and no deletion is executing` and prove it is preserved: a deletion becomes
   `Delete_started` only when no entry is `writing_to_repository` (`start_ready_deletions`, `delete_snapshots_new_entry`), a completed
   entry stays completed until it is removed (`hand_over_keeps_completed`, `rewrite_generations_completed`, `abort_entries_completed`),
   and orphans for S arise only from a finalize of S, which begins only without an executing deletion. A zero-shard entry created
   during a deletion is completed, but never has orphans.
2. `System_Register_Indices` line 513 (system_step_inflight): fixed in the tree, untested.
3. Not yet reached: the other ~20 theories with `cases rule: system_step.cases` (see `grep -c system_step.cases System_*.thy`),
   each needs a `master_takeover` case; most are closed by `by simp`/`auto` because `system_takeover_def` is a simp rule
   (the case fact is then an equation `sys' = sys(...)`).

## Base-session work not yet started (needed for the re-finalize, D128)

The re-run of a finalize for the same snapshot starts with `snap-S`/`meta-S` possibly present (the zombie's). The finalizer
contract requires them absent: `finalize_position_ok` (`Read_existing_data` and `Write_snapshot_metadata`: `outstanding` absent),
and `finalize_write_metadata_blob` sets `overwrote_blob` when the blob is present. Plan (D128, no new assumption): the content
of a metadata blob is a function of its name (`metadata_blob_content`), so a re-write is idempotent. Relax the absence clauses to
`absent or equal to metadata_blob_content`, set `overwrote_blob` only when the content differs, keep the rely (the environment
writes these names only with that content or removes them) in `Finalizer_Contract, _Rely, _Steps, _Footprint, _Faults, _Guarantees`
(base session, ~6 theories), and `System_Snapshot_Safety.finalize_start_blobs_absent`, `System_Create_Safety` (restate
`index_blobs_write_once`/`blobs_never_overwritten` for the same snapshot's own blobs). Then `system_guarantee_no_overwrite`.

## Scratch tooling (committed under `wip/`, untracked `wip/rest/` is generated)

To rebuild the breakage map: replace ROOT temporarily by a `session Snapshots_Base = HOL + sessions "HOL-Library" theories`
listing the ROOT lines before `"System_Steps"` (python: keep lines 0-2 and the quoted lines up to that one), run
`isabelle build -b -o threads=8 -o parallel_proofs=1 -o timeout=300 -o quick_and_dirty=false -d . Snapshots_Base`, then `sh wip/go.sh`
(about 3.5 minutes; lists the failing places `Theory.thy:line`; `sh wip/err.sh Theory line` prints the goal from `wip/go.log`).
`git checkout ROOT` before committing; never commit the split ROOT.

## Java issues

None found. Questions for the coordinator: the zero-shard entry corner above is a model question, not a Java one; the dropped
operation's later writes and the second run of a clone (abstractions 1 and 2) should be confirmed as acceptable or queued as a
further step (an extra ghost set of late writes and a landing rule).

## Build

Not green. Last green: main branch, `Finished Snapshots (134 theories)`.
