# M10-R report: review and refactor of M10

Done. HEAD builds green (`Finished Snapshots (0:01:00 elapsed time ...)`), 134 theories, no `sorry` (the only grep hits are the prose "no sorry"), no locale hypothesis. The brief was the orchestrator's prompt (no `M10-R.md`).

## Changes (commits)
- `0dfef86` `TRACEABILITY.md`: new section "Clone and repository cleanup" (six rows: create with a source, `start_shard_clone`, the two clone writes with their failure rules, `repository_cleanup_list`) with the Java methods and lines at the pinned commit (`cloneSnapshot` 435-532, `createShardCloneEntries` 538-720, `runReadyShardClone` 850-908, `BSR.cloneShardSnapshot` 652-756, `BSR.cleanup` 1041-1052, `runCleanup` 1274-1297, `staleRootBlobs` 1683-1713). Stale rows fixed: `delete_snapshots_add_to_waiting` said clones are not modelled; `finish_repository_cleanup` said the blob work is not here; the Excluded list still listed clones. README: "not the takeover (M10, M11)" now "(M11)".
- `45901e6` comments: `System_Steps` said the cleanup is not modelled and `Cleanup_done` is only for "nothing to write" (now names `repository_cleanup_list`); `Snapshots_In_Progress_Guarantees` listed SIP-G8 and abort as not modelled (reworded: rules are steps, not named clauses); the decision references `(D14)`, `(D8)`, `(D81)` removed from 11 theory comments (Footprint theories, Restore_Snapshot_*, `System_State`, `System_Steps`, `Removal_Tails_Contract`).
- `1f2f493` removed `publish_statuses_subset` and `publish_statuses_other` (System_Steps, no user, in no document).
- The theory index is regenerated last.

## Checks with no change needed
- `System_Headline` overview, `Shard_Snapshotter_Contract` (clone positions documented), `Snapshots_In_Progress` overview, `doc/invariants.md` sections 20 and 21, `doc/system-digest.md` (section on the cleanup), CONVENTIONS layout list (no new theory in M10), README sections 3 to 5 (A1 to A19, M10.1 and M10.2 add no assumption): all already state clone and cleanup as modelled.
- No `wf`, no single-character variable in the M10 statements, no milestone number in a theory comment (grep). Of the 40 definitions and lemmas M10 added, only the two above and the headline theorems (documented) have no user.
- Theory sizes: no new theory over 800 lines; largest unchanged: `Shard_Snapshotter_Writes` 1479, `Snapshots_In_Progress_Generations` 1407, `Snapshots_In_Progress_Write_Slot` 1174, `System_Copy_Links` 1133. Not split: each is a chain of per-rule lemmas that later theories import, so a split would not shorten a late rebuild (as M9-R).
- The `wip/` scripts named in the M10.2 report (`rest.sh`, `errlist.sh`, `dupcl.py`) are referenced only by that report and CLAUDE.md's general `wip/` text; they are scratch of a finished staged build and can be deleted with `wip/rest/` (untracked, not mine, not deleted).

## Meaning preserved
`Repository_Data` (`intact`, `restorable`) and `Transition_System` are untouched; `System_State` differs by one comment. `System_Headline` is untouched; `System_Steps` differs in comments and by two removed lemmas. Diff against the pre-review copies shows no change to any definition body or statement.

## Proposal: the M10.2 open gap (not made, it adds an invariant)
The cleanup's list can name a stale root blob `snap-S` or `meta-S` of a snapshot S that a running restore reads only if S is not in the safe data. Today DC-G2 holds because `removal_create_record` refuses a list that names a protected blob, i.e. the guard, not a theorem, excludes it. To prove it instead: add to the system links `link_restore_snapshot_in_data`: every running restore of a snapshot S has S in `repository_data_at store (safe_generation sip)`, or in the data the restore holds (`restore_run_data`). Proof sketch: preserved by `restore_starts_safe` (data at the safe generation is the run's data, and S is in it, from the restore request's guard that S is a snapshot of the data), by finalize (data only grows) and by delete (SIP-G7 `restores_not_deleted`: no delete entry covers S while a restore runs, so S stays in the data at the commit). Then `stale_root_blobs` of the safe data cannot name `snap-S` (it names only snapshots absent from the data), so `repository_cleanup_removals` is disjoint from the restore footprint without the guard. The link is analogous to `link_restore_rows` (which covers rows with indices only: a restore of a snapshot with no index has no row). Cost: one preservation case per system rule, about the size of `link_restore_rows` (`System_Restore_Links`).

## Discrepancies, unresolved
- `steps/M10-2-report.md` says the cleanup "may end before the tails finish": consistent with `Cleanup_done` being a master step and the tails being the removal component; recorded in D126, unchanged.
- DESIGN.md section on phases still lists SIP-G6 and SIP-G8 as "need failures, wait for phase F" (line 880); not edited (the plan document is history).

## For M11
The takeover will add cases to every `system_step.cases` proof; the generic split proposed in M9-R ("a step that only changes shard statuses") is still not extracted. `Shard_Snapshotter_Writes` (1479) is the largest theory and would split cleanly by position (snapshot rules / clone rules) if the clone is touched again.

Build: `isabelle build -b -o threads=8 -o parallel_proofs=1 -o timeout=300 -o quick_and_dirty=false -D .`
