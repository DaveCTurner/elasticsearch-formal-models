# M11-R report: review and refactor of M11

Done. HEAD builds green (`Finished Snapshots (0:01:05 elapsed time ...)`), 134 theories, no `sorry`. The brief was the orchestrator's prompt (no `M11-R.md`). Branch `2026/11/27/snapshots-model`.

## Changes (commits)
- `604fda4` removed two unused lemmas from M11 (`rebase_entries_shards` in `System_Handed_Copy`, `system_takeover_same_sip` in `System_Steps`; no user in theories or documents) and the five remaining decision numbers (D12, D13, D14) from theory comments (`Removal_Tails_Contract`, `Restore_Snapshot_Steps`, `System_Sound_History_Names`, `System_Views`). The formatter reflowed 18 lines of `System_Chosen_Generations` (whitespace).
- `ebd2519` documents: README section 4 prose said the takeover is only at a rest point and listed A16 (now: any point, A21, the list of assumptions "A1 to A15, A17 to A19 and A21"); `TRACEABILITY.md` row for `master_takes_office` rewritten, new row `master_takeover` with the Java methods and lines (`applyClusterState` 1347-1385, `runNextRepositoryDataWriteTask` 2783-2820, `addSnapshot` 358-399, `stateWithoutSnapshot` 693-810), its abstractions, marked open (JAVA-16, Q8); `doc/contracts/status.md` (CS-G2 row said A16 is the guard), `doc/contracts/master-takeover.md` (M7.4, M7.5, M11.1 sections marked superseded by M11.2), `doc/invariants.md` (slot and second-instance notes); `CONVENTIONS.md` layout line for `System_Zombies`. Deleted the M11 scratch scripts `wip/err.sh fast.sh go.sh inscase.py patch_sip_events.py` (tracked, referenced nowhere) and the untracked logs `wip/add.txt base.log cmp.txt go.log full.log`.
- The theory index is regenerated last (own commit).

## Checks with no change needed
- Of the 159 declarations M11 added, only the two above have no user (the others without a textual user are `[simp]` rules). `takeover_at_rest`, `takeover_free`, the old `copy_related_*` variants and the old `system_sip sys' = system_sip sys` first-disjunct lemmas are already gone (grep). No `wf`, no single-character variable in added text.
- Theory comments (`System_Zombies`, `System_Steps`, `System_Headline` overview, `Finalizer_*`) already describe the takeover at any point with A21; no milestone number in any theory comment now.
- Sizes: no new theory over 800 lines; largest unchanged (`Shard_Snapshotter_Writes` 1479, `Snapshots_In_Progress_Generations` 1407, `System_Chosen_Generations` 1393). Not split: chains of per-rule lemmas imported by later theories, so a split would not shorten a late rebuild.
- `doc/system-digest.md` section M11.2 and `doc/invariants.md` section M11.2 are accurate. `doc/decisions.md` and the earlier step reports are history and were left alone.

## Meaning preserved
`compare_statements.py m10` lists 257 changed declarations, all in the finalizer, system step, copy links and zombie theories (the weakened step lemmas, takeover cases, `system_step`, `zombie_step` with the new rule). `Repository_Data` (`intact`, `restorable`) and `Transition_System` are byte-identical to m10. The headline theorems in `System_Headline` differ from m10 only in the overview comment (`git diff m10`: no changed theorem line); `zombie_*` theorems keep their text. This review changed no definition body or statement (diff against the pre-review copies: comments, whitespace, two deleted lemmas).

## Proposals for M12 (the four abstractions M11.2 left; not implemented)
1. `finalize_read_existing_data` requires the snapshot absent from the data it reads. Java: `RepositoryData.addSnapshot` returns the data unchanged for a present id (FN-G4). Allow the present case as an idempotent add (the finalize then writes the same data under the next generation) and extend `link_finalize_data` to say the data read either lacks the snapshot or already lists it with the same shards.
2. `finalize_start_blobs_absent` as "absent or orphan of a dropped finalize". The missing invariant: a snapshot that has an entry has no partial `snap-` or `meta-` blob except as the orphan of a dropped finalize; needed so a re-run finalize's create of a partial blob is covered. Preserved by every create step of the finalizer (partial blob only for the finalized snapshot) and discharged at the takeover by `takeover_orphans`.
3. Data nodes' shard snapshots and the old master's clone records are kept at the takeover. A real takeover also re-resolves their reports (a shard report to a master that is no longer the one that asked; clone shards the new master drops when the entry has no statuses). Model by a takeover variant that drops the clones and lets late shard writes become orphans (A19 style).
4. Unissued writes of a dropped finalize or delete do not land later. Only a request already issued can land late (A17); an unissued one is a step the zombie never takes after deposition, since its tasks fail. Prove it as a lemma on `cluster_state_frozen` plus the absence of a Sip step in the deposed world, then state that the zombie's remaining writes are the issued ones.

## Open items, not mine
- Untracked and left: `wip/rest/` (74 copies from the M10.2 staged build), `wip/rem.txt`, `wip/delete_await.txt`.
- `wip/rest.sh errlist.sh dupcl.py` are referenced by the M10.2 report and stay.
- Discrepancy: `steps/README.md` lists M11.2 twice (row 78 done, row 79 old plan text); left as history.

## For M12
The takeover case sits in every `system_step.cases` proof (about 30 theories); the generic split proposed in M9-R ("a step that only changes shard statuses") is still not extracted and `same_except_slot` is the nearest thing.

Build: `isabelle build -b -o threads=8 -o parallel_proofs=1 -o timeout=300 -o quick_and_dirty=false -D .`
