# M16.1 report: the full-cluster restart (JAVA-7, CS-G5, MT-G6)

Done, on branch `m16-1-wip` (merged to the main branch). Full build: `isabelle build -b -o threads=8 -o parallel_proofs=1 -o timeout=300 -o quick_and_dirty=false -D .` ends `Finished Snapshots`. Java notes: `steps/M16-1-java-notes.md`. Decision D147.

## What the Java says (details with line numbers in the notes)

Only `Metadata` persists, so the register (generation, pending, uuid) survives and the four queues are lost; no process survives; a partially restored shard recovers from its store, not from the snapshot. The new master reads the repository data by listing the root (`uncleanStart`, best effort; A8 as the Java uses it) and its first write sets the safe generation to what it read. The seven shapes: (1) `pending > generation` is resolved by the listing; (2) a delete whose root was committed but whose cleanup was pending leaks its blobs (confirmed, not a safety problem); (3) a landed root with a lost entry is a complete snapshot, otherwise orphans; (4) nothing restores after the restart; (5) statuses and clones are orphans; (6) `repositoryStateId` is lost with the entries; (7) late writes are A17, A19, A22. No new Java issue; JAVA-7 is updated.

## What was built

`System_Steps`: the rule `full_cluster_restart` (participants Sip, Root, Finalize, Delete, Restore) with `system_restart`, `restart_copy`, `restart_handed` and the non-simp wrapper `restarted`. The step drops entries, deletions, cleanup, restores, statuses and the master's finalize, delete and root write (as a takeover: the root write may land late, the blobs are orphans), keeps the register, the store and the ghosts, and moves the master's copy of the shard generations to the end of its entries' chain (recorded as handed over). Guard: every data-node record has ended (the existing `abandon_shard_snapshot`; no shard step was added). No A21, no new assumption.

About 45 theories gained a restart branch or disjunct (listed in `git log`, titles `M16.1: WIP ...`); statements restated with a logged reason: `system_step_root_cases`, `system_step_writer`, `system_step_snapshot_statuses`, `system_step_sip_created`, `system_step_sip_events`, `system_step_shard_sip`, `system_step_restore_cases`, `system_step_copy_cases` (and `_other`), `system_step_sip_result`, `system_step_sip_indices`, `system_step_sip_generations` (assumes not restarted), `system_step_holder_cases`, `copy_moves_only_by_failed_finalize`, `new_member_cases` (two restart disjuncts), `restore_step_common`, `system_step_sip_names`, `system_step_finalize_cases`, `_delete_cases`, `system_step_restore_cases'` (assume not restarted). The headline theorems and `system_guarantee_holds_unconditional` are unchanged statements.

Proof support (reuse): `restart_twin` (the takeover of the same state has the same store, register, root, finalize, delete and unresolved data) with `r3_restart`; `restart_copy_extends`, `restart_copy_extends_success`, `restart_copy_extends_holder`, `copy_related_restart`, `restart_not_held`, `restart_copy_executing`, `generations_fresh_restart`, `restart_copy_used`, `restarted_effects`.

New theorems (`System_Zombies`): the world step `master_restarts`, `restart_reachable`, `restart_keeps_repository`, `restart_drops_queues`, `restart_repository_never_corrupted`, `restart_no_published_snapshot_lost`, `restart_no_generation_lost`, `restart_removes_nothing`. `Repositories_Headline.repositories_restart_reachable`: a joint restart of every key is a finite sequence of single steps.

## Findings and decisions

(1) The copy of the shard generations must move to the chain's end: with the old copy `link_handed_copy` breaks (a completed entry that held the data's generation is gone), and a later adoption of a landed root would drop a snapshot's shard files. The Java rereads the generations from the data it loads; the two agree when the root has landed, and when it lands later the Java loses that snapshot as in JAVA-6 (the model's choice is the safe one). (2) The listing: the Java's first load needs A8 (complete list of finished writes); the model's resolution copies up from the safe generation and does not. (3) The restores end with the restart (no step ends a restore at an arbitrary time otherwise); the shard records must have ended first. (4) Nothing was found false: every invariant carried over, the hard ones through `restart_twin` and the chain lemmas.

## Open

OPEN-13(c): late writes of a former life into a re-registered container stay open (the forms of A17, A19, A22); registration itself is not modelled (`system_initial` has an empty store). Slow commands: `system_step_copy_cases` steps (about 15 s each) and `System_Data_Agreement` (40 s in all).
