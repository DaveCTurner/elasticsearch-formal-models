# M16-R report: review and refactor of M16.1

Branch `2026/11/27/snapshots-model`. Full build green (`Finished Snapshots (0:02:04 ...)`), no `sorry` (the one grep hit is prose in `System_Headline`). The meaning of every definition and theorem is unchanged.

## Commits
- `92d61ab`: single-character variable `x` in the nine `notsucc` / `ns` statements (`System_Handed_Copy`, `System_Shard_Generation_Links`, `System_Unresolved_Copy`, `System_Unresolved_Steps`) renamed `fallback`; this commit also carries the removal of the 27 scratch scripts of the restart work from `wip/` (scaffolding, referenced nowhere; `.gitkeep` stays).
- `32a4105`: README section 4 (the theorems cover the restart; the restart's guard in the list of guards), `doc/invariants.md` section 12 (the guard argument).
- Theory index regenerated: no change (line ranges of the theories did not move).

## Checks
- `git diff m14 -- System_Unconditional.thy` is empty; `System_Headline.thy` differs by one overview sentence (the restart); prose only.
- Over the 1479 added theory lines: no milestone or decision numbers, no `wf`, no history comments, no dead definitions or lemmas (every new lemma is used, or is a cited theorem: the `restart_*` theorems and `repositories_restart_reachable`; `views_statuses` is a simp rule). Primed `system_step_restore_cases'`, `system_step_sip_generations` are restated variants that are used, not old versions.
- Prose: README A8 and M16 rows already accurate; sections 3 to 5 had no 'not modelled' item the restart removes (the 'what the theorems assume' paragraph lacked the restart: added); digest, TRACEABILITY row (Java methods and lines given), CONVENTIONS layout list: accurate.

## The restart's guard (every shard record has ended)
It loses no execution. A restart with a data node still running is the same as the node's records ending first: `abandon_shard_snapshot` has no guard but the record's own target, applies at any time, ends the record and answers the published status; the restart then empties the statuses anyway, so the two paths reach the same state. Intermediate states only add master steps. The late writes of such a record are A19 (fresh-named orphans) in both. Clone records are in the same slot map and are ended the same way. Residual difference: none found. The removal tails of the former life are kept after the restart (a superset of the Java, where they die with the processes).

## Slow commands (not changed)
Not re-timed; as noted by M16.1: `System_Data_Agreement` about 40 s in all (54 lemmas, 2321 lines) and `system_step_copy_cases` about 15 s per step. A split of `System_Data_Agreement` along its lemma families is possible but needs ROOT and layout changes and a rebuild of its dependents, and was not cheap; speeding the copy cases means restructuring a 45-theory case split. Neither is meaning-preserving-and-cheap, so both are proposals. Full build is 2 minutes (it was 1:09 at M14: the restart branch in 45 theories).

## Open
`Repository_Format` and `Blob_Container_Store_Types` still imported by no system theory (M14-R). M17 and M18 gain a restart case in every `system_step` case proof; see `fault-plan.md`, 'State at the close of M16'.
