# M9-R report: review and refactor of M9

Done. HEAD builds green (`Finished Snapshots (0:01:07 elapsed time ...)`), 134 theories, no `sorry` (the only grep hit is the prose "no sorry" in `System_Headline`), no locale hypothesis. The brief for this step was the orchestrator's prompt (there is no `M9-R.md`).

## Changes (commits)
- `8d330dc` dead code and stale prose. Four lemmas with no user and no mention in any document removed: `cleanup_targets_subset`, `latest_generation_all_same`, `executing_replaced_waiting`, `sorted_success_prefix`. The `[simp]` lemmas that a script found with no explicit use (`abort_entry_snapshot`, `chain_status_queued`, ...) are used implicitly by `simp` and kept. Prose: `System_Headline` said the pause and the resume were not modelled (D122: they are `abandon_shard_snapshot` plus the publication of the status); `Snapshots_In_Progress` overview said the machine was the happy path with no abort; the `Shard_Snapshotter_Contract` comment on `PAUSED_FOR_NODE_REMOVAL` now says the distinct status is not represented.
- `2746932` `TRACEABILITY.md`: new section for shard failure, departure and abort (five rows: `update_shard_snapshot_failed`, `mark_shard_missing`, `fail_shard_snapshot`, `abandon_shard_snapshot`, the three delete-request rules), row 67 (`report_shard_result`) no longer says failure reports are not modelled, the Excluded list no longer lists failed, missing and node-loss as excluded; `CONVENTIONS.md` layout list names `System_Failed_Shards`; `doc/system-digest.md` lost its `M9.n:` prefixes.
- `5a6a232` README section 4: the coverage now includes the departed node and the abort and says A1 to A19 (it said A1 to A18 and "not node failure").
- The theory index is regenerated last (see the last commit).

## Checks with no change needed
- No `wf`, no milestone number and no build-history sentence in the M9-changed theories (grep); `(D14)`, `(D8)`, `(D81)` remain as decision references in three older comments. Single-character variables: none in the new statements.
- `doc/invariants.md` sections 18 and 19 and the status table already state the M9 rules and A19; `System_Steps`'s only M9 change is the guard `\<not> aborted`, whose comment is correct.
- Theory sizes: no new theory passes 800 lines; the largest are `Snapshots_In_Progress_Generations` (1405, was about 900 before M9), `Snapshots_In_Progress_Write_Slot` (1174), `System_Copy_Links` (1133, unchanged by M9). Not split: all are chains of per-rule lemmas whose later theories already import them, so a split does not shorten a rebuild of the late theories.

## Meaning preserved
`Repository_Data` (`intact`, `restorable`), `Transition_System` and `System_State` are unchanged since M8-R (git diff empty). `System_Headline` and `System_Steps` differ only in comments and in the guard added by M9.3. The removed lemmas had no users, as the build shows. No headline statement was edited.

## Proposals, not made
- `held_missing`/`held_failed` and `generations_fresh_missing`/`generations_fresh_failed` look like copies but are not: the failed case also hands the queued shard over (chain surgery with `hand_over_shard`), the missing case drops a queued link. A common lemma "a step that replaces one chain entry and keeps the rest is held-preserving" would shorten both, but is a proof rewrite of a few hundred lines; propose it to a later review with the SIP chain.
- `Snapshots_In_Progress_Generations` (1405) could split into freshness of the chain (`generations_fresh_*` per rule) and the rewrite lemmas; do it when the next fault adds a case.
- Decision references `(D14)` and similar in comments of `Shard_Snapshotter_Footprint` could go.

## Discrepancies, unresolved
- The model abandons a shard that a queued shard waited on by handing it over, where the Java copies the failure (D116): recorded, unchanged.
- A19 (zombie late writes) is an assumption, not a step (D117).

## For M10
Every new `sip_step` or `shard_result` case adds cases to about 90 `system_step.cases` proofs; extract a generic case split for "a step that only changes shard statuses" before adding one. `wip/rest/` (untracked, not mine) is the scratch session of M9.1 and can be deleted.

Build: `isabelle build -b -o threads=8 -o parallel_proofs=1 -o timeout=300 -o quick_and_dirty=false -D .`
