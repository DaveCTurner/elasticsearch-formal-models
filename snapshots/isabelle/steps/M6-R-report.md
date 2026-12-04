# M6-R report: review and refactor of M6

Done. HEAD builds green (`Finished Snapshots (0:00:38 elapsed time ...)`), 111 theories, 49690 lines (was 112, 50454), no sorry, no locale hypothesis.

## Changes (commits)
- `cf3b684` removed 49 unused lemmas (found by a script: names occurring only at their definition and in no document), among them the `entry_keeps` lemmas, unused `*_cases` step lemmas, unused footprint and `intact_*` step lemmas, the `*_complete` lemmas of the delete's removal list.
- `0dcc7db` removed the then unused `entry_keeps` relation, and with it `System_Result_Links` (its one used lemma `distinct_snapshots_same` moved to `System_Register_Indices`; ROOT and the imports updated); removed the unused definitions `success_generations`, `all_shards_succeeded`, `unknown_repo_gen`, `blob_snapshot` and four more lemmas. Kept on purpose: the characterisation lemmas of `intact` (`intact_empty_repository`, `not_intact_*`).
- `ba7a72c` prose: no `monolith's ...` pointers, no D65 to D77 references, no `M5.2 report`, no `not yet in the model (M7 to M11)` in the theories; overviews added to `System_Generation_Links`, `System_Generation_Step`, `System_Generation_Safety`. `2dd8bbb`: 31 lemma statements had single-character bound variables (`g`, `k`, `e`, `x`, `a`, `b`, `d`); renamed to role names (11 theories). `60586a6`: overview for `System_Store_Typed`, `doc/system-digest.md` rewritten (no line numbers, no milestone headings, 4 missing theories, new counts), CONVENTIONS section 2 lists the 27 theories it lacked, README status line, TRACEABILITY joint-steps table (`root_publish_finalize`, `root_publish_delete`) and the `finalize_snapshot_done` row. `7fc9659`: `doc/invariants.md` section 8 rewritten (guards proved implied / faithful / assumptions in guard form). `bfd2a11`: theory index.

## Evidence that meaning is preserved
`scripts/compare_statements.py 68c42bd` (HEAD at the start): the only differences are REMOVED lemmas and definitions listed above and the 31 renamed-variable statements (checked by listing them: all bound-variable renames). No `System_Headline`, `System_*_Safety`, `intact`, `restorable`, or step-relation definition changed. The headline statements and `system_guarantee_holds_unconditional` are textually unchanged.
Pitfall met: a dead-code script that stops a block at the next `lemma` also swallows a following `interpretation`/`sublocale`; the first attempt deleted `system_removal` (build error, reverted). The block ends at `interpretation` and `sublocale` now.

## Checks with no change
- `wf`: no use. Markers: only the restore's in-use marker (`restore_marker`) keeps the name (D64). Naming remains: fact labels `h`, `m`, `o`, `a`, `b`, `c`, `p'`, `d'`, `e'`, `mid` in about 15 proofs (not variables of statements); left, mechanical to fix.
- Decision references D1 to D58 remain in comments (they point at design decisions, not at the construction).
- Largest theories: `System_Shard_History` 1498, `System_Dropping_Containers` 1169, `System_Shard_Generation_Links` 999, `Snapshots_In_Progress_Generations` 971, `System_Chosen_Generations` 969. Not split (D69 accepted the size; a split by `split_theory.py` would not shorten rebuilds, all are on the single import chain).
- Timing: the full build is 38 to 46 s; a per-theory timing was not obtained (`isabelle build -v` prints theory starts, not durations, and the theories load in parallel); no theory stood out in the log.

## Proposals not made
- Rename the remaining fact labels (above) and the 2-letter `es`, `xs` list names in `Snapshots_In_Progress_Held`.
- The guards `finalize_results_ok` and `delete_data_sound` stay in the start rules though proved implied (D74); removing them needs a rely-form conjunct in the contracts.
- `finalize_results_covered` is still a definition used in `finalize_start_guards_implied` and `System_Listed_Steps`, though it is not a guard (D73): rename it `results_covered` if M7 touches the finalizer contract.

## Discrepancies found, not resolved
- `System_Create_Safety.finalize_start_guards_implied` prose names `finalize_results_covered` as a guard of the start (D73 removed it as a guard).
- `README` section 5 and the contracts still say Java line numbers of the pinned commit; not rechecked here.

## For M7
The unconditional closure and each `link_*_step` proof have one `system_step.cases` branch per rule; M7 adds rules (failures), so expect every `*_step` theory of the link chain to need new cases. The largest theories (`System_Shard_History`, `System_Dropping_Containers`) will grow; split them by clause when they pass 1500 lines.
