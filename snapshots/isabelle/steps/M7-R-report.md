# M7-R report: review and refactor of M7

Done. HEAD builds green (`Finished Snapshots (0:00:57 elapsed time ...)`), 131 theories (was 118), 65,754 lines (was about 65,740), no locale hypothesis. The one `sorry` hit is a word in the prose of `System_Headline`, not a proof.

## Changes (commits)
- `9b0e55c` split four large theories by their subsections with `scripts/split_theory.py` (it now takes a `title` for a piece that starts at a lemma): `System_Unresolved_Steps` (3161 lines) into `System_Unresolved_Frame` 753, `_Answers` 573, `_Shape` 666, `_Copy` 579, `_Steps` 629; `Root_Protocol_Faults` (2825) into `Root_Protocol_Fault_Rules` 1008, `_Resolution` 530, `_Guarantees` 738, `Root_Protocol_Faults` 576; `System_Shard_History` (1633) into `System_Shard_Chain` 669, `_Chain_Master` 452, `System_Shard_History` 530; `System_Shard_Generation_Links` (1428) into `System_Shard_Copy` 629 and `System_Shard_Generation_Links` 808. Each piece has an overview paragraph; ROOT lists them in dependency order (the last piece keeps the old name, so importers are unchanged).
- `3cda72b` the same for the next three: `System_Sound_History` (`_Names`), `System_Dropping_Containers` (`System_Minted_Indices`), `System_Chosen_Generations` (`_Flight`). Largest now: `System_Copy_Links` 1133, `System_Cleanup_Links` 1055.
- `66c4949` dead code: a script over all sources found 48 names occurring once and not in any document; 46 are `[simp]` rules or the API lemmas of `Blob_Container` and `Repository_Data` (kept) or the `zombie_*` headline restatements (kept); two lemmas removed (`awaiting_data_same`, `finalizer_step_chosen`). No definition was unused.
- `1bd5598` prose: pointers to step notes (`M0-java-notes`, `M5-2-java-notes`), `(M11)` and `phase F` removed from `System_Zombies`, `Removal_Tails_Contract`, `Restore_Snapshot_Contract`; single-character bound variables renamed (`a b`, `x`); `wip/` helper scripts and `build.log` deleted (none is named by CLAUDE.md or COMMON.md; `wip/.gitkeep` keeps the directory for the fast loop; ROOT does not use it).
- `a5f49bf` docs: `doc/system-digest.md` (line counts removed, milestone headings and run numbers removed, a list of the split theories, no stale pointer), CONVENTIONS section 2 (15 theories were missing: all listed), README status line (M1 to M7), TRACEABILITY has a new section for the fault rules (failed finalize and delete, root failure and resolution, late landing, failed bulk delete, partial blob, zombie, ambiguous task, retried create); the seven root fault rules in `Root_Protocol_Fault_Rules` name their Java method.
- `ac56f11` `doc/invariants.md`: a script checked every `` `name` (`Theory`) `` pair against `doc/index` (found `link_old_data` and `link_restore_rows` attributed to the wrong theory) and every backticked name against the sources (found four names that no longer exist: `link_shard_generations`, `shard_generation_invariant`, `finalize_list_unprotected`, `delete_list_unprotected`). Corrected, plus a check of the `live_set` conjuncts against the document: `link_root_requested`, `link_restore_data`, `live_containers`, `link_held_pending` were missing (new section 16). `link_old_data` was restated wrongly (it is also true when the root's operation is failing). Spot-checked against definitions: `link_old_data`, `link_report_copy`, `root_inflight_ok`, `link_shard_copy`, `link_root_requested`, `link_restore_data`, `link_unresolved` and `live_set` (conjunct list), `live_set_held`, `link_register_safe`, `write_slot_exclusion`. Milestone and run numbers removed from the section headings.
- `9e05bf3` theory index (131 theories).

## Evidence that meaning is preserved
`scripts/compare_statements.py c2b7ece` after the splits: `unchanged`, 2179 declarations before and after. After the two lemma removals the only differences are those two lemmas. No definition, headline theorem, `intact`, `restorable` or step relation changed.

## Not done, proposals
- Imports are not narrowed: each split is a chain (the first piece keeps the original imports), so a change to a late piece does not recheck an early one, but a piece imports every piece before it. Narrowing each piece to what it uses needs a dependency scan; the gain is small because the chain is the proof order.
- Decision numbers D8 to D14 and D81 stay in comments (they point at design decisions, not at construction).
- Fact labels `h`, `m`, `o` in proofs remain (M6-R proposal).
- Section 11 of `doc/invariants.md` still carries the working notes of the failure rules ('analysis') as a record of the interleavings; they are accurate but long.

## For M8
The unconditional closure will gain a case per reader step; `System_Copy_Links` and `System_Cleanup_Links` are the next theories to pass 1100 lines, split them by clause if they grow.
