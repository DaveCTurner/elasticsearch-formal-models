# M17-R report: review and refactor of M17.1

Branch `2026/11/27/snapshots-model`. Full build green (`Finished Snapshots (0:02:03 ...)`), no `sorry` in the new theories. Meaning of every definition and theorem is unchanged: the only edit to a theory is the line range in one comment of `Repository_View`.

## Commits
- `c9a1e56`: the Java line range of `doGetRepositoryData` (2740-2837, not 2842: 2838-2842 is the javadoc of `cacheRepositoryData`) in `Repository_View`, TRACEABILITY, the contract, the report and the Java notes; the M17.1 report named `view_reset_failed_load`, the definition is `view_reset_after_failed_load`; README section 4 ('What the theorems assume') now says what the view world adds and that no headline theory imports it; `doc/invariants.md` (the `create_indices_ok` entry and its break note state the view's theorem under A25, the JAVA-12 table row, the new section is numbered 13); `doc/system-digest.md` (the view bullet sat under the M16 heading: own heading).
- Theory index regenerated (last commit).

## Checks
- `git diff m16 -- System_Unconditional.thy` is empty; `System_Headline.thy` differs by one overview sentence (JAVA-12 with A25 and the view): prose only.
- Over the 639 added theory lines: no milestone or decision numbers, no `wf`, no history comments, no single-character variable. Every definition is used (`view_step`, `view_cache_after`, `view_start`, `unknown_repo_gen`, `view_register`, `state_roots`) or is a stated theorem (`view_read_is_root`, `view_create_indices_ok`, `view_finalize_guard_implied`, `view_restore_start_safe`). No dead code.
- Prose accuracy: README A11 and A25 rows, section 3 (no 'not modelled' item the view removes) and the M17 milestone paragraph are accurate; `System_Headline` overview accurate; TRACEABILITY rows give Java methods and lines; CONVENTIONS layout list lists both theories.

## Java line numbers (pinned commit 305a80f, read with `git show`)
Verified correct: BlobStoreRepository 208, 506, 520, 605-607, 800-835 (802 metadata, 809 `uncleanStart`, 811 best effort, 816-828, 830), 2551, 2554, 2557-2600, 2579 (cache hit), 2748-2760, 2770, 2778-2783, 2845-2870, 2952-2976 (reset 2972), 3093, 3196-3204, 3228, 3269; SnapshotsService 358-363, 379, 382-386, 735-790 (741 capture, 758-761 compare, 783 retry), 2075, 2077-2088, 2244, 2783-2785, 2822, 2840 (`beginFinalizeSnapshot`), 2868-2892 (`beginDeleteSnapshots`), 2878; RestoreService 402; RepositoriesService 754-877, 1110-1126. Wrong: `doGetRepositoryData` end (corrected). The pin is checked in `~/src/elasticsearch` as an object; its HEAD is the merge base, the files cited are unchanged between them.

## The new theories are parallel to the system layer
`Repository_View` and `System_Repository_View` are imported by nothing (`ROOT` order only), like `System_Remote_Reader`. That is by design (D148): the view changes no state `system_step` reads. Consequence: every headline theorem holds of `view_system world` for any reachable view world, because `view_world_ok_reachable` gives `system_reachable (view_system world)`. No headline statement over the view world is needed, and one would only repeat the system statement. Proposal, not made: if the user wants a visible headline, add to `System_Repository_View` a single theorem restating `repository_never_corrupted` and `restorable` for `view_system world` of a reachable world (three lines each, by `view_world_ok_reachable`). The content the view adds is already stated: `view_read_at_register_is_safe_data`, `view_create_indices_ok`.

## Observations (not changed)
- The theorems about a read are easy once `roots_consistent` is in place (the report says so). The content is the reading of the Java and `roots_consistent`; no suspicious proof.
- `view_world_step` allows `view_restart` at any time with the register's value, including while the node holds a cache: per node, the Java object is replaced. Fine.
- `view_apply_generation` in best-effort mode takes the hint `named` as an unconstrained number; it can exceed the register. Safe because a load of an absent root fails (`view_reads`) and `view_reset_after_failed_load` resets.
- `doc/questions-for-maintainer.md` row JAVA-12 still says 'M17'; the question (the fix, A25) is still open and is the right row.
- Several theory comments cite `BlobStoreRepository.java:520, 811` style line numbers: the correct ones.

## Slow commands
Not re-timed. The full build is 2:03 (it was 2:04 at M16); the two new theories add little.

## Next
M18 can state the restore read through `view_reads` (`view_restore_start_safe`). A theory that imports both `System_Repository_View` and a restore headline would be the first to join the two worlds.
