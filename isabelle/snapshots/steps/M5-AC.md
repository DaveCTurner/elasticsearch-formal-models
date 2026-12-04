# M5-AC: the SIP commit is atomic with the register's safe-generation update

Read [COMMON.md](COMMON.md) first (rules: commit after every successful full build and document edit, titles start `M5-AC:` with no `Co-Authored-By` line, no smoke tests, no liveness; size is not a reason to stop; work in
`isabelle/snapshots`, WIP in `wip/`, the fast loop and the `-b` build in `isabelle/CLAUDE.md`). Then read `doc/decisions.md` D60 and the decision that confirmed it (the atomic commit is important, user direction, and `repository_state_id` is kept),
`steps/M5-5-report.md` ('Finding: commit and the master's update are two steps'), `System_Steps.thy` (the rules `root_publish_finalize`, `root_publish_delete`, `finalize_report`, `delete_report` and the abstraction notes at the top),
and the reviewer's candidate 1 in the invariant review (summarised in D60).

## Goal

In the Java the commit is ONE cluster-state task (`BlobStoreRepository.java` L3221-3262, 'Step 3'): it sets `generation = pendingGeneration = newGen`, applies the caller's state filter (for a finalize `stateWithoutSnapshot`, which
removes the entry and re-bases and rewrites generations) and calls `updateRepositoryGenerationsIfNecessary` (L3395-3425, the re-basing). The maintainer confirms: **the `SnapshotsInProgress` commit lands when the safe generation advances.**
The `SnapshotDeletionsInProgress` entry of a delete is updated in a LATER update (`RemoveSnapshotDeletionAndContinueTask`). The model splits the commit into the root protocol's commit (`root_publish_*`) and the master's update (`finalize_report`, `delete_report`),
which creates the window in which `generation (system_metadata ..) /= safe_generation (system_sip ..)`; that window is why `link_register_safe`, `link_expected_safe` and the guards of D40 (`create_indices_ok`) and D42 (`restore_starts_safe`) exist. Remove the window.

## What to do

1. **Finalize.** Make the SIP side of the commit (`finalize_snapshot_done`: remove the entry, `rebase_entries`, `rewrite_generations`, set the safe generation, start ready deletes) a participant of the `root_publish_finalize` step: one joint
   step with participants the root protocol, the finalizer and SIP. Keep `finalize_report` only as the finalizer's notification of completion (or merge it, if nothing is left to do) and check what the finalizer position `Report_finalized` still needs.
2. **Delete.** Split `finish_delete_state` into the commit part (re-base, safe generation, the new shard generations from `Delete_done`) at the register step `root_publish_delete`, and the removal part (remove the deletion entry, start the next delete) at `delete_report`.
   Check against the Java (`BlobStoreRepository.java` L3221-3262, `SnapshotsService.java` around `RemoveSnapshotDeletionAndContinueTask`, `SnapshotsServiceUtils.java` L635-695) what exactly happens in each update and model that.
3. **The consequences.** Then `generation (system_metadata ..) = safe_generation (system_sip ..)` holds in every state, so: drop `link_register_safe` (or reduce it to that equality), simplify or drop `link_expected_safe`, drop the D40 and D42 guards if the
   joint step makes them redundant (the create's `safe_data_indices` and the restore's data then read the new data after the commit by construction), and re-examine the delete's `preserved = entry_indices` (it is taken from the SIP state at the commit step, which is now the SIP commit's state).
4. **Preserve what was proved.** Every theorem and live-set clause keeps its meaning. Use `scripts/compare_statements.py` before and after and explain every difference (renamed, removed because redundant, or restated). The unconditional closure
   (`system_guarantee_holds_unconditional`, from M5.6) and the live set must still be proved: update the step lemmas for the changed rules (one lemma per rule, fast loop), re-prove what breaks, and keep the locale hypothesis count at zero.
5. **Check against the Java and the contracts**: update the comments of `System_Steps.thy` (remove the 'abstractions' paragraph about the two-step commit and say what is modelled), the RP and FN and DC contract texts where they mention the two steps (`doc/contracts`),
   `TRACEABILITY.md`, `doc/system-digest.md`, `doc/invariants.md` if it exists, and `steps/M5-9-report.md`.

## Report and acceptance

`steps/M5-AC-report.md` (up to 70 lines): what changed in the step relation, which links and guards were removed or simplified (with the lines saved), the statement comparison, and anything that did not go as expected. Full build clean with no `sorry`;
`system_guarantee_holds_unconditional` still proved; `steps/README.md` and `doc/contracts/status.md` updated; the theory index regenerated at the end. Commit after each building change.
