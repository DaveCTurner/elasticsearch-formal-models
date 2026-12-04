# M11.2 report: the new-master takeover with an operation in flight

Branch `m11-2-wip`, merged to the main branch. Full build green: `isabelle build -b -o threads=8 -o parallel_proofs=1 -o timeout=300 -o quick_and_dirty=false -D .` ends `Finished Snapshots` (134 theories listed in `ROOT`).

## What was built

- The rule `master_takeover` (`System_Steps`: `system_takeover`, `takeover_allowed`, `takeover_inflight`, `takeover_orphans`, `same_except_slot`; participants Sip, Root, Finalize, Delete): the slot becomes `Write_idle`; the finalize and the delete are dropped; the root write in flight joins `root_inflight` (it may land late); the blobs the dropped finalize and delete may have written join `system_orphans`; the data of a dropped finalize or delete joins `system_unresolved` when `generation < pending`. Entries, deletions, cleanup, register, store and shard records stay. `System_Zombies.master_takes_office` performs it and needs `takeover_allowed`.
- Guard A21 (`takeover_allowed`, D132): JAVA-16 candidate and Q8 recorded; no earlier entry has a success where the in-flight finalized snapshot has one.
- `copy_related` and `completed_holder` (`System_Chosen_Generations`): the relation of a data generation to the master's copy, with `sip_step_completed_holder`, `finalize_state_holder`; `link_handed_copy` and `link_unresolved_copy` say `copy_related` (D131). Steps: `holder_finalize_response`, `handed_resolve_case`, `link_handed_copy_step`, `copy_related_keep`, `delete_await_copy`, `link_unresolved_copy_step` (the takeover cases use A21: the finalized entry is the holder).
- `new_member_cases` has the two takeover cases (the first also gives `takeover_allowed`). `system_step_finalize_cases` and `system_step_delete_cases` have a `system_takeover` disjunct; `root_protects_takeover`, and the takeover branches of `root_part`, `finalize_part`, `delete_part` (Listed_Steps, Listed_Blobs).
- D128 base change (D133): `metadata_clear`, `metadata_overwritten` in `Finalizer_Contract` (`Finalizer_Rely`, `_Steps`, `_Guarantees`, `_Faults` follow); `history_sound_finalize_at` handles a holder entry (`System_Sound_History_Names`); `system_step_sip_names` has `same_except_slot`.

## Statements restated (compare_statements.py against the main branch, 256 declarations differ, almost all by step lemmas weakened to `same_except_slot` or by takeover cases)

`finalize_start`, `finalize_read_existing_data` (snapshot absent from the data read), `finalize_write_metadata_blob(_failed)`, `finalize_position_ok` (clear for absent), `finalizer_step_store` and the `_failed_store` lemma (same conclusion), `finalize_start_blobs_absent` (absent or orphan), `deposed_step_cluster_state_frozen` and `zombie_step_deposed` (a step that stays deposed), `master_takes_office` (needs `takeover_allowed`), `link_handed_copy`, `link_unresolved_copy`, `link_generations_chosen_step`. The headline theorems and `system_guarantee_holds_unconditional` are unchanged as statements; `blobs_never_overwritten` now means no write changed a blob's content (D133).

## Abstractions (lose executions, not safety; M12 must cover them)

(1) Data nodes' shard snapshots and the old clone records stay. (2) The unissued writes of a dropped finalize or delete do not land later; only the root write in flight does. (3) A finalize whose snapshot is already in the data it reads does not proceed (the Java returns the data unchanged, FN-G4): the invariant `link_finalize_data` would need a new agreement between the entry and the adopted data. (4) `finalize_start_blobs_absent` shows absent-or-orphan only: that an orphan holds complete content (not a partial blob) is the guard of the finalize start, not a theorem; the missing invariant is "a snapshot with an entry has no partial `snap-` or `meta-` blob" (true: a failed write removes the entry in the same step).

## Java issues

JAVA-16 (candidate, recorded earlier), Q8. None new.

## Next

Theory index regenerated last. M12 (store weakening) must cover abstractions 1 to 3 and may prove 4.
