# M5-AC report (in progress: finalize side done, delete side and guard removal remain)

## Done: the finalize commit is one joint step

`System_Steps.thy`: `root_publish_finalize` now has participants Root, Finalize and SIP. Premises: the root protocol answers
`Published new_generation`; `system_finalize sys = Some (Await_publication snapshot_id expected existing new_data)`; the finalizer takes
`Root_published (Published new_generation)`; SIP takes `Receive_finalize_response (Finalize_done snapshot_id new_generation)`
(`finalize_snapshot_done`: remove the entry, `rebase_entries`, `rewrite_generations`, safe generation, start ready deletes, slot
to `Write_choosing`). The register and the master's safe generation therefore move in the same step, as in `BlobStoreRepository.java`
L3221-3262. `finalize_report` is removed (the finalizer has nothing left to report).

Finalizer component (`Finalizer_Contract`, `_Steps`, `_Guarantees`, `_Footprint`, `_Rely`): the position `Report_finalized` and the
event `Finalize_reported` are removed; `finalize_receive_published` goes from `Await_publication` straight to `Emit_cleanup_list`
(the cleanup list is fixed there); `finalize_report_done` and its lemmas are removed. FN-G1 (`fn_g1_publication`) is restated at the
step that takes `Root_published` (same content: root blob holds the data, snapshot in it, snapshots kept, generation intact);
`fn_g5_cleanup_list_fixed` now says the commit step fixes the list in `Emit_cleanup_list`; `finalize_protects_receive_published` now says the
footprint only shrinks (after the commit the new data is protected by being the safe data).

System theories re-proved for the new rule: Write_Slot_Links (`finalizer_step_emit`, `link_finalize_slot_step`), Generation_Links/Step,
Copy_Links (`finalizer_step_commit_event`, `system_step_finalize_commit` replace `system_step_finalize_report`; `link_held_cleanup_report`
now starts from `Await_publication`), Cleanup_Links, Shard_Generation_Links (`system_step_copy_cases`, `link_shard_copy_step`,
`link_finalize_data` loses its `Report_finalized` conjunct), Restore_Links, Register_Indices, Root_Data_Link, Live_Clauses
(`finalize_indices` loses the `Report_finalized` clause: the finalize names no index after the commit), Listed_Steps/Footprints, and others (case renames).
`link_register_safe` lost its finalize conjuncts (only the delete window remains); `link_expected_safe` still stands for the delete.

## Statement comparison (`scripts/compare_statements.py HEAD`, 71 added, 83 removed)

Every difference is one of: a declaration that mentions the removed position `Report_finalized`, the removed event `Finalize_reported`, or
the rule names `finalize_report` / `root_publish_finalize` (datatype `finalize_position`, `finalizer_event`, `finalizer_step`, the position primrecs,
`system_step`, the step lemmas of the links); `finalize_report_done`/`finalizer_step_published`/`_reported`/`_quiet`/`finalize_published`
(removed: the finalize no longer has a published-but-unreported state); `link_register_safe` (restated without the finalize conjuncts).
No declaration of `live_set`, its clauses, `live_set_step`, the closure or `system_guarantee_holds_unconditional` changed.

## Remaining (not started)

1. Delete side (`finish_delete_state` split). Design: new SIP event `Receive_delete_published generation shard_generations` at
   `root_publish_delete` (participants Root, Delete, SIP): `rebase_entries`/`rebase_deletions` old new, `repository_shard_generations := new`,
   `safe_generation := new`, `write_task := Write_deleting new`, the deletion entry stays (Java: the commit task only re-bases). `Receive_delete_done`
   at `delete_report` then only removes the entry (`deletions_without_snapshots`), starts queued shards from `repository_shard_generations`
   (needs `start_queued_shards` to commute with the earlier re-base: check `rebase_entries` only changes `repository_state_id`), starts a ready
   delete, slot to `Write_choosing`; rely: `write_task = Write_deleting generation`. Expect a second case in each SIP invariant proof that
   mentions `finish_delete_snapshots` (about ten theories `Snapshots_In_Progress_*`).
2. Then `link_register_safe` and `link_expected_safe` (and `link_*_slot` pieces that only served them), the D40 `create_indices_ok` equality
   conjunct and the D42 `restore_starts_safe` equality conjunct can be dropped: `generation (system_metadata ..) = safe_generation (system_sip ..)`
   holds in every state once the delete commit is joint too. Prove that equality as a link (one lemma per rule) and delete the two links.
3. Update comments of `System_Steps.thy` (the abstraction paragraph on the two-step commit; the `create_indices_ok` and `restore_starts_safe`
   texts), `doc/contracts` (FN, DC, RP texts), `TRACEABILITY.md`, `doc/system-digest.md`, `steps/M5-9-report.md`, `steps/README.md`,
   `doc/contracts/status.md`; log a decision (next free number after D66): the finalize commit is atomic, `Report_finalized` removed.

## Build
`isabelle build -b -o threads=8 -o parallel_proofs=1 -o timeout=300 -o quick_and_dirty=false -D .` finished clean.
