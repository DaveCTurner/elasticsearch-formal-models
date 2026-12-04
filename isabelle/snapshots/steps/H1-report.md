# H1 report: `index.latest` excluded from the model

## What was removed
- Rule `write_index_latest` (`Blob_Store_Repository_Write_Index_Gen.thy`) and its disjunct in `system_step`.
  `write_index_blob` now moves to `Set_safe_generation`, so the positions are `Set_pending_generation`,
  `Ensure_safe_generation_exists` / `Mark_repo_corrupted`, `Write_index_blob`, `Set_safe_generation`.
- Constructor `Write_index_latest` and its clause in every primrec over `write_index_gen` (`expected_generation`,
  `claimed_generation`, `operation_repository_data`, `index_blob_unwritten`, `index_blob_written`,
  `safe_blob_missing`, `protocol_absent_names`).
- Nine per-invariant preservation lemmas `write_index_latest_preserves_*` and their case branches
  (`Generation_Preservation`, `Integrity_Write_Index_Gen`, `Protection_Write_Index_Gen`, `Repository_Data_Consistency`,
  `Restore_Finalization_History`, `Restore_Finalize_Extends`, `Shard_Generation_Master`, `Snapshot_Immutability`,
  `Restore_Invariants`, `Shard_Generation_Steps`).
- `Index_latest_blob`, `Index_latest_generation` and their clauses (`blob_uuid`, `blob_snapshot`, `blob_shard`,
  `content_fits`, `restore_read_blob`, `cleanup_blob`, `master_blob`).
- `store_extends_write_latest`; the `index.latest` exception in `store_extends`, which now says no blob changes
  content; the `blob_name = Index_latest_blob` disjunct in `write_blob_store_extends`.

## Statement comparison (script, comments removed, up to the proof, before b6cf3d6 and after)
Every difference, and nothing else:
- removed: `write_index_latest`, nine `write_index_latest_preserves_*` lemmas, `store_extends_write_latest`;
- constructor or clause removed only: `write_index_gen` and its six primrecs above, `write_index_blob` (successor
  position), `blob_name`, `blob_content`, `blob_uuid`, `blob_snapshot`, `blob_shard`, `content_fits`, `restore_read_blob`,
  `cleanup_blob`, `master_blob`, `protocol_absent_names`, `safe_blob_missing`, `system_step` (one disjunct);
- `store_extends` lost the clause `blob_name \<noteq> Index_latest_blob \<longrightarrow>` (it only exempted the deleted blob);
  `write_blob_store_extends` lost its `Index_latest_blob` disjunct.
No other statement changed. All 46 statements of `Safety.thy` are textually identical, so `blobs_never_overwritten`,
`intact`, `restorable` and the rest keep their statements. (The script also counted ten bare `lemma`/`definition`
fragments that sat in the removed text; they are artefacts.)

## Unexpected or worth knowing
- The overwrite ghost `blob_overwritten` and `no_blob_overwrite` were not specific to `index.latest`: the data
  node's writes with `failIfAlreadyExists` false (A9) set it. Both stay, not vacuous. The comment of
  `blobs_never_overwritten` no longer mentions `index.latest`. No proof outside the deleted ones needed repair.
- The stale-master facts about `index.latest` remain only in comments saying it is not modelled.
- The rule and the constructors and clauses went in two commits (410aae5, 672e889); clause edits could not be
  built separately from the constructor removal because each clause is a case of the constructor's primrec.
- No smoke test, per the coordinator's instruction.

## Docs
`TRACEABILITY.md` (row removed, "Excluded" section with BSR 3301-3322), `doc/contracts/root-protocol.md`.
`doc/contracts/blob-container.md` already said excluded and needed no change.

## Build
`isabelle build -o threads=1 -o timeout=60 -o quick_and_dirty=false -D .` finished with
`Finished Snapshots (0:00:46 elapsed time, 0:00:47 cpu time, factor 1.01)`.
