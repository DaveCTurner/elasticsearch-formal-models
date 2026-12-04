# M5-R report (early reorganisation part)

Done: steps 1, 2, 3, 6 and 7 of `M5-R.md`. Not done: step 4 (duplication in the per-rule proofs), step 5 (speed measurements), the milestone review proper (runs after M5.6). No statement, clause, obligation or hypothesis changed.

## Baseline and the comparison
- Baseline revision: `42eb9bc` (before this step). `python3 -I scripts/compare_statements.py 42eb9bc` normalises the whitespace of every top-level declaration (lemma with its proof, definition, primrec, locale, ...) of all `.thy` files
  at the revision (including `growth/`) and of the working tree, and compares them as multisets. Result after every split: `unchanged`, 1764 declarations before and after. It compares whole blocks, so proofs are identical too.
- Open locale hypotheses, unchanged: `obligation_marker_published`, `obligation_removal_listed_blobs_unprotected`, `obligation_removal_container_blobs_unprotected`, `obligation_removal_containers_unwritten`,
  `obligation_removal_finalize_list_unprotected`, `obligation_removal_delete_list_unprotected`, `obligation_live_set_preserved_l3` (`System_Obligations`).
- `scripts/split_theory.py` cuts a theory at given line numbers into a chain of theories (each imports the previous one; imports are not yet narrowed beyond the chain).

## What moved where
| Before | After (lines) |
| --- | --- |
| `System_Snapshot_Links` (2513) | `System_Entry_Links` 287, `System_Write_Slot_Links` 747, `System_Marker_Links` 561, `System_Store_Links` 276 (`snapshot_links`, `snapshot_links_step`), `System_Delete_Listed` 678 (`live_delete_listed`) |
| `System_Live_Set` (1396) | `System_Live_Clauses` 368 (the clauses, `live_publications`), `System_Live_Roots` 369, `System_Live_Uuids` 341, `System_Live_Set` 345 (`live_set`) |
| `System_Writers` (871) | `System_Writers` 491, `System_Step_Writes` 389 (`system_step_store`); `System_Discharge` imports the latter |
| `growth/System_Index_Growth` (677, session `Snapshots_Growth`) | `System_Index_Growth` 236, `System_Root_Data_Link` 306, `System_Register_Indices` 153, in `Snapshots`; the `growth/` session and directory are gone (decision D49) |
- `System_Container_Links` (411) was not split (under 800 lines). Largest System theory now: `System_Write_Slot_Links` 747. Component theories over 800 lines (not touched, outside this step): `Restore_Snapshot_Steps` 918, `Delete_Snapshots_Contract` 814, `Shard_Generation_Preservation` 805.
- `steps/M5-9-report.md` lemma locations, `CONVENTIONS.md` section 2, `ROOT` (dependency order) updated; `doc/system-digest.md` written and linked from `CLAUDE.md` and `steps/COMMON.md`.

## Builds
`isabelle build -o threads=1 -o timeout=1000 -o quick_and_dirty=false -d . Snapshots`: the Snapshots session takes about 2 minutes (1:56 to 2:02 elapsed) before and after the split. No per-theory timing was taken. A late theory change now rechecks only the
later theories of the chain (for example the M5.6 work in `System_Container_Links` and the growth theories no longer recheck the links).

## The theory index (first run, D47)
`python3 -I scripts/make_theory_index.py --build`: about 2 minutes (one full build), 112 theories, `doc/index/` 456 KB, 3,300 entities. The first output was wrong and I fixed the script:
(1) the export gives file paths as `~/...`, so every file was skipped (all counts 0); (2) offsets are in Isabelle symbols (`\<Rightarrow>` is one), so line numbers drifted by up to 30 lines in long files, now decoded;
(3) a range was only the name token, now it is the whole command block (command line to the line before the next command); (4) datatype and record generated thousands of auxiliary names (`arity_*`, `*_inst`, `*_pre_*`), now filtered;
kind is the command (`lemma`, `definition`, `primrec`, `inductive`, `record`, `datatype`, `type`). Spot checks against the sources (`link_store`, `link_store_step`, `snapshot_links_step`) match. A rerun without `--build` takes 2 seconds.

## For the M5.6 successor
- Build one session. Iterate with `process_theories -d . ... Snapshots.System_Register_Indices` (or the theory you edit); read `doc/system-digest.md` and use `grep -rn NAME doc/index`.
- Lemma locations: `delete_step_indices`, `finalizer_step_indices` in `System_Index_Growth`; `link_root_data*` in `System_Root_Data_Link`; `root_step_generation_change`, `register_indices_step` in `System_Register_Indices`;
  `live_indices*` and `link_markers_init` in `System_Container_Links`; `snapshot_links*` in `System_Store_Links`; `live_delete_listed` in `System_Delete_Listed`; `live_set` in `System_Live_Set`; `system_step_store` in `System_Step_Writes`.
- Still to do from the brief: duplication extraction, speed, and the review proper.

## The review proper (second run)
Done: D64 rename, `doc/invariants.md` (D55). Split `System_Restore_Links` (1594) into `System_Restore_Links` 717, `System_Register_Restore_Data` 505, `System_Restore_Rows` 390 (statements unchanged, `System_Dropping_Containers` imports the last). Not done: the other splits below, step 4 duplication, per-theory timings.
- **Rename** (`scripts/rename_markers.py`, word-boundary token map; `compare_statements.py 82e04eb --rename-markers` shows `unchanged`, 2246 declarations; the old revision's text goes through the same map): `Init_marker` to `Init_shard_snapshot_status`, `Abort_marker` to `Abort_shard_snapshot_status`, type `shard_marker` to `data_node_status`,
  `shard_markers`/`system_markers`/`protection_markers` to `..._snapshot_statuses`, `publish_markers`, `link_markers*`, `link_marker_unique` (now `link_snapshot_status_unique`), `marker_published`, `obligation_*marker*`, `marker_blobs` likewise; theories `System_Snapshot_Status_Links`, `System_Snapshot_Status_Records`.
  The restore's in-use markers (`restore_marker`, `Restore_marker_sent`, `Receive_restore_marker`) keep their names. In files that mention them, plain local variables and prose called `marker` were left. Contracts, TRACEABILITY, digest, CONVENTIONS and `M5-9-report.md` renamed; `decisions.md` and older reports keep history.
- **Common type**: `Shard_Snapshot_Status.thy` (imports `Identifiers`, in `ROOT` before `Boundary_Events`) holds `shard_snapshot_status = Shard_queued | Shard_init | Shard_success`; it replaces SIP's `shard_status` (a pure rename: qualified `Snapshots_In_Progress.Shard_*` became `Shard_Snapshot_Status.Shard_*`). The comparison treats the move as a rename, so no statement changed.
- **Proposal, not done**: the shard snapshotter's handed-over status is `data_node_status` (`Init_shard_snapshot_status s i sh previous`, plus an abort constructor), not a `(snapshot, index, shard, shard_snapshot_status)` tuple; making the set hold `Shard_init previous` of the common type would change statements (every `Init_... \<in>` occurrence, the abort constructor, `snapshot_status_target`), so it needs its own step. The monolith's `Cluster_State.shard_snapshot_status` (Init/Success only) is untouched (deleted at M6.6); its name coexists with the new type only through qualification.
- **Invariants**: `doc/invariants.md`, linked from README.md and DESIGN.md. Every `live_set` clause and link, the one-page argument, the assumption table and the guards (`finalize_results_covered` D65/D67, `create_indices_ok`, `restore_starts_safe`). Interleavings are from the decision log; where none exists the entry gives a reason, not a mechanised trace.
- **Sizes**, still over 800 lines: `System_Dropping_Containers` 1168, `System_Shard_Generation_Links` 1006, `System_Chosen_Generations` 965, `Snapshots_In_Progress_Generations` 961, `Restore_Snapshot_Steps` 918, `System_Held_Containers` 909, `System_Copy_Links` 885, `Delete_Snapshots_Contract` 814, `System_Listed_Steps` 808, `Shard_Generation_Preservation` 805.
  `scripts/split_theory.py` cuts at line numbers. Full build 48 s wall (`-o threads=8`), unchanged by the rename.
