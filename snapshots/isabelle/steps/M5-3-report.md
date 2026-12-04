# M5.3 report: restore as a primary component

Done. Commits: `Restore_Snapshot_Contract` dcec735, `_Rely` 247ca36, `_Steps` 00f354c and d005c03, `_Guarantees` 65a7adb, documents 7017dbf; this report follows. No `JAVA_ISSUES.md` entry. The closure imports
only `Contract_Events`, `Boundary_Events`, `Repository_Data_Cleanup` (and `Repository_Data`, `Blob_Container`): no monolith theory, no other component. No existing theory changed (only `ROOT`, `CONVENTIONS.md`, `status.md`, `steps/README.md`).

## Built
- `Restore_Snapshot_Contract`: shared state `restore_shared` (the store only), `restore_run` (snapshot, the data the master resolved, include global state, indices, `restore_run_master`, per-shard `restore_run_shards`, ghost
  `restore_run_named`), `restore_local` (runs keyed by a number), event `Restore_marker_sent restore_marker`. Rules: `restore_start`, `restore_read_snapshot_info`, `_global_metadata`, `_index_metadata`, `restore_start_shards`,
  `restore_read_shard_snapshot`, `restore_read_data_blob`, `restore_finish`; `restore_step`, `restore_initial`, `restore_rely`, `restore_guarantee`, `interpretation restore`.
- `_Rely`: `restore_protects_stable_after_rely`, `restore_guarantee_after_rely`. `_Steps`: one `*_guarantee` lemma per rule (each also says the footprint does not grow), `restore_step_guarantee_and_footprint`, `restore_step_guarantee`.
  `_Guarantees`: the three obligations, `restore_guarantee_holds`, `rs_g1_read_only`, `rs_g2_next_reads_present`, `rs_g2_read_finds_blob`, `rs_g3_read_kinds`, `restore_protects_kind`, `rs_g3_next_read_named`, `rs_g3_named_by_shard_snapshot`,
  `rs_g4_one_restore_per_step`, `rs_g4_run_footprint_included`, `restore_start_adds_one_footprint`, `rs_g5_between_restores`, `rs_g5_unprotected_blob_replaceable`, `rs_g5_metadata_blob_replaceable`.

## The footprint (D14)
`restore_protects local shared`: for each run, the blobs not yet read: the master's (root `snap-` unless read, `meta-` only if the global state is restored and unread, the index metadata blobs of the indices still to read) and for each shard of a requested
index the shard-level `snap-` blob and the stored data blobs it names (`blob_children` of it in the store) until it is read, then the data blobs still outstanding. Minus what was read. Shrinks: a read replaces a run by one with a footprint inside the old one
(`restore_step_guarantee_and_footprint`); a start adds exactly the new run's (`restore_start_adds_one_footprint`, present by the guard). Stable: `restore_protects_stable_after_rely` says it is the **same set** after any step satisfying the rely (it depends on the store
only through the content of unread shard `snap-` blobs, which the second conjunct fixes). It reads the store as well as the local state, because the data blobs of a shard are named by a blob's content.
`restore_next_reads_protected`: each blob the next step may read is in it. Kinds: `restore_protects_kind` (all of kind `restore_read_blob`).

## Rely table (named conjuncts, no proof here)
| Id | Form | Discharged by |
| --- | --- | --- |
| RS-R1 | guard of `restore_start` (`repository_data_at` the generation, `restorable_data`, requested indices indexed) | FN-G1, RP-G6, SIP |
| RS-R2 / SIP-G7 | not a separate conjunct: it is the reason the next row holds (the marker out at start, SIP's `start_restore` refuses a covered snapshot, the delete refuses an in-use one) | SIP-G7 |
| RS-R3 | `rely_restore_protected_present`: every blob of `restore_protects` stays present | DC-G2 through the footprint in the protected set (M5.4), DC-G6, BC-G3 |
| RS-R4 (A9) | `rely_restore_shard_snapshots_unchanged`: an unread shard `snap-` blob keeps its content; one read is one step | BC-G3, no-overwrite of SH, FN, DC |
| RS-R5 | the generation of `restore_start` is a step parameter, fixed to the safe generation by the composition | RP-G8 |

## Modelling decisions
- The request is not a boundary event (contract: no type for it), so `restore_start` chooses snapshot, indices, flag and generation; the marker `Restore_in_use S` goes out in that step, as SIP's `start_restore` requires. `restore_finish` sends `Restore_finish S`.
- A run is one record from start to finish (the monolith had separate master and shard record sets); a shard record is dropped from the finish test when it has `Restore_files {}`. Shard records are created by `restore_start_shards`, so before that every shard of the requested indices counts as unread.
- The monolith's reads are ported as is (one blob per step, indices and data blobs in any order); the shard `snap-` blob is read before its data blobs, the shard generation blob is not read. The ghost `restore_run_named` records what the shard `snap-` blob named, so RS-G3 can say the data blobs read are named by it.
- RS-G5: claimed is presence and one capture per read (`restore_read_iff`), and that the rely lets any unprotected blob, and any non-`snap-` blob of the footprint that stays present, be replaced. That each replacement is a valid capture is left to A9; contents of metadata blobs have no structure.
- RS-G4 is a frame lemma (a step changes one run) and the union definition; the guarantee is for any number of runs. No independence-of-enabling lemma (that would show a rule can fire).
- Easy: RS-G1 (the shared state never changes) and the stability of the footprint (it is the rely restated). Nothing else looked suspiciously easy; the work was the per-rule shrink lemmas.

## Contract text wrong or missing (ids untouched)
- RS says `RestoreInProgress` marks the snapshot from the start. In the Java the marker is added by a cluster-state task after the master has read the root `snap-`, `meta-` and index metadata blobs (`RestoreService.startRestore`, M0 notes item 5), so a delete can race those reads: the restore then fails (`SnapshotMissingException`), nothing is corrupted. The model puts the marker at the start (the brief) and has no failed read, so it does not show the window. Not a safety issue; recorded here, not in `JAVA_ISSUES.md`.
- RS-R3 says "no removal task deletes a blob of the kinds a restore reads while the snapshot is in use": that is false of the kinds (data blobs are shared across snapshots and the delete may remove an unreferenced one) and true of the footprint. The footprint, not the kind, is what the rely must name.
- RS-G2's "S is not deleted while the restore is in progress" is not a hypothesis the component can use (it has no view of deletes): it enters only through RS-R3.

## For M5.4
Every component must give a footprint `X_protects :: local -> shared -> blob set`, shown (a) not to grow under its own steps except where it takes on a new obligation, (b) equal or smaller after any rely step. The restore's is `restore_protects local shared` (it reads the store). To instantiate the removal tails' `protected_blobs`: union of the footprints plus the
blobs the safe data reaches, over a shared state that contains the store; prove for each footprint that a removal list names none of it (DC-G2, the rely conjunct `rely_restore_protected_present`), and `protected_blobs_shrink_on_removal` for the union. Names to reuse: `restore_protects`, `restore_rely`, `restore_guarantee`, `restore.reachable_state`, `rs_g2_read_finds_blob`.
`restore_reads_succeed` at M6: `rs_g2_next_reads_present` plus the data-level `restorable` at the generation of `restore_start` (the guard). Events: `Restore_marker_sent (Restore_in_use S)` joins SIP's `Receive_restore_marker`.

## Build
`cd snapshots/isabelle && python3 -I ../../ZenWithTerms/isabelle-simple/format_isabelle.py *.thy && /Applications/Isabelle2025-2.app/bin/isabelle build -o threads=1 -o timeout=1000 -o quick_and_dirty=false -D .`
final line: `0:01:26 elapsed time, 0:01:23 cpu time, factor 0.97`. No `sorry`.
