# M4.3 report: the finalizer as a primary component

Done. Work commits 8adc52a (cleanup-list type), 5e988fd and 2dd969e (contract, rely), 8e01796 (steps), 9246dc7 (guarantees), 65cbc1b (documents); the report
commit follows. No `JAVA_ISSUES.md` entry. Imports: `Contract_Events`, `Boundary_Events`, `Repository_Data_Cleanup` only. Changed existing files: `ROOT` and
`Boundary_Events.thy` (the type `cleanup_request = Cleanup_list "blob_name set"`, recorded in the FN and DC contracts).

## Built
- `Finalizer_Contract.thy`: positions `Read_existing_data`, `Write_snapshot_metadata`, `Await_publication`, `Report_finalized`, `Emit_cleanup_list`; local state
  `finalize_local = finalize_position option`; `finalize_shared`; events `finalizer_event`; rules `finalize_start`, `finalize_read_existing_data`,
  `finalize_write_metadata_blob`, `finalize_send_write_index_gen`, `finalize_receive_published`, `finalize_report_done`, `finalize_emit_cleanup_list`;
  `finalizer_step`, `finalizer_initial`, `finalizer_rely`, `finalizer_guarantee`, `interpretation finalizer`.
- `Finalizer_Rely.thy`: `finalizer_guarantee_after_rely`. `Finalizer_Steps.thy`: one `*_guarantee` lemma per rule, `finalizer_step_guarantee`, FN-G4
  (`fn_g4_add_snapshot_idempotent`). `Finalizer_Guarantees.thy`: the three obligations, `finalizer_guarantee_holds`, `finalizer_step_store`, `fn_g1_publication`,
  `fn_g2_write_before_reference`, `fn_published_contains_snapshot`, `fn_g5_cleanup_list_unreferenced`, `fn_g5_cleanup_list_fixed`, `fn_g5_emitted_list`.

## Footprint
Local: the finalize in flight (one, SIP-G5). Shared, read and written: the blob store (rules read `index-<expected>` and write metadata blobs; the clauses read
the data's references), the used-UUID ghost, the overwrite ghost. Shared, read only: `finalize_results`, the shard results of each snapshot (copied at start, nothing
else depends on the view). Not in the footprint: the repository metadata register (RP's). The cleanup tail is not FN's.
RP interface: `Root_write_sent (Write_index_gen data expected)` out, `Root_published (Published g)` in. FN does not import RP. It reads the existing data from the
root blob `index-<expected>` (the Java reads a cache), so it never needs RP's reader.

## Rely conjuncts and who discharges them (no proof here: M5.3, M6)
| Conjunct | Contract id | Discharged by |
| --- | --- | --- |
| `rely_finalize_shard_results_stay` (blobs of the shard results and their data blobs stay until the data is built) | FN-R1 | SH-G1 (present when reported), DC-G2, SIP-G3 |
| `rely_finalize_expected_stays` (root `index-<expected>` and the blobs its data reaches stay until the request is sent) | FN-R2 | RP-G5, RP-R4, DC-G2 (safe generation's blobs are skipped) |
| `rely_finalize_references_stay` (metadata blobs written, then every blob the new data reaches, then the new root, stay until the report) | FN-G2's protected set (DC-G2) | DC-G2 (FN's protected set), SIP-G3, SIP-G4 |
| `rely_finalize_metadata_unwritten` (nobody else creates a `meta-`, `snap-` or index `meta-` blob) | FN-R3, FN-R4 | SH-G2 (confinement), RP (root blobs only), DC (removes only), SIP-G5 |
| `rely_finalize_blobs_write_once` (a present blob keeps its content or is removed) | FN-R5 (A9, BC-G3) | BC-G3, no-overwrite guarantees of SH, RP, DC |
| `rely_finalize_fresh` (used UUIDs only grow, a UUID-named blob has a used UUID, no one overwrites) | FN-R3 (A3) | A3 for the supply, no-overwrite guarantees for the ghost |
FN-R2 also appears as the guard of `Root_published`: the generation is above the expected one and above `empty_repo_gen`, and its root blob holds the data sent. That is
RP-G4 and RP-G6 restated (M4.2), not a state conjunct: a rely on the register would have forced FN to read it. Preconditions of `Finalize_start` (guards, as RP-R3 was in RP): the
expected generation is intact (RP-G5), the root `meta-S` and `snap-S` blobs are absent (FN-R3, SIP-G9), the shard results are complete (SH-G1).

## Ported and new
Ported by copying and adapting: `get_repository_data` and `write_metadata_blob` from `Blob_Store_Repository_Finalize`, the clauses of `operation_integrity` (outstanding blobs
absent, the others present, the data of the expected generation), `reachable_stays` and related lemmas from `Root_Protocol_Rely`. New: the rely and its environment proof,
index-metadata deduplication, idempotent `finalize_add_snapshot`, the cleanup-list event and its emission as a step of its own, FN-G1 through `intact` of the published generation.
Not ported: the restore ghosts (`finalize_extends_repository`, `created_snapshot_restorable`, `no_lost_updates`): they are system-layer (M6).

## Modelling decisions
- Deduplication: for each index the choice is free between reusing a blob that some snapshot of the existing data already maps for that index (nothing written) and a fresh
  UUID (blob written). The Java's identifier (`buildUniqueIdentifier`) is not modelled. Left out: the resharded-metadata path (always a fresh blob, covered by the free fresh choice), the
  legacy blob named after the snapshot, `maxSnapshotCount`. The identifier map of the Java lives exactly while a snapshot uses its blob, which is what the model's data records.
- Idempotence: the data-level `add_snapshot` is not changed (existing theory). `finalize_add_snapshot` returns the data unchanged if the snapshot is in it. `finalize_add_snapshot_keeps_snapshots`
  holds in both cases. The case is unreachable: the start guard needs the snapshot's root blobs absent, and the existing data's references are present.
- The cleanup list is computed in `finalize_receive_published` (the commit step) from the local `existing` (not re-read) and carried unchanged through `Report_finalized` and
  `Emit_cleanup_list` (`fn_g5_cleanup_list_fixed`, `fn_g5_cleanup_list_carried`). The Java computes it after `onResponse`, in local computation.
- The existing data is the local value read at start. Sound while FN-R4 holds (see the contract's open question for a stale master, M7).
- FN-G3 (failure leaves orphans) is not modelled: no write fails. `Finalize_failed` is never produced.

## Findings for the contracts (ids untouched)
- FN-G1 says "keeps every snapshot of the data of g": proved for the data the finalize read (`keeps_snapshots existing new_data`). The data of g and the existing data are the same only
  because FN-R2 keeps the expected generation intact.
- FN-G5 says the list is "fixed from the old and new data": `fn_g5_cleanup_list_unreferenced` holds for any store, since the list holds root blobs and shard generation blobs only.
- Which half of `no_lost_updates` and `created_snapshot_restorable` is FN's: the snapshot is in the data published (`fn_published_contains_snapshot`, `fn_g1_publication`, with `keeps_snapshots`).
  RP's is that every later write builds on the safe generation (`rp_g6_commit_built_on_safe`). The restorable statement also needs blobs typed by their names (`content_fits`), a
  system-layer clause.
- Nothing in the theorems looks suspiciously easy except `fn_g4_add_snapshot_idempotent`, which is the definition.

## For the removal component (M5.1)
The input is `Cleanup_list list`. The list holds `Index_generation_blob old` for `old` below the new generation and `Shard_generation_blob` of shards whose generation the new data replaced
(`cleanup_old_metadata_blobs`). It is fixed at the commit and emitted after `Finalize_done`. The tail must not remove the safe generation's root or any blob its data reaches (RP's
`rely_roots_stay`, `rely_safe_data_stays`); `fn_g5_cleanup_list_unreferenced` shows the list never names a blob of the new data, but another operation's in-flight data is DC's to protect.
The rely of FN needs the removal to skip FN's protected set until the report (`rely_finalize_references_stay`).

## Build
`cd snapshots/isabelle && python3 -I ../../ZenWithTerms/isabelle-simple/format_isabelle.py *.thy && /Applications/Isabelle2025-2.app/bin/isabelle build -o threads=1 -o timeout=1000 -o quick_and_dirty=false -D .`
final line: `0:01:10 elapsed time, 0:01:07 cpu time, factor 0.96`. No `sorry`.
