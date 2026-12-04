# M4.1 report: the shard snapshotter as a primary component

Done. Work commits 79eb241 and dfbd739 (theories), a0f86d5 (docs); the report commit follows. An earlier commit pair (f0e3d1d, 8c25226)
built it as a view of the monolith; the revised brief replaced it, and the view was deleted from the theories.

## Built (imports: `Contract_Events`, `Boundary_Events`, `Repository_Data_Cleanup` only; no monolith theory)
- `Shard_Snapshotter_Contract.thy` (526): `shard_snapshot` (positions `Read_history`, `Write_generation`, `Upload_data`, `Report_result`),
  `shard_records` (local), `shard_shared` (shared: `shared_store`, `shared_markers`, `shared_used_uuids`, `shared_overwritten`), the rules
  `start_shard_snapshot`, `read_shard_generation_blob`, `write_generation_blob`, `upload_data_blob`, `write_shard_snapshot_blob`,
  `report_shard_result`, `shard_snapshotter_step` (event `Shard_snapshot_result` on the report), `shard_initial`, `shard_rely`
  (`rely_history_stays`, `rely_confined`, `rely_markers`, `rely_fresh`), `shard_guarantee`, `interpretation shard_snapshotter`.
- `Shard_Snapshotter_Rely.thy` (318): `shard_guarantee_after_rely`: any step satisfying the rely keeps the guarantee, reachable or not.
- `Shard_Snapshotter_Steps.thy` (530), `_Writes.thy` (393): `guarantee_after_record_step` (generic), one `*_guarantee` lemma per rule.
- `Shard_Snapshotter_Guarantees.thy` (340): `shard_guarantee_holds`, `sh_g1_success_blobs`, `shard_result_accepted` (item 7),
  `in_flight_history_present`, `sh_g2_confinement`, `sh_g4_independence`.

## Footprint (the interface)
Local: the data node's records, one per (index, shard). Shared, read: the blob store (one named blob, `index-<previous>`, by the rules; the
clauses read the data blobs), the `INIT` markers, the UUID ghost. Shared, written: the blob store (one blob per step, in the shard's own
container), the UUID ghost, the overwrite ghost, and the marker set (the report answers the marker of its shard). Nothing else.
Differences from the contract's Owns and Events: the contract says SH owns nothing shared but its blobs; the model adds two ghosts (a proof aid
for A3 and for "no overwrite") and reads and answers markers. `INIT` is an environment step (the master adds the marker, a rely step), not a
labelled event, because the framework labels local steps only. Abort and node-removal pause are not modelled.

## Rely conditions and who discharges them (a table, no proof here: M5.3 and M6)
| Rely conjunct | Contract id | Discharged by |
| --- | --- | --- |
| `rely_history_stays` (blobs a record relies on are not removed until the report) | SH-R1 | DC-G2 (a removal skips protected blobs, which must include the relied set), SIP-G3 (no delete runs while a shard snapshot runs), FN (finalizer removes nothing) |
| `rely_confined` (no write inside a shard container, removals only) | SH-R3 (blobs), SH-G2/G4 | FN (writes only root and index-metadata blobs), RP (root blobs), DC (removes only), RS (reads only) |
| `rely_markers` (a): a new marker names a shard with no `snap-` blob of that snapshot | SH-R3 | SIP-G9 (fresh id), FN-R3 (ids not reused across sessions) |
| `rely_markers` (b): the marker of a recorded shard stays until the report | SH-R2 | SIP-G1, SIP-G2, SIP-R1 (a result only for a shard still `INIT`) |
| `rely_markers` (c): a marker's previous generation blob is intact | SH-R1, SIP-G2 hand-over | FN-G1 and RP (the safe generation's data is intact), DC-G2 (its blobs are protected) |
| `rely_fresh` (used UUIDs only grow; no overwrite by others) | SH-R5 (A3), SH-G2 | A3 for the supply; BC create-if-absent and FN no-overwrite for the ghost |
SH-R4 (atomic reads, A9) is the blob container's `read_blob` being one step. Assumed, not a conjunct.

## What was ported
The clauses are the monolith's restated over the component: `shard_position_integrity` (as `shard_position_ok`), `shard_record_own_shard`,
the `INIT` generation clause of `in_progress_integrity`, `uuids_used` for shard containers, the snapshot-blob ownership clause of
`snapshot_blobs_owned`. The proofs were adapted by copying from `Integrity_Snapshot_Shard` and `Integrity_Data_Node_*`, then restated
without the global state. Not ported: `shard_generation_invariant` (the generation blob lists every recorded shard snapshot of the data):
it relates SH's blob to the repository data, so it belongs to the finalizer and root-protocol components. Size: 2107 lines for one
component, against roughly 1300 lines of the monolith's shard-specific preservation proofs; the extra is the rely, its preservation lemmas
and the generic step lemma. Effort: about 35 single-theory checks and 5 full builds. Hardest: the mixed clause `pending_snapshot_blobs_owned`
(no overwrite of `snap-S`), and `report_shard_result_guarantee` (other records keep their marker).

## Findings and open questions
- Item 7 needs one fact beyond the guarantees: the report writes no blob. `shard_result_accepted` uses it. SH-G2 should say so.
- SH-G1 "lists the history of g plus S's entry" is not expressible: the record does not keep the history of g after the write. Proved:
  the entry for S's name is exactly S's files and equals the `snap-` blob's files. The history half stays with the finalizer's contract.
- Modelling choice: the report removes the marker (the monolith's `Shard_init` to `Shard_success`). SIP's side must show the same transition.
- Framework: fitted without change. Proposals: events in (markers) as labelled environment steps (a sum event type); the obligations'
  `reachable_state` premise was never used here and could be dropped; the generic `guarantee_after_record_step` pattern could live in a
  library locale for "one keyed record changes" subsystems. No `JAVA_ISSUES.md` entry.

## Recipe for the next components (RP, FN, DC, RS)
1. Write the footprint first: local records, shared fields (blob store, what else), and ghosts, as one record. Imports are data-level only.
2. Positions as a datatype, one rule per effect on a shared object, each rule an explicit relation on (local, shared, local', shared').
3. Rely as named conjuncts (`rely_*`), each citing its contract id and the component that discharges it, indexed by the local records.
4. Guarantee as named clauses; mark each local, shared, or mixed. Define one generic lemma for "one record changes, store extends"
   and prove each rule by supplying its premises; keep the clause of a moved record in a `*_sound` predicate.
5. Prove the environment obligation first (it fixes what the rely must say), then the rules. Use `shard_rely` shape: protect what a
   record relies on, forbid writes in its containers, allow removals only.
6. Name theories Contract, Rely, Steps, Writes, Guarantees; split at about 700 lines. Avoid the keyword `record` as a variable.

## Build
`cd snapshots/isabelle && python3 -I ../../ZenWithTerms/isabelle-simple/format_isabelle.py *.thy && /Applications/Isabelle2025-2.app/bin/isabelle build -o threads=1 -o timeout=100 -o quick_and_dirty=false -D .`
final line: `0:01:08 elapsed time, 0:01:05 cpu time, factor 0.96`. No `sorry`. (CLAUDE.md gives `timeout=60`, the session now needs about 65 s.)
