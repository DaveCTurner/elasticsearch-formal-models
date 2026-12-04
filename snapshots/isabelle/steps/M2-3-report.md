# M2.3 report

## What changed
- State: `shard_in_flight` (`Blob_Store_Repository`) is now a map `index_id x shard_id => snapshot_shard option`, one record per
  shard of the snapshot in progress, with no wrapper for the old single record. Every shard rule (`start_snapshot_shard`,
  `read_shard_generation`, `write_shard_generation_blob`, `write_data_blob`, `write_shard_snapshot_blob`,
  `report_shard_generation`) reads and updates the record at its own key `(index, shard)`; the report removes it.
  `start_snapshot_shard` starts any shard whose status is `Shard_init` and that has no record, so shards run in any interleaving.
- `Snapshots_Service.start_snapshot` chooses any finite set of `(index, shard)` keys. `initial_shard_statuses` gives each a
  `Shard_init` built from the generation the data records for that shard or `_new`, so one snapshot mixes shards with and
  without history. `repository_data`, `add_snapshot`, `start_finalize_snapshot` (`all_shards_succeeded`), the finalize and the
  restore rules were already per (index, shard) and are unchanged. Restore ranges over the snapshot's own shards
  (`restorable_data`, `start_restore_shards`) and over any requested subset of its indices (`start_restore`).
- Own-shard clause: `shard_record_own_shard key operation` (`Integrity_Invariants`): every blob a record names
  (`shard_record_blobs`: its `snap-` blob, its new generation blob, its outstanding data blobs) satisfies
  `blob_shard blob = Some key` (`blob_shard` in `Repository_Data` is the container of a blob name). It is part of
  `shard_snapshot_integrity_at state key operation`, so it is in the invariant and each rule's preservation lemma proves it.
- Frame lemmas, in one place (`Integrity_Snapshot_Shard`): `shard_position_integrity_extends`,
  `shard_snapshot_integrity_at_extends`, `shard_snapshot_integrity_other_key`, `shard_snapshot_integrity_write_at`,
  `integrity_invariant_shard_record_step`; for the writes `integrity_invariant_data_node_write` (`Integrity_Data_Node_Writes`).
  The preservation lemmas of the shard rules are the M2.2 ones plus a call to these for the other keys.
  `System.shard_step_frame` states the frame for the six shard rules: a step changes the record at one key, blobs with
  `blob_shard = Some key`, that shard's status, and nothing else (other records, statuses, master record, `finalized`, metadata).
  `Repository_Data.blob_children_own_shard`: a shard blob names data blobs of its own shard only, so a reused file stays in the container.
- New lemmas: `operation_integrity_all_shards_complete` (a finalize in flight has every shard `Shard_success` with its `snap-`
  blob complete), `add_snapshot_records_all_shards`, `add_snapshot_shard_generation`, `add_snapshot_other_shard_generation`.
- The five theorems keep their statements and are re-proved by the build. `Integrity_Data_Node_Report` is a new theory (the
  report lemma moved out of `Integrity_Data_Node_Writes`, 842 lines); CONVENTIONS.md and `ROOT` list it. `TRACEABILITY.md` updated.

## Modelling decisions
- The shard set of a snapshot is any finite set of keys (empty allowed); a snapshot of no shard finalizes. Java thread-pool limits on concurrent shard snapshots are not modelled.
- Still one snapshot in progress, so `in_progress_integrity` keeps its "at most one snapshot" conjunct; the M2.2 note that it must be generalised is for concurrent snapshots (not in scope). A finalize needs no record left: `set_safe_generation`'s proof shows every key's record is gone because all statuses are success.

## Nitpick/Quickcheck record (scratch session, not committed; 60 s, cards 1-3)
Ordering lapse: for the clauses changed with the type change (`shard_snapshot_integrity` with `shard_record_own_shard`, `uuids_used`,
`snapshot_blobs_owned`) and the changed rule `start_snapshot` the proofs were done first and the checks run afterwards. No later clause was added.
| Goal | Result |
| --- | --- |
| `shard_snapshot_integrity` preserved by `write_data_blob`, `write_shard_generation_blob`, `start_snapshot_shard`, `report_shard_generation`; Nitpick (`max_potential = 0`) and Quickcheck (narrowing) | no counterexample |
| `in_progress_integrity` preserved by `start_snapshot` (several shards) | no counterexample |
| `snapshot_blobs_owned` after `write_shard_snapshot_blob`; `uuids_used` after `start_snapshot_shard` | no counterexample |
| control: the clause without the own-shard conjunct, preserved by `write_data_blob` | "potential" counterexample (so Nitpick runs); small cardinalities, weak evidence |

## Open questions
None for the Java, no `JAVA_ISSUES.md` entry.
## Smoke test (scratch, not committed)
A 26-step run to `snap in finalized`, `in_flight = None`, no shard record left and a `snap-` blob for each of three shards of two
indices (`(i1,0)`, `(i1,1)`, `(i2,0)`, with `i1 /= i2`), proved `system.reachable`. Interleaving: `(i1,0)` and `(i2,0)` start before
either writes; `(i1,1)` starts after `(i1,0)` wrote its generation blob; `(i2,0)` reports before `(i1,0)` and `(i1,1)` upload or report.
`(i1,0)` has one stored file; every rule on the path fires, with four metadata writes.

## For M2.4 (cleanup)
- `shard_in_flight` is a map; after a finalize it is empty (no record survives `set_safe_generation`), and only one snapshot runs at a time, so cleanup after a finalize sees no record. A cleanup concurrent with shard snapshots must use `shard_step_frame` and `blob_shard`: a record at key `k` may write only blobs with `blob_shard = Some k`, and its outstanding data blobs are `Data_blob index shard ` outstanding` (`shard_record_blobs`).
- A shard's container is `blob_shard`; `blob_children_own_shard` shows references never leave it.
- `shard_snapshot_integrity_at_extends` takes only growing stores; a delete needs a variant for removals.

## Build
`cd snapshots/isabelle && /Applications/Isabelle2025-2.app/bin/isabelle build -o threads=1 -o timeout=60 -o quick_and_dirty=false -D .`
Final line: `Finished Snapshots (0:00:23 elapsed time, 0:00:23 cpu time, factor 1.00)`. No `sorry`.
Over 700 lines: `Blob_Store_Repository` 915 and `Repository_Data` 885 (over before), `Restore_Finalized_Snapshots` 794, `Generation_Preservation` 793, `Integrity_Snapshot_Shard` 775.
