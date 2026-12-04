# M2.4 report

## What was built
- `Blob_Container`: `delete_blobs_ignoring_if_not_exists` (response `Delete_succeeded`, singleton outcome set, so a fault mode extends it) with lemmas `delete_blobs_frame`, `_absent`, `_absent_unchanged`, `_keeps_content`, `_single`.
- `Repository_Data`: `restore_read_blob` and `cleanup_blob` (kinds), `restore_read_blob_not_cleanup_blob` (the restore read set and the cleanup removal set are disjoint, by kind), `store_keeps_read_blobs` with `restorable_data_keeps_read_blobs`, the list `cleanup_old_metadata_blobs` (`obsolete_root_blobs`: range `max(max(expected-1,0),new-1000)` to `new-1`; `obsolete_shard_generation_blobs`), deletion lemmas (`intact_delete`, `shard_*_blob_ok_delete`).
- `Blob_Store_Repository`: state field `cleanup_in_flight` (set of `Delete_old_metadata_blobs outstanding`, `add_cleanup`); `set_safe_generation` creates the record with the list fixed in that step; rule `delete_old_metadata_blob` deletes one listed blob per step, in any order. It is a `system_step`. The overlap with the next snapshot is by design: the record is separate from `in_flight`.
- New family `Protection_Invariants`: `protected_blobs` (safe root, data of the safe generation, shard records' generation blobs, statuses' generation blobs, data of the finalize in flight), clauses `cleanup_blobs_removable` (listed blobs are of cleanup kind and unprotected) and `cleanup_blobs_superseded` (shard generation UUIDs already used; root generations below the safe one), one preservation lemma per rule, `system_step_preserves_protection_invariant`. Joined into `system_invariant`.
- Restore proofs: `system_step_keeps_read_blobs` (every step, the delete included) replaces the growth fact in the restore-record clauses. The finalized-snapshot clauses treat the delete directly (`delete_old_metadata_blob_frame`: the safe root stays). `system_step_store_extends` now needs `not delete`; the `*_extends` lemmas stay as facts about steps that only write.
- The five theorems have unchanged statements and are re-proved. `blobs_never_overwritten` is untouched (a delete is not a write).

## Why the next snapshot starting early is safe
A new snapshot reads the shard generation the data of the safe generation names (protected: referenced by the safe data) and the safe root (protected), and writes fresh names: the new generation UUID is outside `used_uuids`, and every listed shard generation UUID is inside it (`cleanup_blobs_superseded`). Listed roots are below the safe generation, which only grows. At the finalize's end `set_safe_generation` shows the new list is unreferenced by the new data and the old lists stay unreferenced by it (they were disjoint from the data the finalize wrote).

## Nitpick/Quickcheck record (order actually worked)
1. Clause and rule definitions written and committed first (no proof).
2. Nitpick (cards 1-3, 90 s, `max_potential = 0`) on the one-step preservation of both clauses for each of the 17 old rules and the delete rule, with only the clause as hypothesis: no counterexample (several "trivially holds for the given scopes" warnings). Two controls (dropping `cleanup_blobs_superseded` for `write_shard_generation_blob`, dropping `cleanup_blobs_removable` for `set_safe_generation`) also found no counterexample, so the evidence is weak. Quickcheck not run.
3. Only then the proofs. The clause statements were not changed by the proofs.

## Modelling decisions
- The old data in the cleanup list is read from the blob at the expected generation (`existing_repository_data`), as the Java's local copy is the same immutable value. Carrying it in the protocol record would touch every position.
- The finalize context's obsolete generations (clones, replaced statuses) are empty. No failure path, no retry.
- The first finalize makes an empty list and therefore no record.

## Open questions
No `JAVA_ISSUES.md` entry. JAVA-3 entry extended: no retention window was needed.

## For M3
A snapshot delete must show its list is outside `protected_blobs`, extended with the data blobs and shard `snap-` blobs of snapshots that remain, and the shard generation blobs that concurrent shard snapshots read. `cleanup_blobs_removable` is the pattern; it does not cover data blobs reused by a later snapshot (M2-2 report).

## Smoke test (scratch, not committed)
A 52-step run, three snapshots of one index and shard (S1 16 steps, S2 17, S3 17, then 2 deletes) proved `system.reachable`. S2's finalize creates the record {index-0, old shard generation blob}; S3 starts while it is pending; both blobs are then deleted and S1, S2, S3 are restorable. (Two snapshots cannot show the overlap: the first finalize lists nothing.) S3's list also holds index-0 and index-1 (`obsolete_root_blobs` starts at `expected-1`), overlapping S2's record; deleting an absent blob is a no-op.

## Build
`cd snapshots/isabelle && /Applications/Isabelle2025-2.app/bin/isabelle build -o threads=1 -o timeout=60 -o quick_and_dirty=false -D .`
Final line: Finished Snapshots (0:00:31 elapsed time, 0:00:30 cpu time, factor 0.97). No `sorry`. Over 700 lines: `Protection_Invariants` (about 1800), `Blob_Store_Repository`, `Repository_Data`, `Restore_Finalized_Snapshots`, `Generation_Preservation`, `Integrity_Snapshot_Shard`.
