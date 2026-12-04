# M1.4 report

## Built
- `Repository_Data.thy`: `restorable_data store repository_data snapshot` (snapshot in the data, its direct
  references present, each shard's `snap-` blob ok with its stored data blobs), `restorable store generation
  snapshot`, `intact_restorable` (an intact generation with typed blobs makes every snapshot in it restorable),
  `restorable_data_extends`. The shard generation blob is not required.
- `Blob_Store_Repository.thy`: records `restore_snapshot` (`Get_snapshot_info`, `Get_global_metadata`,
  `Get_index_metadata`) and `restore_shard` (`Load_shard_snapshot`, `Restore_files`); state fields
  `restore_snapshots_in_flight`, `restore_shards_in_flight` (sets, so any number of restores), ghost
  `delete_started` (no rule sets it). Rules `read_snapshot_info`, `read_global_metadata`, `read_index_metadata`,
  `read_shard_snapshot`, `read_data_blob`.
- `Restore_Service.thy` (new): `start_restore` (reads the safe generation's data, picks the snapshot, a requested
  index set and the `include_global_state` choice), `start_restore_shards` (after the last index metadata read,
  the master's record is replaced by one record per shard).
- `System.thy`: `restore_step`, `restore_step_fields` (a restore changes only the two restore sets).
- `Restore_Invariants.thy` (new, in `ROOT` and CONVENTIONS.md section 2): `restore_snapshot_integrity`,
  `restore_shard_integrity`, `finalized_in_repository`, `finalize_extends_repository` (conjunction
  `restore_invariant`), `system_step_store_extends`, one preservation lemma per rule,
  `system_step_preserves_restore_invariant`. `System_Invariant.thy` includes it.
- `Safety.thy`: `created_snapshot_restorable`, `restore_reads_succeed`; the M1.2/M1.3 theorems still hold.

## What M1 now proves

`repository_never_corrupted`, `index_blobs_write_once`, `blobs_never_overwritten`, `created_snapshot_restorable`
and `restore_reads_succeed` (the blob the next step of any restore reads is present). All are about blobs, not
about a restore succeeding.

## Vacuous at this size

`delete_started` is always empty, so its premise is never used. A read of an absent blob has no step, and
nothing removes blobs, so `restore_reads_succeed` is weak until deletes and faults exist.

## Decisions
- Restore records live in `Blob_Store_Repository` (the Java reads are `BlobStoreRepository` methods) and the
  start rules in `Restore_Service`.
- Restore records are sets (equal records are indistinguishable). Index metadata and data blob reads are in any
  order. Every stored data file is read (the local diff against the target is not modelled).
- The key new fact is `finalized_in_repository`, proved with `finalize_extends_repository`: the data a finalize
  writes holds its snapshot and all snapshots of the expected generation, and a claimed generation is not
  `empty_repo_gen`. This is an early form of `no_lost_updates`.

## Open questions
None for the Java. No `JAVA_ISSUES.md` entries. Nitpick was run on one preservation goal (`read_data_blob`) in a
scratch session and finished in 2 seconds with its output not captured; no other Nitpick or Quickcheck run. No
reachability witness that a restore can finish was built (as in M1.3).

## For M2 to generalise
- one index and shard: the restore records already take several, but `start_snapshot` and finalize create one;
- one snapshot in progress at a time: `finalized_in_repository` must become a statement about every generation
  that contains the snapshot (`no_lost_updates`);
- dedup: `Restore_files` reads a shard `snap-` blob's own files, which may then name older data blobs;
- `restore_shard_integrity` relies on the store only growing (`system_step_store_extends`): M3 needs a protection clause;
- a read of a missing blob has no step: add the failure outcome with the faults.

## Build
`isabelle build -o threads=1 -o timeout=60 -o quick_and_dirty=false -D .` (in `snapshots/isabelle`):
`Finished Snapshots (0:00:20 elapsed time, 0:00:20 cpu time, factor 1.00)`.
