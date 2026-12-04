# M2.1 report

## What changed

The M1 rules were already written for a repository that holds snapshots (`read_shard_generation`,
`write_shard_generation_blob` writing history plus new files, `add_snapshot` keeping earlier shard data), so
two snapshots in sequence needed little new machinery. The work is the freshness fact and the generalised clause.

- `Snapshots_Service.start_snapshot`: also requires the new id not to be in the data of the safe generation, and
  documents how the shard generation reaches the data node (`ShardSnapshotStatus`, `_new` or the recorded one).
- `Repository_Data`: `keeps_snapshots old new` (each earlier snapshot is in `new` with the same
  `snapshot_shards` and `snapshot_references`), `keeps_snapshots_snapshots`, `add_snapshot_keeps_snapshots`
  (needs the id absent from `old`), `restorable_data_keeps_snapshots`.
- `Restore_Invariants`: new clause `in_progress_not_in_repository` (a snapshot in progress is not in the data of
  the safe generation), appended to `restore_invariant`. `protocol_extends_data` now says the data being
  written satisfies `keeps_snapshots` against the data at the expected generation (it said plain inclusion).
- `Restore_Finalized_Snapshots`: preservation of the new clause (`system_step_preserves_in_progress_not_in_repository`,
  helpers `system_step_in_progress_domain`, `in_progress_not_in_repository_extends`); `start_write_index_gen`
  preservation of `finalize_extends_repository` now needs `generation_invariant` and the new clause.
  New lemmas `finalize_data_keeps_finalized_restorable` (every finalized snapshot is `restorable_data` in the data
  a later finalize is writing, against the current store) and `set_safe_generation_keeps_finalized_restorable`
  (after the safe generation moves, every finalized snapshot is `restorable` there). Both are about the invariant.

## Checked, not changed

- The previous shard generation read always succeeds: `shard_snapshot_integrity_at` (position
  `Read_shard_generation`: `shard_generation_blob_ok`) and `in_progress_integrity` (a `Shard_init (Shard_generation _)`
  status names a complete blob) already prove it, and `read_shard_generation` has no step for an absent blob.
- `reachable_blobs` is `referenced_blobs` plus children. `shard_generation_blobs` takes only the latest generation per
  shard, `snapshot_references` covers every snapshot's own `snap-`, `meta-` and shard `snap-` blobs, and the data
  blobs come from the closure. This is right for two snapshots. `intact` and `restorable` unchanged.
- `used_uuids`, `finalized`, the shard status and the cluster-state tasks do not assume a single snapshot ever
  exists; `in_progress_integrity` keeps one snapshot in progress at a time.
- Nitpick/Quickcheck was not run on the new clause before proving it (the proof went through directly), so COMMON.md's
  Nitpick-first rule is not met for `in_progress_not_in_repository` and `keeps_snapshots`.

## Open questions

None for the Java; no `JAVA_ISSUES.md` entries. Old shard generation blobs and roots stay in the store.

## For M2.2 (deduplication)

- `write_shard_generation_blob` writes `history ∪ files`; with deduplication `files` is no longer all new, and
  `write_shard_snapshot_blob` must list the snapshot's files including reused ones. The `Write_data_blobs`
  clause (`files ⊆ listed`) and `restorable_data` (the shard `snap-` blob's stored data blobs present) need the reused
  blobs to be present, which the history read gives.
- `keeps_snapshots` and `in_progress_not_in_repository` are independent of deduplication.

## Smoke test (scratch session, not committed)

A scratch session (not committed) proves `reachable state` with `finalized state = {snap1, snap2}` for any two distinct
snapshot ids: an explicit 34-step run. Snapshot one (17 steps, `_new` generation, one stored file) and snapshot two
(18 steps), whose `start_snapshot` hands over the generation recorded in the data, whose `read_shard_generation` reads
the first generation blob, and whose generation blob lists both snapshots' files. Final safe generation 1, root blobs
`index-0` and `index-1`, both in the store. Every rule on the snapshot path fires.

## Build

`cd snapshots/isabelle && /Applications/Isabelle2025-2.app/bin/isabelle build -o threads=1 -o timeout=60 -o quick_and_dirty=false -D .`
Final line: `Finished Snapshots (0:00:20 elapsed time, 0:00:20 cpu time, factor 1.00)`. No `sorry`.
