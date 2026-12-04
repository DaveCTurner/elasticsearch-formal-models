# M1.3 report

## Built

- `Identifiers.thy`: `shard_generation = New_shard_generation | Shard_generation uuid`.
- `Cluster_State.thy`: `shard_snapshot_status` (`Shard_init`, `Shard_success`), `shard_statuses`, tasks
  `create_snapshot_task`, `report_shard_success_task`, `complete_snapshot_task`, `success_generations`,
  `all_shards_succeeded`.
- `Repository_Data.thy`: `blob_name` (root, `snap-`/`meta-`, index meta, shard generation, shard snapshot, data
  blobs), `data_file` (stored or virtual), `blob_content`, `repository_data` with `snapshots`, `snapshot_shards`,
  `shard_generations`, `index_meta_data_generations`. `blob_children`, `snapshot_blobs`, `reachable_blobs store rd`
  (takes the store), `repository_data_at`, `intact`, pure `add_snapshot`, `store_extends` with the lemmas that
  `reachable_blobs` and `intact` survive it. Sanity: `not_intact_missing_data_blob`,
  `not_intact_missing_shard_generation_blob`.
- `Blob_Store_Repository.thy`: records `snapshot_shard` (positions `Read_shard_generation`,
  `Write_shard_generation_blob`, `Write_data_blobs` with an outstanding set, `Report_shard_generation`) and
  `finalize_snapshot` (`Get_repository_data`, `Write_metadata_blobs` with an outstanding set, `Write_index_gen`).
  Rules: `read_shard_generation`, `write_shard_generation_blob`, `write_data_blob`, `write_shard_snapshot_blob`,
  `get_repository_data`, `write_metadata_blob`, `start_write_index_gen`, and the M1.2 protocol rules.
- `Snapshots_Service.thy`: `start_snapshot`, `start_finalize_snapshot`. `Snapshot_Shards_Service.thy`:
  `start_snapshot_shard`, `report_shard_generation`.
- `Generation_Invariants.thy`: `operation_generations` extended, new `uuids_used`, `finalize_writes_confined`.
- `Integrity_Invariants.thy`: `operation_integrity` (per finalize position), `shard_snapshot_integrity` (per
  position), `in_progress_integrity`, `blobs_typed`, `snapshot_blobs_owned`, `no_blob_overwrite`, each with one
  preservation lemma per rule, assembled in `system_step_preserves_integrity_invariant`.
- `Safety.thy`: `repository_never_corrupted`, `index_blobs_write_once` re-proved; new `blobs_never_overwritten`.

## Decisions

- State `repository_state`: store, metadata, `snapshots_in_progress :: snapshot_id => shard_statuses option`,
  `shard_in_flight` (data node), `in_flight :: finalize_snapshot option` (master), ghosts `finalized :: snapshot_id set`,
  `index_blob_written_twice`, `blob_overwritten`, `used_uuids`. The UUID ghost is global because both actors draw
  from one supply. Names derived from a snapshot are protected by clauses over `finalized`/progress, not a ghost.
- Finalize and `write_index_gen`: the protocol positions are a field (`Write_index_gen snapshot protocol`), because
  every operation will call `writeIndexGen` and the final-step state filter needs the snapshot. The start rule's
  precondition was removed: the finalize invariant (outstanding metadata written, existing data intact, shards
  reported complete) proves `reachable_blobs ... <= present_blobs` via `reachable_blobs_add_snapshot`.
- `start_snapshot` reads the safe generation's data in the same step as the cluster-state task (Java reads first and the
  task checks the generation); the data node and master get one operation each.
- Data node: the new shard generation blob is written first, then outstanding data blobs (one per step), then the
  `snap-` blob once none are left (no empty local step). First snapshot starts without a read.
- `repository_data` records the shards each snapshot covers (`snapshot_shards`); the Java derives them from index
  metadata. `index_meta_data_generations` maps snapshot and index straight to the blob UUID (no identifier).
- Contents are abstract except shard generation and shard snapshot blobs (data file sets), so write-once of abstract
  blobs is checked by `blob_overwritten` (a write found its target present), not by content difference.

## Not modelled

`maxSnapshotCount`, post-finalize cleanup, missing-snapshot-details reads, multi-shard/index snapshots, deduplicated
data blobs and index metadata (finalize always writes a fresh index metadata blob, but `repository_data` can share
one), `addSnapshot` idempotency (the snapshot id is fresh), failure of any effect (a read that misses its blob has no
step), re-basing of other operations (place marked in `set_safe_generation`), `finite used_uuids`, Java's recovery
path for a missing shard generation blob.

## Open questions

None for the Java. No `JAVA_ISSUES.md` entries. Note the master reads the existing data from a blob read, where the
Java normally uses a cached copy (stronger freshness in the model).

## For the next step

`restorable` can be defined from `repository_data_at`, `snapshot_shards`, `index_meta_data_generations`,
`shard_snapshot_blob_ok` (shard `snap-` blob present with its stored data blobs present), `snapshot_metadata_blobs` and
`snapshot_blobs`. `finalized` is a snapshot set. A finalized snapshot's blobs are covered by `intact` of the safe
generation (snapshots stay in `repository_data`). Do not use `generation`, `blob_store`, `snapshots`,
`shard_generations` as variable names. Nitpick-style `case` over options is poorly handled by `auto`; the clauses use
`ALL op. record = Some op --> ...` instead.

## Smoke test

Nitpick on `reachable state ==> finalized state = {}` returned no counterexample (it cannot unroll the 16 steps).
Instead an explicit 16-step run (start, shard snapshot with no data files, report, finalize through
`set_safe_generation`) to a state with `finalized ~= {}` was proved in a scratch session (not committed), so the rules
can fire.

## Build

`isabelle build -o threads=1 -o timeout=60 -o quick_and_dirty=false -D .` (in `snapshots/isabelle`):
`Finished Snapshots (0:00:13 elapsed time, 0:00:13 cpu time, factor 0.99)`.
