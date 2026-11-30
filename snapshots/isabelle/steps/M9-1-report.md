# M9.1 report: failed and missing shard statuses and the data node's failure event

Status: PLAN (nothing built yet). Updated below as the work proceeds.

## Java read first
- `ShardSnapshotStatus` carries a generation in every state; a FAILED status reported by the data node carries `snapshotStatus.generation()`, the generation the shard snapshot STARTED from (the INIT generation): `SnapshotShardsService.notifyUnsuccessfulSnapshotShard`. It carries no result.
- JAVA-1 settled: the master replaces the entry's INIT by FAILED with that generation; the next queued shard of the same shard is started from `updatedState.generation()` (`tryStartNextTaskAfterSnapshotUpdated`), so a failed shard hands over its start generation. `InFlightShardSnapshotStates` counts only SUCCESS generations, so a later `create` starts from the latest success or the data's generation, never from a failed one.
- Finalize: `buildGenerations` puts `null` for a failed shard (`ShardGenerations.Builder.put(.., status)`: "only track generations for successful shard status values"); the data keeps the shard's old generation. `endSnapshot` lists `shardFailures` for every FAILED/MISSING shard; the snapshot is finalized (state PARTIAL; a non-partial request in which a shard failed ends as a FAILED-state snapshot, still written). The model does not carry `partial`: both write the snapshot, with results for the successful shards only.
- `MISSING` is set by `initShardSnapshotStatus` (primary unassigned) or by `processExternalChanges` for a queued shard whose index was deleted (generation none).

## Statuses (Shard_Snapshot_Status)
`Shard_failed generation` (terminal, carries the generation the shard started from) and `Shard_missing` (terminal, no generation). `completed`: every shard is terminal. `entry_shard_results` is already `None` for anything but `Shard_success`.

## Rules
- Data node (SH-G3): failure steps `fail_read_history`, `fail_write_generation`, `fail_upload_data`, `fail_write_shard_snapshot_blob`: the failing blob write (outcome `Write_failed`, store may or may not hold the blob: BC-G3) ends the record with event `Shard_snapshot_result .. Shard_snapshot_failure`; no generation recorded; blobs written stay as orphans (leaked).
- Master (SIP): `shard_snapshot_failed` (INIT g becomes `Shard_failed g`, then `hand_over_shard` with g), `shard_marked_missing` (a queued shard becomes `Shard_missing`).
- System: `shard_result` carries the failure outcome (the rule is already generic); a `mark_missing` is a SIP-alone step.
- Not done here: the unification of the data node's INIT status with `Shard_Snapshot_Status` (needs an abort constructor, M9.3), reassignment and node identity (M9.2).

## Predicted breakage
`link_snapshot_statuses*`, `link_records_active/_init`, `link_store_typed`, `link_data_wellformed`, held-generation clauses K1 to K3c, `link_history_sound`, `link_shard_chain`, `link_success_blobs`, `entry_settled`, `completed`-dependent finalize guards, `delete_start_guards_implied`.

## Staging
Unguarded full build to map; then WIP branch `m9-1-wip`, one theory per commit; then the fault pass (`failed_shard_not_claimed`), docs, index.
