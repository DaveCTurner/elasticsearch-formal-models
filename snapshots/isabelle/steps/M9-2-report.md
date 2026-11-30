# M9.2 report: the missing shard, node failure, zombie data nodes (PLAN, then status)

STATUS: IN PROGRESS on branch `m9-2-wip` (red allowed; the main branch is green).

## Java read first (what decides the model; commit pinned in README)
- Update check (`SnapshotsService.applyShardSnapshotUpdate`, ~line 1759): an update is dropped if the entry's status for the shard is already completed (`existing.state().completed()`: "data nodes resend after a disconnect") and applied otherwise. It does NOT compare `nodeId`. The shard status snapshot id is part of the update (`ShardSnapshotUpdate.snapshot`), so a report from an old node for an older snapshot never reaches another snapshot's status.
- Node left (`processWaitingShardsAndRemovedNodes`, `SnapshotsServiceUtils` ~495): a non-completed shard whose node is gone becomes FAILED ("node left the cluster during snapshot") with the status's generation; a QUEUED shard that waited on a failed one copies the failure (`knownFailures`); a QUEUED shard whose index routing is gone becomes MISSING (~line 421) (a shard unassigned at creation: `initShardSnapshotStatus`, MISSING).
- JAVA-2 verdict: a late success from a replaced node is rejected exactly when the master already failed the shard (status completed). The one trace the check does not stop is PAUSED_FOR_NODE_REMOVAL resumed on a second node (same entry, status INIT again): not modelled (no PAUSED), so no model trace. Not a new issue for the modelled rules; stays a candidate for M9.3 (shutdown).

## Plan and decisions
1. Node identity. NOT added to `Shard_init`/`Init_shard_snapshot_status` (a ripple of ~250 pattern uses). The model's status never leaves a terminal status within an entry, so the Java's `completed()` check is the whole of SIP-G6: a report is applied only if the status is `Shard_init` and a report for a failed shard is a stutter. The assignment of a shard to a node is the data node picking the published status up (the record is the node's); `node_left` abandons the record. Reverse: add the node field when PAUSED/resume is modelled.
2. `mark_shard_missing` (`sip_step`): a queued shard becomes `Shard_missing` (index deleted while queued, or no primary at creation). Case analyses over `sip_step` gain a case (wip/dup.py approach).
3. `abandon_shard_snapshot` (node left, SH side, a fifth sub-rule of `fail_shard_snapshot`): the record of (index, shard) at any position (or none, for a published status not yet picked up) ends, the published status is answered away, the store is unchanged; the master side is the M9.1 `update_shard_snapshot_failed` (reason node-left). The record's blobs stay as orphans (footprint dropped, as for the M9.1 failure).
4. Zombie data node: the abandoned snapshot's key joins the ghost `system_zombies`; rule `zombie_write` writes ONE blob under a fresh name (uuid not chosen before: data blob, generation blob) or the derived `snap-<snapshot>` of a snapshot in `system_zombies` (never reported, so no one reads them); `zombie_end` drops the key (its late report: rejected, a stutter). Writes into dropped containers are not modelled (assumption in the form of A17: names fresh, nothing reads them).
5. Predicted breakage: every `system_step.cases` proof gains `node_left` (as the failure) plus `zombie_write`/`zombie_end`; `system_step_store`, `system_step_writer`, `new_blob_written` (writer sets), the obligations that mention the shard's rely, `link_store_typed`, `live_containers`/`live_minted`, `store_new_blob`, K clauses (a zombie's generation blob is never held), `live_fresh_snapshots`.
6. Staging: (A) `mark_shard_missing` and repair; (B) abandon/node-left; (C) zombie rules; (D) fault pass; (E) docs. Commit after each repaired theory.

## Status
Nothing built yet.
