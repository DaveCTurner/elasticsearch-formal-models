# Traceability

One row per model rule → Java method (pinned commit), atomicity reason,
abstraction, and any name deviation. Extended every milestone that adds rules.

Elasticsearch pin: `63c8c5e8a0cca33bcdb3b60e6a422e8783327666`.
Paths under `server/src/main/java/org/elasticsearch/`. Inventory detail:
[steps/M0-java-notes.md](steps/M0-java-notes.md).

| Rule / definition | Java | Atomicity | Abstraction | Name notes |
| --- | --- | --- | --- | --- |
| `doc_id_locks_disjoint` / `holds_doc_id_lock` / A5 | Engine uid lock / `InternalEngine` same-id serialize | Lock hold | System acquire/release + locked `primary_write` (M27) | `Doc_Id_Lock` / `System` |
| `cluster_state_rmw` / fail/throw | Shard routing / primary-term RMW consumers (`TransportReplicationAction`) | Register success or no-op | Linearizable RMW; no consensus | `Cluster_State` |
| `lucene_refresh` / `lucene_flush` / `lucene_disk_copy` | `InternalEngine` refresh/flush; store directory copy in recovery | Per op | Flush/refresh/disk-copy only; no segments | `Lucene` |
| `lcp_generate_seq_no` / mark processed/persisted / `lcp_has_processed` | `LocalCheckpointTracker.generateSeqNo` / `markSeqNoAsProcessed` / `hasProcessed` | After OCC accept | Pending set ≈ processed bitset; contiguous prefix advance (M52) | `Local_Checkpoint_Tracker` |
| `lvm_put_index` / `lvm_put_delete` / get | `LiveVersionMap` put/get under engine lock | Under uid lock | ≤1 live/uid; unsafe/safe | `Live_Version_Map` |
| `translog_append` / sync / location order | `Translog.add` / sync; `IndexShard.syncAfterWrite` | Append then location | Location = (gen, offset) | `Translog` |
| `engine_refresh_external` / INTERNAL scope | `Engine.SearcherScope` EXTERNAL/INTERNAL; `InternalEngine` refresh | Refresh advances gens | Façade over Lucene | `Engine_Searcher` |
| `plan_as_primary` / `primary_write_step` | `planIndexingAsPrimary` / `planDeletionAsPrimary` (`InternalEngine` ~2067+) | OCC before seqno | Reject unchanged | `Primary_Write` |
| `primary_if_seq_ok` rejects not-found/deleted | `InternalEngine` ~2125–2135 / ~2630–2639 (`ifSeqNo` + `currentNotFoundOrDeleted`) | OCC before seqno | No resurrect via tombstone match (M74 / FIDELITY_GAPS B1) | `Primary_Write` / `Safety` |
| `apply_primary_accept` Lucene+translog+MSU | `InternalEngine.index` ~1388–1451 | Under uid lock | Write spine (M75 / A5/B3); maybePut still B2 | `Primary_Write` / `System` |
| `replica_apply_step` / skip / stale / apply | `plan*AsNonPrimary`; `hasBeenProcessedBefore` (~4111) | Skip if processed | No ifSeqNo (A6) | `Replica_Apply` |
| `plan_indexing_as_non_primary` / OpVsLucene / MSU | `planIndexingAsNonPrimary` (~2172–2208); `OpVsLuceneDocStatus` | MSU ≤ LCP ⇒ append-only | Lucene load via LVM | `Replica_Apply` |
| `rt_global_checkpoint` / `pendingInSync` | `ReplicationTracker` GCP / in-sync / pending | Tracker update | GCP ≤ min in-sync | `Replication_Tracker` |
| `replication_may_ack` / `rop_copies` | `ReplicationOperation.execute` / `handlePrimaryResult` (`:111-250`) | Primary applied, not failed, no copy pending (M93) | One state per sampled copy; no success count | `Replication_Operation` |
| `realtime_get` / version-map hit | `InternalEngine.get` / `getFromTranslog`; `TransportGetAction` | Under lock | No EXTERNAL required | `Realtime_Get` |
| `post_write_refresh` / WAIT_UNTIL / IMMEDIATE | `PostWriteRefresh`; `RefreshListeners`; `WriteRequest.RefreshPolicy` | Policy case | Inert until post-recovery | `Refresh_Listeners` |
| `bump_primary_term` / `fill_seq_no_gaps` / gap NoOp / sync done | Primary term via CS; `InternalEngine.fillSeqNoGaps` (~607) | Phase machine | Gap NoOps + persist M28 | `Primary_Promotion` / `System` |
| `start_primary_replica_sync` / send / ack / complete | `PrimaryReplicaSyncer.resync` / `SnapshotSender` | Batch send + response | Seqno stream; no byte chunks / trimmedAbove | `Primary_Promotion` / `System` |
| `recovery_prepare_files` / send / ack / complete | `RecoverySourceHandler` phase1 / `sendFiles` / `RecoveryFileChunkRequest` | Peer RPC + disk-copy | File ids abstract; no segment bytes (M30) | `Recovery` / `System` |
| `recovery_prepare_translog` / index op / finalize / post | `prepareTargetForTranslog` / `indexTranslogOperations` / `finalizeRecovery` / `postRecovery` | Replica apply on target | Trim/GCP abstract (M31) | `Recovery` / `System` |
| `relocation_block` / drain / refresh / start/complete handoff | `IndexShard.relocated`; `ReplicationTracker.start/completeRelocationHandoff` | Block+drain+context | In-flight count; context payload abstract (M32) | `Relocation` / `System` |
| `system_guarantee_holds` / listeners after recovery | Composition of above | Record fields | LTS skeleton M26; Doc_Id_Lock steps M27 | `System` |
| `sys_acquire_doc_lock` / `sys_primary_write_locked` | `InternalEngine` uid lock around index/delete | Held id set | One global held set; no timed wait | `System` |
| `seqno_occ_correct` (T3 step) | `planIndexingAsPrimaryWithVersion` on `resolveDocVersion` | Primary write step over version map, else Lucene doc values (M92) | One step; the reachable form is below | `Safety` |
| `acked_realtime_get_visible_on_reachable` (T2) | `InternalEngine.get` realtime path + ack | Write receipts, `sys_ack_write`, reachable invariant `system_write_receipts_ok` (M90) | Acks since last crash (A6); add-document rely `assertDocDoesNotExist` | `Safety` / `System` |
| `acked_refreshed_search_visible_on_reachable` (T1) | EXTERNAL search after `IndexShard.refresh` / IMMEDIATE / forced / post-recovery refresh + ack | Refresh-event ghost `sys_refreshed_writes`, reachable invariant `system_search_receipts_ok` (M91) | Primary searcher only (B18); since last crash (A6) | `Safety` / `System` |
| `recovery_fail` / `relocation_fail` / bump fail-throw | Fault alphabets M21–M23 | No-op / failed phase | Component-level | Phase F |
| `fail_shard_copy` / `shard_copy_may_serve` | Shard failure → routing / in-sync | CS RMW + set update | No silent serve after fail (M33) | `Shard_Failure` / `System` |
| `fail_node_copies` | Node failure → all copies on node | Fold of shard fail | Allocation list = node contents (M34) | `Shard_Failure` / `System` |
| `unassign_shard_copy` | Unassign from routing | CS RMW + leave serving | Not marked failed (M35) | `Shard_Failure` / `System` |
| `reassign_shard_copy` / start recovery | Reassign + peer-recovery start | CS RMW + `recovery_initial` | Recovery phases via M30–M31 steps (M36) | `Shard_Failure` / `System` |
| `send_message` / deliver / drop / duplicate | Transport / recovery / resync RPC (A3) | Message bag | Opaque payloads; delay/reorder/dup/drop (M37) | `Message_Bag` / `System` |
| `capture_baseline` / `crash_step` / `sys_crash` | Engine crash / durable recovery baseline (A4) | Flushed Lucene + synced translog + persisted LCP | Version map not durable (M38) | `Crash_Durability` / `System` |
| `sys_cs_view` / refresh / adversary RMW / rmw-from-view | Master failover as stale CS + failed-late RMW (A13) | Local view vs register | Stale success refused (M39) | `Stale_Cluster_State` / `System` |
| `system_acked` / `system_refreshed_for` / `system_serving_*` / visibility | Predicate shapes over System reachable (M40) | System fields | `system_acked st w`: w is in `sys_acked_writes` (M90/M93) | `Predicates_System` |
| `seqno_occ_correct_on_reachable` / `seqno_occ_unwritten_on_reachable` (T3) | CAS (`ifSeqNo`/`ifPrimaryTerm`) on the primary; writes at `getOperationPrimaryTerm()` | Receipts with term and version, reachable invariant `system_occ_history_ok`, ghost `sys_restored_versions` (M92) | Since the last crash (A6): a crash keeps the term, so (seqno, term) can repeat across it | `Safety` / `System` |
| `serving_realtime_required_for_correct_copy` | T2 across disruption (M42) | Routing | Failed copies not serving; crash clears receipts and acks | `Safety` |
| `failed_copy_not_search_serving` | T1 across disruption (M43) | Routing + listeners | Failed copies not search-serving; crash clears receipts and refresh events | `Safety` |
| `update_auto_id_timestamp` / `may_have_been_indexed_before` | `InternalEngine.updateAutoIdTimestamp` / `mayHaveBeenIndexedBefore` | maxSeen/maxUnsafe clocks | Append-only strategy M46 | `Auto_Id` |
| `find_safe_commit_point` / `safe_commit_info` / `peer_recovery_starting_*` | `CombinedDeletionPolicy.findSafeCommitPoint` / `IndexShard.doLocalRecovery` | max_seq_no ≤ GCP; start LCP+1 / GCP+1 | Wired Recovery+System (M55) | `Safe_Commit` / `Recovery` |
| `advance_max_seq_no_of_updates` / `msu_allows_append_only` | `InternalEngine.maxSeqNoOfUpdatesOrDeletes` / `Engine#getMaxSeqNoOfUpdatesOrDeletes` | MSU ≤ processed ⇒ append-only candidate | Wired in M51 plan | `Max_Seq_No_Of_Updates` |
| `lcp_processed_pending` / `advance_processed_checkpoint` | `LocalCheckpointTracker.processedSeqNo` / `updateCheckpoint` | Mark any seqno; advance while next set | Finite set + card fuel vs CountedBitSet maps (M52) | `Local_Checkpoint_Tracker` |
| `operation_origin` / `treat_document_failure_as_tragic` | `Engine.Operation.Origin` / `treatDocumentFailureAsTragicError` | Origin on ops; tragic by origin (M53) | Throttle / isRecovery helpers | `Operation_Origin` |
| `inner_noop` / `apply_noop_to_lucene` / `fill_seq_no_gaps_noops` | `InternalEngine.innerNoOp` / `applyNoOpToLucene` / `fillSeqNoGaps` | Lucene tombstone + translog + LCP (M54) | Tombstone set ghost; opaque translog payload | `Engine_NoOp` |
| `public_shard_refresh` / `sys_public_shard_refresh` | `TransportShardRefreshAction` / `IndexShard.refresh` | Explicit EXTERNAL refresh (M56) | — | `Refresh_API` / `System` |
| `refresh_with_source` / `force_refresh_for_wait_until` / `sys_force_refresh_wait_until` | `IndexShard.refresh(source)` / `RefreshListeners` forceRefresh | Tagged sources; cap → force EXTERNAL (M57); System step (M70) | — | `Refresh_API` / `System` |
| `is_version_conflict_for_writes` / `update_version` / `primary_version_ok` | `VersionType.isVersionConflictForWrites` / `updateVersion`; `planIndexingAsPrimaryWithVersion` | After ifSeqNo; before seqno assign | LVM stores uid `doc_version` (M58) | `Version_Type` / `Primary_Write` |
| `lvm_before_refresh` / `lvm_after_refresh` / `lvm_get_for_write` | `LiveVersionMap.beforeRefresh` / `afterRefresh` / `getForWriteUnderLock` | Refresh handoff current→old→drop | Archive/stateless out of scope (M59) | `Live_Version_Map` |
| `lvm_safe_generation_for_gets` / `lvm_note_unsafe_generation_for_gets` | `LiveVersionMap.safeGenerationForGets`; `InternalEngine.lastUnsafeSegmentGenerationForGets` | Get path when map unsafe | Committed gen abstracted as `int` (M59) | `Live_Version_Map` |
| `needs_request_sync` / `sync_after_write` / `sys_after_write_*` | `Translog.Durability`; `AsyncAfterWriteAction`; `IndexShard.syncAfterWrite` | REQUEST sync pending before respond; System steps (M70) | ASYNC may ack unsynced (M60) | `Write_Durability` / `System` |
| `get_min_retained_seq_no` / `add_retention_lease` / renew | `SoftDeletesPolicy.getMinRetainedSeqNo`; `RetentionLease` add/renew | Lock blocks advance; monotone min | Peer-recovery vs GCP-only (M61) | `Retention_Leases` |
| `soft_deletes_recovery_auto_id_timestamp` / optimize setting | `LuceneChangesSnapshot` auto_id=-1; `index.optimize_auto_generated_id` | No append-only when unset or setting off | Deprecated setting still characterized (M62) | `Rare_Paths` |
| `start_unpromotable_refresh` / flush complete | `PostWriteRefresh.refreshUnpromotables` | Wait flush gen then refresh | Transport fan-out stub (M62) | `Rare_Paths` |
| `rt_primary_mode` / handoff / `try_add_in_sync` | `ReplicationTracker.primaryMode` / `handoffInProgress` / `relocated` | Handoff blocks in-sync/LCP mutation | Wait/notify alphabet M64 | `Replication_Tracker` |
| `begin_mark_allocation_in_sync` / notify / interrupt | `markAllocationIdAsInSync`; `updateLocalCheckpoint` notify; interrupt finally | Wait while pending; promote at LCP≥GCP | Fine-grained concurrent steps (M64) | `Replication_Tracker` |
| `update_from_master` during handoff | `ReplicationTracker.updateFromMaster` | Allowed in handoff; no fabricated primary in-sync | Routing table → ID sets (M65) | `Replication_Tracker` |
| `pts_pending` / `pts_operation` / bump | `IndexShard.pendingPrimaryTerm`; `ReplicationTracker.operationPrimaryTerm` | Pending set before operation after block | Permits drain M67 | `Primary_Terms` |
| `try_acquire_permit` / `begin_block_operations` / drain | `IndexShardOperationPermits.acquire` / `blockOperations` | Delay while queued blocks; drain then hold | Fair semaphore/timeout abstract (M67) | `Operation_Permits` |
| `mark_primary_applied` / `record_replica_response` / `complete_fail_shard` / `complete_mark_stale` / `fail_no_longer_primary` | `ReplicationOperation` `RefCountingListener`: one ref per target (`performOnReplica`, `:280-380`) and per unavailable in-sync copy (`markUnavailableShardsAsStale`, `:234-250`); `onNoLongerPrimary` (`:445`) | Each copy resolves once; a failed copy waits for the master; only no-longer-primary fails the op (M93; pending counter in M68) | Fan-out ‖ stale ‖ fail | `Replication_Operation` |
| `acquire_replica_permit_with_effects` | `IndexShard.innerAcquireReplicaOperationPermit` | After permit: term check → GCP → MSU | Before engine apply (M69) | `Replica_Permit_Effects` |
| `sys_tracker_*` / `sys_permits_*` / `sys_bump_terms_under_block` / `sys_replication_*` | `ReplicationTracker` / permits / pendingActions / dual terms | System fine-grain concurrent alphabet (M70) | — | `System` |
| `system_msu_allows_append_only` / handoff blocks / REQUEST sync / no silent ack | Engine MSU; tracker handoff; AsyncAfterWrite; pendingActions | Phase H characterizing invariants (M71) | — | `Safety` |
| `tracker_gcp_ok` / `system_gcp_ok` preservation | `ReplicationTracker` invariant / `computeGlobalCheckpoint` | No post-state System GCP filters (M72); enable on `Some` | Assigned (non-UNASSIGNED) LCP bound | `Replication_Tracker` / `System` |
| `system_ack_ok` + `sys_after_write` / REQUEST | `AsyncAfterWriteAction`; `Translog.Durability.REQUEST` | Ack waits for after-write when REQUEST (M73) | ASYNC may ack with no after-write | `System` / `Write_Durability` / `Safety` |
| `sys_mark_primary_applied` / `system_replication_targets` / `system_unavailable_in_sync` | `handlePrimaryResult` samples `getReplicationGroup()` after the primary op; `ReplicationGroup.java:33-74` | One operation per accepted write, group sampled at this step (M93) | Targets = tracker in-sync ∩ routing assigned − routing primary; Java also targets tracked initializing copies (B11, B12) | `System` |
| `sys_replica_apply_success` / `replica_op_of_receipt` / `sys_replicas` | `performOnReplica` → replica write action on that copy | Apply the write's own replica op on that copy's engine, then record success (M93) | One engine per allocation id; no replica after-write (A5) | `System` |
| `sys_replication_complete_fail_shard` / `_mark_stale` / `sys_retired_allocations` | `WriteActionReplicasProxy.failShardIfNeeded` / `markShardCopyAsStaleIfNeeded` → `ShardStateAction.remoteShardFailed` (`TransportWriteAction.java:518-546`) | Master acknowledgement removes the copy from in-sync and retires its id (M93) | Tracker drops it at the acknowledgement, not at the next cluster-state apply (D19) | `System` |
| `acked_write_replicated_or_removed` / `acked_write_on_in_sync_copies` | Ack only after every sampled copy answered or was removed from in-sync | Reachable invariant `system_replication_ok` (M93) | Sampled group only; later in-sync copies are B11/B12; since last crash (A6) | `System` / `Safety` |

Phase H (M50–M71) extends rows from the independent fidelity audit
(engine gaps + shared-state interleavings). Lucene segment/merge remains
deliberately absent.
