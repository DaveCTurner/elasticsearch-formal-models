# Traceability: model rules and the Java

One row per model rule. Java line ranges are at the pinned commit `305a80f1d289cbe341f93bd2719ffbc873b6b5ce`
(README.md); paths are under `server/src/main/java/org/elasticsearch/`, and `BSR` abbreviates
`repositories/blobstore/BlobStoreRepository.java`. Later milestones add rows to the tables below, keeping
the columns. A row whose abstraction we cannot defend is marked **open** in the last column and listed
under "Open questions".

Columns:

- **Rule**: the model rule (a definition in the theory named in the section heading).
- **Java**: method and line range.
- **Atomicity**: why the Java effect is one step (DESIGN.md section 3.1).
- **Abstraction**: what the rule does not model, or models more strongly.
- **Name**: a deliberate deviation from the Java name, if any.
- **Ported from** (the component tables only): the monolithic rule the component's rule was ported from.

Models of a Java method that are not rules (the in-flight records, the cluster-state tasks) are in the
section "Tasks and records" at the end.

## The monolith's rules (retired)

The monolith's rule tables (`Snapshots_Service.thy`, `Snapshot_Shards_Service.thy`, `Blob_Store_Repository_*.thy`, `Restore_Service.thy`) are retired with the monolith (M6.6, D78). The tag `m3` has the theories and this file's rows for them
(`git show m3:snapshots/isabelle/TRACEABILITY.md`). Each component's tables below keep the rows of the rules ported from them (column **Ported from**).

## `Snapshots_In_Progress.thy`: the scheduling layer (master, `SnapshotsService` and the batchers)

Abbreviations, all under `snapshots/` unless noted: `SS` = `SnapshotsService.java`, `SSU` = `SnapshotsServiceUtils.java`,
`SDSB` = `SnapshotDeletionStartBatcher.java`, `RS` = `RestoreService.java`; `SIP` = `cluster/SnapshotsInProgress.java`;
`CLEAN` = `action/admin/cluster/repositories/cleanup/TransportCleanupRepositoryAction.java`. A master-service task (MS) runs
`execute(currentState)` atomically, and its `clusterStateProcessed` callback runs later with other tasks possibly in between. The
machine has no blob and no shared state; the events of the other subsystems arrive under the rely `sip_rely_input` (SIP-R1 to SIP-R3).
The reading of the Java is in `steps/M3-4-java-notes.md`.

| Rule | Java | Atomicity | Abstraction | Name |
| --- | --- | --- | --- | --- |
| `create_snapshot` | SS 2119-2318 (`SnapshotTaskExecutor.createSnapshot`); `SSU.shards` 999-1060; `ensureNoCleanupInProgress` SSU 104-124 (SS 2136); name checks SSU 87-96 | one MS task | The shards are the request's parameter (the Java takes them from the index metadata and the routing table) and the start generation comes from `repository_shard_generations`, the blob-free view of the safe data. Each shard is `Shard_queued` if a delete executes or an entry has the shard active, else `Shard_init` from `inflight_generation` (`generationForShard`, InFlight 130-137). `WAITING`, `PAUSED_FOR_NODE_REMOVAL`, the node and the concurrency limit are not modelled; the checks that need the repository data (name already in it) only restrict. An entry with no shard is completed on creation, as in the Java. | none |
| `update_shard_snapshot_status` | SS 1496-1900 (`SnapshotShardsUpdateContext`; `applyShardSnapshotUpdate` 1750ff, `tryStartNextTaskAfterSnapshotUpdated` 1842, `startShardSnapshot` 1872, `startShardOperation` 1732) | one MS task: the status update and the hand-over of the shard to the first later queued entry are one task | Success only; `FAILED`, `ABORTED` and `MISSING` outcomes are not modelled. The completion callback `handleShardSnapshotUpdateCompletion` (1933) is not a step: the write slot may pick at any later time. | event `Receive_shard_result` (the report is `report_shard_generation` in `Snapshot_Shards_Service.thy`) |
| `delete_snapshots_add_to_waiting` | SDSB 516-660 (`Executor.execute`), `withAddedSnapshots` | one MS task | The target ids are the request's parameter (`resolveSnapshotIdsAndItemCompletionHandlers` 301-476 is not modelled) and name only snapshots not in progress, because the abort of a running snapshot (`abortRunningSnapshots` 661) is not modelled. Refused while a cleanup runs or a target has a restore (`checkConcurrentClonesAndRestores` 441-471; a clone's source is refused by `delete_request_allowed`, SIP-G7). The request joins the first `WAITING` entry. | none |
| `delete_snapshots_new_entry` | SDSB 516-660; `isWritingToRepository` SSU 266-278 | one MS task | As above. The new entry is `Delete_started` iff no entry is writing to the repository and no delete executes, else `Delete_waiting`. The Java's no-op when a `STARTED` delete already covers all the targets is not taken: the model makes a second entry, an over-approximation (**open**). | none |
| `begin_delete_snapshots` | SS 2766-2815 (`ensureRepositoryDataWriteTaskRunning`, `runNextRepositoryDataWriteTask`), 2868 (`beginDeleteSnapshots`), 989-1075 (`deleteSnapshotsFromRepository`) | the slot pick reads the cluster state when it runs and hands over to the delete; the triggers are callbacks after tasks, so the pick may happen at any later time | The slot is one `write_task` value. The expected generation is the safe generation (the Java reads `repositoryData.getGenId()`; the entry's `repositoryStateId` is read only by an assertion, SS 2878). An executing delete is picked before a completed entry. | event `Send_delete_request` |
| `begin_finalize_snapshot` | SS 2766-2815, 2840 (`beginFinalizeSnapshot`), 2339-2600 (`SnapshotFinalization.doRun`) | as above | The first completed entry is finalized, and none while a delete executes. | event `Send_finalize_request` |
| `end_repository_data_write_task` | SS 2783-2815 (`endRepositoryDataWriteTask`) | the same pick finds nothing to run and frees the slot | none | none |
| `finalize_snapshot_done` | BSR 3221-3283 (step 3 of `writeIndexGen`, the commit task); `FinalizeSnapshotContext` 111-130; `SSU.stateWithoutSnapshot` 695-810 (`maybeAddUpdatedAssignment` 844); `startReadyDeletions` SSU 635-690; `updateRepositoryGenerationsIfNecessary` BSR 3388-3425 | one MS task: the removal of the entry, the rewriting of earlier entries, the start of a ready delete, the new safe generation and the re-basing are the one commit task (SIP-G10); at the system layer it is one joint step with the root protocol's `root_set_safe_generation` and the finalizer's receipt (`root_publish_finalize`) | The cleanup tail (`cleanupOldMetadata`, BSR 2276-2280) and the `onDone` callback (SS 2571) are not awaited and have no state here; `onResponse` (BSR 2128, SS 2538) frees the slot, modelled as `Write_choosing` set by the commit. The repository's shard generations are those of the finalized snapshot. | event `Receive_finalize_response (Finalize_done ..)` |
| `publish_delete_snapshots`, `finish_delete_snapshots` | BSR 3221-3262 with the identity state filter (1589) for the commit; `RemoveSnapshotDeletionAndContinueTask` SS 1115-1330 (`updatedSnapshotsInProgress` 1202-1318, `markShardReassigned`), removal task SS 1077; `deletionsWithoutSnapshots` SSU 874 | the Java has two MS tasks, the commit (re-basing, safe generation) and the removal of the delete entry, after the delete's response; the model has both: the commit is one joint step with the root protocol's commit (`root_publish_delete`), the removal is `delete_report` | none: a task between the two sees the delete still executing, with the new safe generation. The first queued entry of each shard starts from the repository's shard generation (the new one). The Java starts none when another delete is executing; the model has at most one. | `set_safe_generation` | events `Receive_delete_published`, `Receive_delete_done` |
| `start_repository_cleanup` | CLEAN 156-300 (`cleanupRepo`); `ensureNoCleanupInProgress` SSU 104-124 | one MS task that throws (no state change) if a cleanup, any delete entry or any snapshot entry exists | The write slot is not consulted, as in the Java. A master failover removing a leftover entry (CLEAN 98-120) is not modelled. | event `Cleanup_repository` |
| `finish_repository_cleanup` | CLEAN 156-300 (the second task); the root write only when there is something to clean, BSR 1274-1293 (`runCleanup`) | one MS task | The blob work of the cleanup is the system step `repository_cleanup_list` (section on the clone and the repository cleanup); the event carries the generation after it. | event `Cleanup_done` |
| `start_restore` | RS 2648 (entry added), `ensureSnapshotNotDeleted` 2712-2723 (called at 2452) | one MS task, the same one that adds the restore entry | Refused if any delete entry, waiting or executing, covers the snapshot. The marker is one list element per restore. | event `Receive_restore_marker (Restore_in_use ..)` |
| `restore_start`, `restore_read_snapshot_info`, `restore_read_global_metadata`, `restore_read_index_metadata`, `restore_read_abandoned` (`Restore_Snapshot_Contract`) | RS 354-640 (`restoreSnapshot`, `startRestore`), `BlobStoreRepository.getRepositoryData` 2557, `getSnapshotInfo` 2328, `getSnapshotGlobalMetadata` 2352-2370, `getSnapshotIndexMetaData` 2373-2384 | the master's reads on the snapshot-meta thread, one blob per step, before the marker | A read record (`restore_reads`) has no marker and no footprint. A read that fails ends it with no shard. | none |
| `restore_start_shards` (marker task, `restore_marker` system rule with `restore_task_checks`) | RS 2429-2689 (`RestoreSnapshotStateTask.execute`; shards 2612, entry 2640-2649, `ensureSnapshotNotDeleted` 2452) | one MS task: the marker and the shards in one update | The task's check of the data against the register is the fix of JAVA-9 (A26); the Java checks only that no delete entry names the snapshot. | event `Restore_marker_sent (Restore_in_use ..)` |
| `finish_restore` | `RestoreInProgress` entry removal on completion | one MS task | The restore's own progress is not modelled, only the in-use marker. | event `Receive_restore_marker (Restore_finish ..)` |
| `restore_read_fails` (a case of `restore_finish`) | `S3RetryingInputStream` and the GCS and Azure analogues (`BlobVersionMismatchException`), `ChecksumBlobStoreFormat.read` 125-190 (a short or torn blob raises `CorruptIndexException`) | one read that returns `Read_failed` | A read that overlaps the file store's overwrite fails cleanly and ends the restore; nothing is written (A9, window). | `read_blob_failed` | none |

## The components (`Shard_Snapshotter_*`, `Root_Protocol_*`, `Finalizer_*`)

The rules of the three primary components of M4. Each component has its own state and imports no monolithic theory, and each
duplicates rules of the monolith above; the "Ported from" column names the monolithic rule, so that the monolith's rows retire with the
monolith (M6.6). Every rule is one step of one effect on a shared object, local computation merges into the neighbouring effect, and
failure outcomes are not modelled (DESIGN.md section 3.1). The theory of each rule is the component's `_Contract.thy`.

### `Shard_Snapshotter_Contract.thy` (data node, `snapshotShard`)

| Rule | Java | Atomicity | Abstraction | Ported from | Name |
| --- | --- | --- | --- | --- | --- |
| `start_shard_snapshot` | `snapshots/SnapshotShardsService.java:668-675` (`startNewShards`) | the enqueue of `snapshotShard` is local | The shard is found by its `INIT` shard snapshot status in the shared set (an environment step adds it), not by the shard status in the cluster state. A shard starts once: its status leaves only at the report. | `start_snapshot_shard` | none |
| `read_shard_generation_blob` | BSR 4250-4358 (`buildBlobStoreIndexShardSnapshots`) | one blob read | The recovery path for a missing blob is not modelled: a read of an absent blob has no step. | `read_shard_generation` | `Read_history` position |
| `write_generation_blob` | BSR 3687-3716 (diff 3591-3659, history entry 3683) | one blob write in the shard's own container; the diff is local and merges into it | Any file of the history may be reused (the Java's name, size and checksum comparison is not modelled). No guard against an entry of the same name in the history, where the Java aborts: unreachable because the snapshot id is fresh (**open**, as `write_shard_generation_blob`). | `write_shard_generation_blob` | none |
| `upload_data_blob` | BSR 4399-4468 (`snapshotFile`, write at 4445) | one blob write per file; uploads run concurrently | Multi-part files and the verification read (4465) are not modelled. | `write_data_blob` | none |
| `write_shard_level_snapshot_blob` | BSR 3799 | one blob write, on the thread of the last upload | Lists all the files of the snapshot. | `write_shard_snapshot_blob` | renamed (the monolith's name is also defined there) |
| `report_shard_result` | `snapshots/SnapshotShardsService.java:836-848` (`notifySuccessfulSnapshotShard`) | the request runs as one master-service task; the event is shared with SIP | The failure report is `fail_shard_snapshot` (section on shard failure). The data node's side removes the record and answers the status. The report writes no blob. | `report_shard_generation` | event `Shard_snapshot_result` |

Only in the component: the overwrite and used-UUID ghosts (proof aids for A3 and "no overwrite"), the `INIT` shard snapshot status set as shared state, the
rely `shard_rely` (`rely_shard_history_stays`, `_confined`, `_snapshot_statuses`, `_fresh`) and `shard_guarantee_after_rely`.

### `Root_Protocol_Contract.thy` (`writeIndexGen`, `getRepositoryData`)

| Rule | Java | Atomicity | Abstraction | Ported from | Name |
| --- | --- | --- | --- | --- | --- |
| `root_start_write_index_gen` | BSR 2109-2133 and 3036-3048 | local: the check `genId == expectedGen` | Guard `expected = generation`: SIP-G5 re-bases the caller, a stale expected generation ends in a failure that is not modelled (**open**: the Java check `latestKnownRepoGen >= newGen` is not modelled either). Also the caller's RP-R3: the data's references are present. | `start_write_index_gen` | event `Write_index_gen` (`Root_requested`) |
| `root_set_pending_generation` | BSR 3051-3135 (step 1) | one master-service task | Reads `pending` from the register, where the Java line 3093 reads the cached field (JAVA-6). The resets of `generation` (3068-3084) and the read-only failure are not modelled. | `set_pending_generation` | none |
| `root_ensure_safe_generation_exists` | BSR 3335-3369, call at 3193 | one `blobExists` effect | The listing of the last writer before `markRepoCorrupted` is not modelled. | `ensure_safe_generation_exists` | none |
| `root_mark_repo_corrupted` | BSR 2900-2950 | one master-service task | The write fails afterwards. Proved unreachable (`rp_g5_corruption_detector_never_fires`). | `mark_repo_corrupted` | none |
| `root_write_index_blob` | BSR 3196-3202 (`writeAtomic`, `failIfAlreadyExists=true`) | one conditional create | An ambiguous write is not modelled. Records the data written at the generation (ghost). | `write_index_blob` | none |
| `root_set_safe_generation` | BSR 3221-3263 (step 3) | one master-service task | Only the success step. The caller's state filter and the re-basing of other operations belong to SIP's side of the event. | `set_safe_generation` (without the cleanup record) | event `Published` (`Root_answered`) |
| `root_get_repository_data` | BSR 1974 (`getRepositoryData`, 2557-2597) | a read, not a step | Reads the root blob where the Java normally uses the cache (stronger freshness, **open**, as `get_repository_data`). | `get_repository_data` | renamed (the monolith's name is also defined there) |

Only in the component: the claim and written-data ghosts, `rely_root_roots_stay` and `rely_root_safe_data_stays` in the rely, and `root_guarantee_after_rely`.

### `Finalizer_Contract.thy` (`finalizeSnapshot`)

| Rule | Java | Atomicity | Abstraction | Ported from | Name |
| --- | --- | --- | --- | --- | --- |
| `finalize_start` | BSR 1942-1973 | local hand-over, event `Finalize_start` | The shard results are copied from the view at the start. Guards: the expected generation is intact, the snapshot's root `meta-` and `snap-` blobs are absent, the results are complete. | `start_finalize_snapshot` (`Snapshots_Service.thy`) with the guards of `operation_integrity` | none |
| `finalize_read_existing_data` | BSR 1974, 2040-2090 (index metadata choice; reuse at 2070-2072) | one blob read of `index-<expected>` | Reads the root blob where the Java reads the cache (**open**: the data is the value read at the start, sound while FN-R4 holds, see the contract's note on a stale master). The identifier of the index metadata is not modelled: the choice between reusing an index metadata blob and a fresh UUID is free. Resharded-metadata path, legacy `snap` name and `maxSnapshotCount` are not modelled. | `get_repository_data` | none |
| `finalize_write_metadata_blob` | BSR 1996-2102 | one blob write per blob; the kinds are concurrent | Root `meta-`, index `meta-` and root `snap-` writes are one rule over an outstanding set. Names derived from the snapshot id are written non-atomically (JAVA-5). | `write_metadata_blob` | none |
| `finalize_write_metadata_blob_failed` | `ChecksumBlobStoreFormat.write` 356-366 (`failIfAlreadyExists=false, atomic=false`), `FsBlobContainer.writeToPath` 289-308; BSR 1974-2100 | one failing store call (`write_blob_overwriting` for a blob that exists) | A file-store overwrite is a delete then a write under the final name; for a blob that exists only the outcomes that leave it present with its content are allowed (A23, **open**: JAVA-17, Q9). | `write_blob_overwriting` | none |
| `finalize_send_write_index_gen` | BSR 2109-2133 | local computation (`addSnapshot`), no shared effect | `finalize_add_snapshot` returns the data unchanged if the snapshot is in it (the Java's idempotence, `RepositoryData.java:358-363`); unreachable in the model. | `start_write_index_gen` | event `Root_write_sent` |
| `finalize_receive_published` | BSR 2135; cleanup list at 2231-2262; commit task 3221-3262 | the root protocol's result, the master's commit task (`finalize_snapshot_done`, SIP side) and the cleanup list are one joint step (`root_publish_finalize`) | The list is fixed here from the existing and new data (the Java computes it after `onResponse`). | `set_safe_generation` (the list), `finalize_snapshot_done` | events `Root_published` and `Finalize_done` |
| `finalize_emit_cleanup_list` | BSR 2263-2285 (`cleanupOldMetadata` scheduling) | one event; the removals are not the finalizer's | The removals are not in FN. | the cleanup record created by `set_safe_generation` | event `Cleanup_list` |

Only in the component: index-metadata deduplication (`reuses_index_metadata`), idempotent `finalize_add_snapshot`, the cleanup-list emission as a step of its own,
the position `Await_publication`, the view of shard results, and the rely `finalizer_rely` (`rely_finalize_*`). Not ported (system-layer, M6): the restore ghosts
`finalize_extends_repository`, `created_snapshot_restorable`, `no_lost_updates`.

### `Delete_Snapshots_Contract.thy` (`deleteSnapshots`)

The delete is new modelling: the monolith has no delete, so there is no "Ported from" column. The Java is `BlobStoreRepository.SnapshotsDeletion`
(BSR 1092-1243 and the classes below it), notes in `steps/M5-1-java-notes.md`.

| Rule | Java | Atomicity | Abstraction | Name |
| --- | --- | --- | --- | --- |
| `delete_start` | BSR 1012-1025; SS 989-1075 | local hand-over, event `Delete_start` | Guards: snapshots not empty and in the data of the expected generation, which is intact and sound for the delete (unique names, sound shard histories: the system-level sound shard generation clause is a hypothesis). | event `Delete_start` |
| `delete_list_root_blobs` | BSR 1060 (`listBlobs` of the root) | one list effect | The listing is the set of present blobs of the root kinds. | position `List_root_blobs` |
| `delete_read_old_data` | BSR 971-1004 (`safeRepositoryData`) | one blob read of `index-<expected>` | Reads the root blob where the Java reads the cache (as FN, **open**). The check against the master's belief of the safe generation is the guard of the event. | position `Read_old_data` |
| `delete_list_index_containers` | BSR 1070 (`children` of `indices/`) | one list effect | The containers are the indices of the present blobs under `indices/`. The shards to rewrite are computed here (local). | position `List_index_containers` |
| `delete_list_shard` | BSR 1476 (`listBlobs` of the shard container) | one list effect per shard, shards concurrent | Taken before the new blob is written, so the listing never holds it. | `Shard_listed` |
| `delete_read_shard_generation` | BSR 1479-1503, 4250-4358 | one blob read per shard (none for `_new`) | Recovery path for a missing blob and the skipped shard on a failure are not modelled. With no snapshot left the shard is done at once (local, merged). | `Shard_read`, `Shard_rewritten` |
| `delete_write_shard_generation` | BSR 1510-1535 | one blob write per shard, fresh UUID, `failIfAlreadyExists=false` | The blobs the removal list takes for the shard are fixed here (`unusedBlobs`, 1549-1573). | `Shard_rewritten` |
| `delete_send_write_index_gen` | BSR 1214-1223, 1588-1591 | local computation (`removeSnapshots`), no shared effect | Shards no removed snapshot covers are not rewritten (the Java rewrites an identical blob). | event `Write_index_gen` |
| `delete_receive_published` | BSR 1230; lists at 1595-1672 | the root protocol's result; the removal list is local computation merged into this step | The list is fixed here from the old and new data, the generation and the listings. | event `Published` |
| `delete_report_done` | BSR 1232 (`l.onResponse`) | one event, before the tails run | `Delete_done` carries the new generation and the shard generations (SS 1077). | event `Delete_done` |
| `delete_emit_removal_list` | BSR 1234-1238 | one event; the removals are not the delete's | Index containers are listed in the list by index, not by blob. | event `Delete_cleanup_list` |

Only in the component: `remove_snapshots` and the pieces of the removal list in `Repository_Data_Remove.thy`, the history soundness hypothesis (`history_sound`),
the shared ghosts (`Repository_Ghosts.thy`), the position `Await_publication`, and the rely `delete_rely` (`rely_delete_*`).

## Joint steps of the system (`System_Steps.thy`)

| Rule | Java | Atomicity | Abstraction | Components |
| --- | --- | --- | --- | --- |
| `root_publish_finalize` | BSR 3221-3283 (the commit task of `writeIndexGen`); SS `FinalizeSnapshotContext` 111-130 and `SSU.stateWithoutSnapshot` 695-810 | one cluster-state task: the register's safe generation, the entry's removal, the re-basing of the other entries and the start of a ready delete change together, and the finalizer receives the publication in the same step | The cleanup tail and `onDone` are not awaited. The list of the finalize's cleanup is fixed here. | Root, Finalize, SIP |
| `root_publish_delete` | BSR 3221-3262 with the identity state filter (1589); SS `RemoveSnapshotDeletionAndContinueTask` 1115-1330 | one cluster-state task: the register's safe generation and the re-basing of the entries change together and the delete receives the publication; the delete entry stays until `delete_report` | The removal of the delete entry (the Java's second task, SS 1077) is the separate step `delete_report`. | Root, Delete, SIP |

## Tasks and records

| Model | Java | Notes |
| --- | --- | --- |
| `set_pending_generation_task`, `set_safe_generation_task`, `mark_repo_corrupted_task` (`Cluster_State.thy`) | the master-service tasks of `writeIndexGen` and `markRepoCorrupted` | A task returns whether it took effect and the new metadata. |
| `create_snapshot_task`, `report_shard_success_task`, `complete_snapshot_task` | `SnapshotsService` cluster-state updates for create, shard report and end | `SnapshotsInProgress` is reduced to a map from snapshot to shard statuses (`Shard_init`, `Shard_success`), one entry per (index, shard) of the snapshot. |
| `cleanup_old_metadata_blobs` (`Repository_Data_Cleanup.thy`) | `BlobStoreRepository.cleanupOldMetadata` (2224-2288) | The record holds the blobs of the list fixed at `set_safe_generation` not yet deleted; any number of records may be pending. The removal tails (`Removal_Tails_*`) and the system's protected set (`System_Delete_Safety.removal_removes_only_unprotected`) say no listed blob is protected. |
| `Repository_Data.thy`: `repository_data`, `reachable_blobs`, `intact`, `restorable` | `RepositoryData`, the reference graph of README.md section 3 | `repository_data` omits `uuid`, `clusterUUID`, snapshot details and `genId` (the blob name carries it). `index_meta_data_generations` maps a snapshot and an index straight to the blob UUID, without the identifier. |

## The fault rules (failed and ambiguous writes, adoption, late landing, the zombie world)

Rules of `system_step` and of the fault theories (`Root_Protocol_Fault_*`, `Finalizer_Faults`, `Delete_Snapshots_Faults`, `System_Zombies`). The Java has no code for most of them: they model what the store or the cluster does to the Java's calls. Line numbers are those of the pinned commit where the theory comments give them; otherwise the method name only.

| Rule | Java | Atomicity | Abstraction | Name |
| --- | --- | --- | --- | --- |
| `finalize_write_failed` (and `finalizer_fault_step`) | `BlobStoreRepository.finalizeSnapshot` (1996-2102), a failing write of a snapshot blob, shard generation blob or the root; `SnapshotsService.handleFinalizationFailure` (2651) | one store call; the position ends, the entry stays | the orphans are left in place (the Java removes nothing); the shard generations are handed over (`system_handed`) | |
| `delete_write_failed` (and `delete_fault_step`) | `BlobStoreRepository.deleteSnapshots` (shard generation blob writes) | one store call | the failed delete leaves its blobs as orphans | |
| `root_fault_alone`: `root_write_index_blob_failed`, `root_answer_publish_failed` | `BlobStoreRepository.writeIndexGen` (the `writeAtomic` of `index-N` and its listener) | one store call, the answer a later step | the blob may or may not have landed (ambiguous): the ghosts `root_written_data`, `root_inflight` | |
| `root_fail_answer_finalize`, `root_fail_answer_delete` | the listener of `writeIndexGen` failing the finalizer's or the delete's callback | joint: root, operation, SIP | `system_unresolved` records an ambiguous root above the safe generation | |
| `root_resolve_adopt` with `root_start_resolution`, `root_resolve_list`, `root_resolve_read`, `root_resolve_copy` | the JAVA-6 resolution before a write (upstream issue 165731, assumed fixed): list the root blobs, take the greatest in `[safe, pending]`, read it, make it safe, copy forward | one step per phase; the adoption is a cluster-state task | the next waiting write fails once (Q1); the listing may miss blobs (`list_blobs_by_prefix`: any subset of the present names, A8 released, D142) | **open** (Q1) |
| `root_late_landing` | a delayed request of `writeAtomic` that the store executes after reporting failure | one store execution | any request of the in-flight set, on the store as then | |
| `removal_abandon` | `BlobStoreRepository.deleteFromContainer` / bulk `deleteBlobsIgnoringIfNotExists` failing | one store call removing any subset | the tail's work is lost, the blobs leak | |
| partial blob in `write_blob` | `FsBlobContainer.writeBlob` (JAVA-4): a failed create leaves a partial blob under the final name | one store call | every store type is treated as the weakest case | **open** (Q6) |
| `master_deposed`, `master_takes_office`, `master_step`, `zombie_write` | `SnapshotsService.applyClusterState` (1347-1385; fails the listeners of finalizations and deletions with `NotMasterException`); `handleFinalizationFailure` (2651-2668) | the tenure is a ghost; a deposed master's cluster-state tasks have no effect | the new master takes office at any point, by the system step `master_takeover` (next row), guarded by `takeover_allowed` (A21) | |
| `master_takeover` (`System_Steps`; `system_takeover`, `takeover_inflight`, `takeover_orphans`, `same_except_slot`) | `SnapshotsService.applyClusterState` (1347-1385) then `runNextRepositoryDataWriteTask` (2783-2820: a STARTED delete first, else the first completed entry, from the entry, by the code of a fresh operation); `RepositoryData.addSnapshot` (358-399); `SnapshotsServiceUtils.stateWithoutSnapshot` (693-810) | one cluster-state application on the new master: write slot reset, the old finalize and delete dropped (their blobs become orphans), the root write moved to the root's in-flight set; entries, deletions, cleanup, register and statuses unchanged | A21 excludes the JAVA-16 interleaving (Q8); the old master's clones and the data nodes' shard snapshots are not dropped; a finalize of a snapshot already in the data does not proceed; the re-finalize rewrites the same metadata blobs with the same content (`metadata_clear`, `metadata_overwritten`, so `overwrote_blob` records a content change); unissued writes of a dropped operation do not land late | **open** (JAVA-16, Q8) |
| `full_cluster_restart` (`System_Steps`; `system_restart`, `restart_copy`, `restart_handed`, `restarted`) | `GatewayMetaState.java` (186-196: only `Metadata` is rebuilt); `RepositoriesMetadata.java` (271-273, 293-296: the generations persist); `ClusterState.java` (127-136: the queues are `Custom`s); `BlobStoreRepository.doStart` (603-606), `updateState` (805-840), `doGetRepositoryData` (2740-2840), `writeIndexGen` (3066-3098); `SnapshotsService.deleteSnapshotsFromRepository` (989-1060); `RoutingTable.addAsRecovery` (486-491) | every node down, the persistent state only: entries, deletions, cleanup, restores and statuses dropped, the master's finalize, delete and root write dropped like a takeover (root write may land late, blobs orphans), register and store kept, the copy of the shard generations moved to the chain's end | the Java reads the generations from the data by listing (A8 as the Java uses it); the model resolves by RP-G7; every shard record must have ended first (`abandon_shard_snapshot`); a pending delete cleanup leaks (JAVA-7 shape 2) | **modelled** (JAVA-7, CS-G5, MT-G6) |
| ambiguous cluster-state task | `SnapshotsService.handleFinalizationFailure` (2651), `UpdateNodeIdsForRemovalTask.onFailure` (1397) | the task's step followed by `master_deposed` | no rule of its own | |
| the retried create | `SnapshotsService.createSnapshot` with the request's uuid (JAVA-8, assumed fixed) | a second `Create_snapshot` step | a fresh snapshot id (A3) | |

## Several repositories (`Repositories_Service`, `Repositories_Headline`)

The Java keys entries, deletions, cleanups and metadata by `ProjectRepo(projectId, name)` (`repositories/ProjectRepo.java`, `SnapshotsInProgress.java:135, 163, 203`). The model keys the world by `project_repo` and keeps one system per key. `RepositoriesService.ensureRepositoryNotInUse` (`RepositoriesService.java:1214-1237`) refuses an unregister while the key has an entry, a deletion, a cleanup or a restore; registration is not a step of the model (an unregistered key is idle).

## The repository object's view (`Repository_View`, `System_Repository_View`)

The view is a world beside `system` (its steps change no shared state).

| Rule | Java | Atomicity | Abstraction | Name |
| --- | --- | --- | --- | --- |
| `view_apply_metadata` | `BlobStoreRepository.updateState` 802-811 | the assignment of `metadata` and `uncleanStart`, `bestEffortConsistency` derived | `bestEffortConsistency` is a function of the other fields | `Repository_View.view_apply_metadata` |
| `view_apply_generation` | `updateState` 812-835 | the assignment of `latestKnownRepoGen`, apart from the first half (JAVA-12 case (a)) | the generations the operations name are any hint | `view_apply_generation` |
| `view_load` | `getRepositoryData` 2557-2600, `doGetRepositoryData` 2740-2837, `cacheRepositoryData` 2845-2870, `writeIndexGen` 3269 | one read of the cache or of `index-<generation>`, and the cache update | the master's own write is the same step (the data is the root blob) | `view_load`, `view_reads` |
| `view_reset_after_failed_load` | `getRepositoryData(long)` 2968-2975 | the compare-and-set to the empty generation | | `view_reset_after_failed_load` |
| `view_restart` | `RepositoriesService.createRepository` 1110-1126, `doStart` 605-607 | a new object | any time, per node, not a participant of the system's restart | `view_restart`, `view_start` |

## The remote reader (`Remote_Reader_Contract`, `System_Remote_Reader`)

The reader is a world beside `system` (not a participant of `system_step`): its steps change no shared state.

| Rule | Java | Atomicity | Abstraction | Name |
| --- | --- | --- | --- | --- |
| `reader_step` listing (the first disjunct) | `BlobStoreRepository.latestIndexBlobId` (3442), reached from `getRepositoryData` (2557) on a read-only repository | one listing of the repository root; the highest `index-<generation>` | a listing is any pair of the history of highest roots (an earlier state's listing is allowed; A10: the root blobs at some instant); `index.latest` is excluded (A10) | none |
| `reader_step` read (the second disjunct) | `BlobStoreRepository.getRepositoryData(long)` (2952), reading `index-<generation>` | one read, which returns whole content or fails (A9); enabled only when the blob holds the listed data (A18, JAVA-15, open) | an absent root is a clean failure (no step) | none |
| `reader_step` restore (the third disjunct) | `BlobStoreRepository.restoreShard` (3890), the reads of the snapshot's blobs | one outcome per snapshot: every blob found or not | the restore is the blob part of `restorable` (`restorable_data`) | none |

## Shard failure, node departure and abort (`Snapshots_In_Progress`, `Shard_Snapshotter_Contract`)

| Rule | Java | Atomicity | Abstraction | Components |
| --- | --- | --- | --- | --- |
| `update_shard_snapshot_failed` | SS `applyShardSnapshotUpdate` (the FAILED report), `tryStartNextTaskAfterSnapshotUpdated`; `endSnapshot` for the failed shards | one master-service task | A failed shard has no generation (JAVA-1); there is no `partial` flag, an entry whose shards are all terminal is completed. Reports are not compared with a node id (D114). | event of `fail_shard_snapshot` |
| `mark_shard_missing` | SS `processExternalChanges` (queued shard of a deleted index), `initShardSnapshotStatus` (primary unassigned) | one master-service task | Enabled only while no delete executes. | event none |
| `fail_shard_snapshot` | `SnapshotShardsService.notifyUnsuccessfulSnapshotShard` and the failing path of `snapshot` | the record ends, no blob effect | Five sub-rules; the data node keeps no partial result. | `Shard_snapshotter_contract` |
| `abandon_shard_snapshot` | node left (`processWaitingShardsAndRemovedNodes`); `pauseShardSnapshots` (pause, resume is the republication of the status) | the record ends at once | A queued shard that waited on it is handed over, where the Java copies the failure (D116). Late writes of the departed node are assumption A19. | `fail_shard_snapshot` |
| `delete_snapshots_add_to_waiting`, `delete_snapshots_new_entry`, `delete_snapshots_aborted_only` (abort) | SDSB `Executor.execute`, `abortRunningSnapshots`; `Entry.abort` | one master-service task | Flag `aborted` on the entry, queued shards missing; the race of a node that saw INIT before the abort is an over-approximation (D119, D120). | `abort_entries` |

## Clone and repository cleanup (`Snapshots_In_Progress`, `Shard_Snapshotter_Contract`, `System_Steps`)

`BSR` = `repositories/blobstore/BlobStoreRepository.java`. Reading of the Java: `steps/M10-1-java-notes.md`, `steps/M10-2-java-notes.md`.

| Rule | Java | Atomicity | Abstraction | Components |
| --- | --- | --- | --- | --- |
| `create_snapshot` with a source (`Create_snapshot snapshot_id (Some source) keys`) | SS `cloneSnapshot` 435-532 (task 1), `createShardCloneEntries` 538-720 (task 2, `startClone` SIP 457) | one master-service task | The two cluster-state tasks are merged and the shard counts are the request's keys; the source is found by id, not by name; the source's metadata reads are not modelled. The guards `create_source_ok` (the source is a snapshot of the safe data) and the refusal of a source that a delete entry holds (SS 469-476). The entry is `clone_source = Some source`. | `Clone_shard_status target source index shard` published with the INIT status |
| `start_shard_clone` | SS `runReadyShardClone` 850-908; `BSR.cloneShardSnapshot` 652-756 steps a to d | the two reads leave the store as it is | The master runs the clone in the shard snapshotter's record; only UUID shard generations; the idempotent branch (5c) is not modelled | record `Clone_write_snapshot` |
| `write_clone_snapshot_blob`, `fail_write_clone_snapshot_blob` | `BSR.cloneShardSnapshot` 737-742 (write `snap-<target>.dat`, first) | one store write, failure with or without effect | A failed or partial write leaves an orphan | record `Clone_write_generation` |
| `write_clone_generation_blob`, `fail_write_clone_generation_blob` | `BSR.cloneShardSnapshot` 744-745 (write `index-<new generation>`, second); the result `ShardSnapshotResult` | one store write | No data blob is written or read. The result is the existing `Report_result`; a failed clone shard makes a partial snapshot (D112) | event `Report_result` |
| `repository_cleanup_list` | `BSR.cleanup` 1041-1052, `createSnapshotsDeletion` 1054-1080, `runCleanup` 1274-1297, `staleRootBlobs` 1683-1713; `TransportCleanupRepositoryAction.cleanupRepo` | the list is fixed in one step (the Java lists the root and the containers, then removes); no store write | The identity rewrite of the root is not a step (`pending = generation` stands for its success); a container of an index of which the master holds a shard generation is never dropped; no temp blobs; the entry may end before the tails finish | Removal tails (`Delete_list_received`) |

## Naming deviations

| Model | Java | Reason |
| --- | --- | --- |
| `repository_store`, `root_generation` as variable names | local variables | `blob_store`, `generation`, `repository_metadata`, `snapshots` and `shard_generations` are record selectors, so variables use other names (see the overview of `Blob_Store_Repository.thy`). |
| `Index_generation_blob`, `Snapshot_info_blob`, ... | blob file names | One constructor per kind of blob name, instead of strings. |

## Open questions

- Components: `write_generation_blob`, `root_start_write_index_gen` and `finalize_read_existing_data` carry the abstractions marked **open** in their rows.
- Reading the repository data: the model reads the root blob where the Java uses the cache (`get_repository_data`). Stronger freshness than the Java.
- The repository UUID update in step 3 of `writeIndexGen` is not modelled.
- JAVA-5 and JAVA-6 (JAVA_ISSUES.md) are candidates that touch the rules `write_metadata_blob` and `set_pending_generation`.
- `delete_old_metadata_blob` deletes one blob per step in any order, where the Java deletes the whole list in one bulk call that only logs a failure. The model is finer, which covers every order the bulk delete may take, but a failed or partial bulk delete is not modelled.
- `delete_snapshots_new_entry` takes no no-op branch when a started delete already covers every target; the model allows a redundant second entry (SIP, over-approximation).
- The ghosts `written_repository_data`, `finalization_generations` and `finalized` have no Java counterpart. No rule reads them in a guard; they only record the history that `no_lost_updates` and `generation_monotonic` are stated over.

## Excluded

- `maybeWriteIndexLatest` (BSR 3301-3322): the best-effort overwrite of `index.latest` after the write of `index-<generation>`. A stuck master can overwrite `index.latest` with an older number, so it is not a sound way for a reader to find the root (assumption A10). Remote readers find the root by listing. The model has no rule, blob name or blob content for it.
- SIP machine: SIP-G6 (late or duplicate results) and SIP-G8 is covered by the section on shard failure; `META_DATA` does not exist at the pinned commit; the shard statuses `WAITING`, `ABORTED` and `PAUSED_FOR_NODE_REMOVAL` have no constructor (an aborted shard is an entry flag, a paused one is an abandoned one); the removal of an aborted snapshot from the delete entries (`removeFailedSnapshotFromClusterState`); the concurrency limit; a master failover that removes a cleanup entry; the cleanup tail after a commit; the second cluster-state task of a clone's start (merged with the first) and the source's metadata reads.

| Java | Model |
| --- | --- |
| `SnapshotsServiceUtils.minCompatibleVersion` (910-933), `useShardGenerations` and the other flags (232-258) | `Repository_Format.min_compatible_version`, `use_shard_generations`, `use_index_generations`, `includes_uuids` |
| `RepositoryData.snapshotsToXContent` (635-788) | `Repository_Format.written_features`, `lossless_write` |
| `FsBlobContainer.writeToPath` (289-308), cloud overwrite | `Blob_Container_Store_Types.write_blob_replacing` (`Delete_then_write`, `Atomic_replace`) |
| `writeIndexGen` atomic write | `Blob_Container_Store_Types.write_root_blob` (`Atomic_root`, `Direct_root`) |
