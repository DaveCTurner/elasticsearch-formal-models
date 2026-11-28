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

## `Snapshots_Service.thy` (master, `SnapshotsService`)

| Rule | Java | Atomicity | Abstraction | Name |
| --- | --- | --- | --- | --- |
| `start_snapshot` | `snapshots/SnapshotsService.java:324` (`createSnapshot`); the shard generation comes from `ShardGenerations` into the shard's `ShardSnapshotStatus` | one master-service task, atomic `execute` | Reads the safe generation's data in the same step as the task (the Java reads first and the task checks the generation). The shard status carries the generation the data records for the shard, or `_new`. The snapshot id must be absent from the data of the safe generation, from the finalized snapshots and from those in progress (a fresh id, assumption A3). The Java also rejects a snapshot *name* that is already in the repository data or running (`SnapshotsServiceUtils.ensureSnapshotNameAvailableInRepo`, 133-139, and `ensureSnapshotNameNotRunning`, 87-96, both throwing `SnapshotNameAlreadyInUseException`, called at `SnapshotsService.java:2132-2133`): the model has names (`snapshot_name_of`) and the rule requires the new snapshot's name to differ from the name of every snapshot in the safe generation's data and of every snapshot in progress. A retried create that would meet its own earlier execution is not modelled. Snapshots run in sequence: one in progress. The snapshot covers any finite set of (index, shard) keys (`initial_shard_statuses`: one `Shard_init` status per shard, built from the generation the data records for that shard or `_new`, so shards with and without history mix in one snapshot). | none |
| `start_finalize_snapshot` | `snapshots/SnapshotsService.java:2320` (`endSnapshot`) | local hand-over to `finalizeSnapshot`, no shared effect | Requires every shard of the snapshot to be complete (`all_shards_succeeded`), however many shards and indices it has. The master's `repositoryStateId` is the safe generation at this moment. | none |

## `Snapshot_Shards_Service.thy` (data node, `SnapshotShardsService`)

| Rule | Java | Atomicity | Abstraction | Name |
| --- | --- | --- | --- | --- |
| `start_snapshot_shard` | `snapshots/SnapshotShardsService.java:668-675` (`startNewShards`) | the enqueue of `snapshotShard` is local | Starts any shard of the snapshot whose status is `Shard_init` and that has no record; the shards' records are independent and run in any interleaving (`shard_in_flight` is keyed by (index, shard)). The thread pool's limit on concurrent shard snapshots is not modelled. | none |
| `report_shard_generation` | `snapshots/SnapshotShardsService.java:836-848` (`notifySuccessfulSnapshotShard`) | the request runs as one master-service task | The transport request is not modelled, the report is one cluster-state update that changes only this shard's status and removes only this shard's record. Failure reports are not modelled. | none |

## `Blob_Store_Repository_Snapshot_Shard.thy`: `snapshotShard`

| Rule | Java | Atomicity | Abstraction | Name |
| --- | --- | --- | --- | --- |
| `read_shard_generation` | BSR 4250-4358 (`buildBlobStoreIndexShardSnapshots`, read at 4262-4266) | one blob read; acts on the record of its own shard | The blob read is the shard generation the master supplied, which the data of the safe generation names. The recovery path for a missing blob (4267-4350) and the LIST of a null generation (3567) are not modelled: a read of an absent blob has no step, and the invariant proves the blob present (`shard_snapshot_integrity_at`, `in_progress_integrity`). A first snapshot of a shard (`_new`) skips this rule. The history is the map of entries by snapshot name (`BlobStoreIndexShardSnapshots`). | none |
| `write_shard_generation_blob` | BSR 3687-3716 (`doSnapshotShard`, write at 3697) | one blob write in the shard's own container; the file diff (3591-3659) is local and merges into it | Chooses the snapshot's files and the new shard generation here. Each file is reused (any file of the history; the Java's name, size and checksum comparison, `findPhysicalIndexFile` at 3622, is not modelled and every reuse it may make is allowed) or new with a fresh UUID (3643). The blob is the history with one entry added, under the snapshot's name, holding the reused files and the new files (`new SnapshotFiles(snapshotId.getName(), ...)`, 3683; the shard-state identifier is left out). The Java's abort when the history already holds the name (3586-3591) is not a guard: `write_shard_generation_blob_name_unused` proves it unreachable from the name uniqueness and `shard_names_recorded`. Only stored new files become outstanding, so a reused blob is never written. | none |
| `write_data_blob` | BSR 4399-4468 (`snapshotFile`, write at 4445) | one blob write per file, in the shard's own container; uploads run concurrently | Multi-part files and the verification read (4465) are not modelled. Failure cleanup (3821) is not modelled. | none |
| `write_shard_snapshot_blob` | BSR 3799 | one blob write in the shard's own container, on the thread of the last upload | `afterWriteSnapBlob` (legacy) is not modelled. Lists all the files of this snapshot, reused and new (the history is in the shard generation blob). | none |

## `Blob_Store_Repository_Finalize.thy`: `finalizeSnapshot`

| Rule | Java | Atomicity | Abstraction | Name |
| --- | --- | --- | --- | --- |
| `get_repository_data` | BSR 1974 (`getRepositoryData`, 2557-2597) | one blob read of `index-<safe generation>` | The Java normally returns the cached copy: the model is as fresh as the read, a stronger assumption. Chooses the fresh index-metadata UUIDs here (local): one per index of the snapshot, however many shards the index has. Always writes a fresh index metadata blob (no identifier deduplication, 2067-2077). | none |
| `write_metadata_blob` | BSR 1996-2102 | one blob write per blob; the three kinds are concurrent | Root `meta-`, index `meta-` and root `snap-` writes are one rule over an outstanding set. Names derived from the snapshot id are written non-atomically (JAVA-5). `maxSnapshotCount` (1977) is not modelled. The cleanup after the response is `set_safe_generation` (list fixed) and `delete_old_metadata_blob` (deletes). | none |

## `Blob_Store_Repository_Write_Index_Gen.thy`: `writeIndexGen`

| Rule | Java | Atomicity | Abstraction | Name |
| --- | --- | --- | --- | --- |
| `start_write_index_gen` | BSR 2109-2133 and 3036-3048 | local: computes the new data, checks `genId == expectedGen` | The check holds by construction. `addSnapshot` idempotency (`RepositoryData.java:358-363`) is not modelled: the snapshot id is fresh, and `in_progress_not_in_repository` proves it is not in the existing data, so the new data keeps each earlier snapshot unchanged (`keeps_snapshots`). `add_snapshot` records every shard the snapshot covers with its reported generation (`add_snapshot_records_all_shards`). | none |
| `set_pending_generation` | BSR 3051-3135 (step 1) | one master-service task | Reads `pending` from the cluster state, where the Java line 3093 reads the repository object's cached field (JAVA-6). The reset of `generation` for unknown or best-effort repositories (3068-3084) and the read-only failure (3056-3065) are not modelled. | none |
| `ensure_safe_generation_exists` | BSR 3335-3369, call at 3193 | one `blobExists` effect, after step 1 and before the write | The listing of the last writer before `markRepoCorrupted` (3342-3349) is not modelled. | none |
| `mark_repo_corrupted` | BSR 2900-2950 | one master-service task | The operation always fails afterwards. Proved unreachable. | none |
| `write_index_blob` | BSR 3196-3202 (`writeAtomic`, `failIfAlreadyExists=true`) | one conditional create | An ambiguous write (took effect, reported failure) is not modelled. | none |
| `set_safe_generation` | BSR 3221-3263 (step 3); the cleanup list is BSR 2224-2262 (`cleanupOldMetadata`, list computed at 2231-2262) | one master-service task; the list is local computation after the reply to the caller and merges into this step (DESIGN.md section 3.1) | Applies the finalize state filter (3246-3250), sets `finalized` and, on success, creates the cleanup record with the list fixed from the old data (read from the blob at the expected generation, which is the Java's local `existingRepositoryData`, immutable) and the new data (`cleanup_old_metadata_blobs`). The root range is `max(max(expected-1,0), new-1000)` up to `new-1` as in the Java. The finalize context's obsolete generations (`FinalizeSnapshotContext.obsoleteShardGenerations`, from clones and replaced statuses) are always empty here. An empty list makes no record, as the Java starts no task. The re-basing of other operations' `repositoryStateId` (3395-3425) is not modelled, because no other operation exists. **open**: the repository UUID update (3241-3245) is ignored. | none |

## `Blob_Store_Repository_Finalize.thy`: cleanup after finalize

| Rule | Java | Atomicity | Abstraction | Name |
| --- | --- | --- | --- | --- |
| `delete_old_metadata_blob` | BSR 2263-2285 (`threadPool.executor(SNAPSHOT).execute`, `deleteFromContainer` at 2386-2406, bulk `deleteBlobsIgnoringIfNotExists`) | the delete runs in a separate snapshot-pool task after the finalize replied, so the next snapshot may start meanwhile (`cleanup_in_flight` is separate from `in_flight`); the bulk delete is one blob per step in any order (DESIGN.md section 3.1, decision 3) | Reliable store: no failed or partial delete, no failure log path. A blob of the list that is already absent is not an error. `onDone` (2279) has no effect in the model. | `Delete_old_metadata_blobs`, `cleanup_in_flight` |

## `Blob_Store_Repository_Restore_Reads.thy` and `Restore_Service.thy`: restore

| Rule | Java | Atomicity | Abstraction | Name |
| --- | --- | --- | --- | --- |
| `start_restore` | `snapshots/RestoreService.java:354-425` (`restoreSnapshot`) | the `getRepositoryData` read is merged with the start | The snapshot is chosen by id, the Java chooses it by name (410-413). The requested indices are indices the snapshot has a metadata blob for. | none |
| `read_snapshot_info` | BSR 2328 (`getSnapshotInfo`) | one blob read | Reads of an absent blob have no step (no faults). | none |
| `read_global_metadata` | BSR 2352-2370 | one blob read | As above. | none |
| `read_index_metadata` | BSR 2373-2384 | one blob read per index, in any order | The legacy fallback to the snapshot UUID (`IndexMetaDataGenerations.java:80-88`) is not modelled. | none |
| `start_restore_shards` | `snapshots/RestoreService.java:472-640` (`startRestore`) | one cluster-state task | `RestoreInProgress` is not modelled: the master's record is replaced by one record per shard. | none |
| `read_shard_snapshot` | BSR 3925, 4207-4218 (`loadShardSnapshot`) | one blob read | The shard `index-<generation>` blob is not read, as in the Java. The local diff against the target shard (`FileRestoreContext.java:70-165`) is not modelled: every stored file is read. | none |
| `read_data_blob` | BSR 3987 (`restoreFiles`) | one blob read per file, concurrent | Virtual `v__` files have no read, as in the Java (3983-3986). | none |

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
| `delete_snapshots_add_to_waiting` | SDSB 516-660 (`Executor.execute`), `withAddedSnapshots` | one MS task | The target ids are the request's parameter (`resolveSnapshotIdsAndItemCompletionHandlers` 301-476 is not modelled) and name only snapshots not in progress, because the abort of a running snapshot (`abortRunningSnapshots` 661) is not modelled. Refused while a cleanup runs or a target has a restore (`checkConcurrentClonesAndRestores` 441-471; clones are not modelled). The request joins the first `WAITING` entry. | none |
| `delete_snapshots_new_entry` | SDSB 516-660; `isWritingToRepository` SSU 266-278 | one MS task | As above. The new entry is `Delete_started` iff no entry is writing to the repository and no delete executes, else `Delete_waiting`. The Java's no-op when a `STARTED` delete already covers all the targets is not taken: the model makes a second entry, an over-approximation (**open**). | none |
| `begin_delete_snapshots` | SS 2766-2815 (`ensureRepositoryDataWriteTaskRunning`, `runNextRepositoryDataWriteTask`), 2868 (`beginDeleteSnapshots`), 989-1075 (`deleteSnapshotsFromRepository`) | the slot pick reads the cluster state when it runs and hands over to the delete; the triggers are callbacks after tasks, so the pick may happen at any later time | The slot is one `write_task` value. The expected generation is the safe generation (the Java reads `repositoryData.getGenId()`; the entry's `repositoryStateId` is read only by an assertion, SS 2878). An executing delete is picked before a completed entry. | event `Send_delete_request` |
| `begin_finalize_snapshot` | SS 2766-2815, 2840 (`beginFinalizeSnapshot`), 2339-2600 (`SnapshotFinalization.doRun`) | as above | The first completed entry is finalized, and none while a delete executes. | event `Send_finalize_request` |
| `end_repository_data_write_task` | SS 2783-2815 (`endRepositoryDataWriteTask`) | the same pick finds nothing to run and frees the slot | none | none |
| `finalize_snapshot_done` | BSR 3221-3283 (step 3 of `writeIndexGen`, the commit task); `FinalizeSnapshotContext` 111-130; `SSU.stateWithoutSnapshot` 695-810 (`maybeAddUpdatedAssignment` 844); `startReadyDeletions` SSU 635-690; `updateRepositoryGenerationsIfNecessary` BSR 3388-3425 | one MS task: the removal of the entry, the rewriting of earlier entries, the start of a ready delete, the new safe generation and the re-basing are the one commit task (SIP-G10) | The cleanup tail (`cleanupOldMetadata`, BSR 2276-2280) and the `onDone` callback (SS 2571) are not awaited and have no state here; `onResponse` (BSR 2128, SS 2538) frees the slot, modelled as `Write_choosing` set by the commit. The repository's shard generations are those of the finalized snapshot. | event `Receive_finalize_response (Finalize_done ..)` |
| `finish_delete_snapshots` | BSR 3221-3283 with the identity state filter (1589); `RemoveSnapshotDeletionAndContinueTask` SS 1115-1330 (`updatedSnapshotsInProgress` 1202-1318, `markShardReassigned`), removal task SS 1077; `deletionsWithoutSnapshots` SSU 874 | the Java has two MS tasks, the commit and the removal of the delete entry, after the delete's response and before the blob removals; the model merges them into one step | The merge is the abstraction (argued at `finish_delete_state`): a task between the two would see the delete still executing, as it would before the commit. The first queued entry of each shard starts from the new shard generation. The Java starts none when another delete executes, which cannot occur here. The delete's response carries the new safe generation and shard generations, which `Boundary_Events.delete_response` has no field for (**open**). | event `Receive_delete_done` (widened) |
| `start_repository_cleanup` | CLEAN 156-300 (`cleanupRepo`); `ensureNoCleanupInProgress` SSU 104-124 | one MS task that throws (no state change) if a cleanup, any delete entry or any snapshot entry exists | The write slot is not consulted, as in the Java. A master failover removing a leftover entry (CLEAN 98-120) is not modelled. | event `Cleanup_repository` |
| `finish_repository_cleanup` | CLEAN 156-300 (the second task); the root write only when there is something to clean, BSR 1274-1293 (`runCleanup`) | one MS task | The blob work of the cleanup is not here; the event carries the generation after it. | event `Cleanup_done` |
| `start_restore` | RS 2648 (entry added), `ensureSnapshotNotDeleted` 2712-2723 (called at 2452) | one MS task, the same one that adds the restore entry | Refused if any delete entry, waiting or executing, covers the snapshot. The marker is one list element per restore. | event `Receive_restore_marker (Restore_in_use ..)` |
| `finish_restore` | `RestoreInProgress` entry removal on completion | one MS task | The restore's own progress is not modelled, only the in-use marker. | event `Receive_restore_marker (Restore_finish ..)` |

## The components (`Shard_Snapshotter_*`, `Root_Protocol_*`, `Finalizer_*`)

The rules of the three primary components of M4. Each component has its own state and imports no monolithic theory, and each
duplicates rules of the monolith above; the "Ported from" column names the monolithic rule, so that the monolith's rows retire with the
monolith (M6.6). Every rule is one step of one effect on a shared object, local computation merges into the neighbouring effect, and
failure outcomes are not modelled (DESIGN.md section 3.1). The theory of each rule is the component's `_Contract.thy`.

### `Shard_Snapshotter_Contract.thy` (data node, `snapshotShard`)

| Rule | Java | Atomicity | Abstraction | Ported from | Name |
| --- | --- | --- | --- | --- | --- |
| `start_shard_snapshot` | `snapshots/SnapshotShardsService.java:668-675` (`startNewShards`) | the enqueue of `snapshotShard` is local | The shard is found by its `INIT` marker in the shared set (an environment step adds it), not by the shard status in the cluster state. A shard starts once: its marker leaves only at the report. | `start_snapshot_shard` | none |
| `read_shard_generation_blob` | BSR 4250-4358 (`buildBlobStoreIndexShardSnapshots`) | one blob read | The recovery path for a missing blob is not modelled: a read of an absent blob has no step. | `read_shard_generation` | `Read_history` position |
| `write_generation_blob` | BSR 3687-3716 (diff 3591-3659, history entry 3683) | one blob write in the shard's own container; the diff is local and merges into it | Any file of the history may be reused (the Java's name, size and checksum comparison is not modelled). No guard against an entry of the same name in the history, where the Java aborts: unreachable because the snapshot id is fresh (**open**, as `write_shard_generation_blob`). | `write_shard_generation_blob` | none |
| `upload_data_blob` | BSR 4399-4468 (`snapshotFile`, write at 4445) | one blob write per file; uploads run concurrently | Multi-part files and the verification read (4465) are not modelled. | `write_data_blob` | none |
| `write_shard_level_snapshot_blob` | BSR 3799 | one blob write, on the thread of the last upload | Lists all the files of the snapshot. | `write_shard_snapshot_blob` | renamed (the monolith's name is also defined there) |
| `report_shard_result` | `snapshots/SnapshotShardsService.java:836-848` (`notifySuccessfulSnapshotShard`) | the request runs as one master-service task; the event is shared with SIP | Failure reports are not modelled. The data node's side removes the record and answers the marker. The report writes no blob. | `report_shard_generation` | event `Shard_snapshot_result` |

Only in the component: the overwrite and used-UUID ghosts (proof aids for A3 and "no overwrite"), the `INIT` marker set as shared state, the
rely `shard_rely` (`rely_shard_history_stays`, `_confined`, `_markers`, `_fresh`) and `shard_guarantee_after_rely`.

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
| `finalize_send_write_index_gen` | BSR 2109-2133 | local computation (`addSnapshot`), no shared effect | `finalize_add_snapshot` returns the data unchanged if the snapshot is in it (the Java's idempotence, `RepositoryData.java:358-363`); unreachable in the model. | `start_write_index_gen` | event `Root_write_sent` |
| `finalize_receive_published` | BSR 2135; cleanup list at 2231-2262 | the root protocol's result; the cleanup list is local computation merged into this step | The list is fixed here from the existing and new data (the Java computes it after `onResponse`). | `set_safe_generation` (the list) | event `Root_published` |
| `finalize_report_done` | BSR 2135-2147 (`l.onResponse`) | one event, before the cleanup runs | none | `finalize_snapshot_done` (SIP side) | event `Finalize_done` |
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

## Tasks and records

| Model | Java | Notes |
| --- | --- | --- |
| `set_pending_generation_task`, `set_safe_generation_task`, `mark_repo_corrupted_task` (`Cluster_State.thy`) | the master-service tasks of `writeIndexGen` and `markRepoCorrupted` | A task returns whether it took effect and the new metadata. |
| `create_snapshot_task`, `report_shard_success_task`, `complete_snapshot_task` | `SnapshotsService` cluster-state updates for create, shard report and end | `SnapshotsInProgress` is reduced to a map from snapshot to shard statuses (`Shard_init`, `Shard_success`), one entry per (index, shard) of the snapshot. |
| `cleanup_old_metadata` (`Blob_Store_Repository.thy`), `cleanup_old_metadata_blobs` (`Repository_Data_Cleanup.thy`) | `BlobStoreRepository.cleanupOldMetadata` (2224-2288) | The record holds the blobs of the list fixed at `set_safe_generation` not yet deleted; any number of records may be pending. Clauses `cleanup_blobs_removable` and `cleanup_blobs_superseded` (`Protection_Invariants.thy`) say no listed blob is protected. |
| `write_index_gen`, `finalize_snapshot`, `snapshot_shard`, `restore_snapshot`, `restore_shard` (`Blob_Store_Repository.thy`) | the running methods | In-flight records whose constructors are positions in the method (DESIGN.md section 2). The data node's `snapshot_shard` records are held in `shard_in_flight`, a map keyed by (index, shard); each names only blobs of its own shard's container (`shard_record_blobs`, clause `shard_record_own_shard`). |
| `Shard_Generation_Invariants.thy`: `shard_generation_sound`, `data_shard_generations_sound`, `shard_snapshots_listed`, `shard_generation_invariant` | `BlobStoreIndexShardSnapshots` (the shard generation blob, `BSR` 3687-3716 writes it, 4250-4358 reads it); `ShardGenerations` | The blob is a map from snapshot name to data files. The lower bound is per snapshot, by name: an entry for every snapshot the data records for the shard, including at least the files of its shard snapshot (`shard_snapshots_listed`), an inclusion, never an equality. `shard_names_recorded` bounds the entries' names from above by the recorded snapshots, which a later delete or failure must relax. The danger bound is every listed stored data blob present. Stated for blobs in the store only, because the cleanup removes the blobs of old generations. A blob the data does not reference is not covered (the Java writes it before the data blobs it lists). |
| `Snapshot_Immutability.thy`: `finalized_snapshots_immutable`, `snapshot_unchanged` | `RepositoryData.addSnapshot` (351-402) keeping earlier snapshots; `BlobStoreRepository.finalizeSnapshot` writing only its own blobs | A finalized snapshot has the same shards and references in every later written data. The blobs it names keep their content over a run. Contents of the blobs named from a snapshot id are abstract, so assumption A9 (a valid capture may rewrite them) is left to the assumption. |
| `Repository_Data_Consistency.thy`: `repository_data_consistent`, `written_data_consistent` | `RepositoryData`, `ShardGenerations`, `IndexMetaDataGenerations` as built by `RepositoryData.addSnapshot` (351-402) | The relations between the snapshots, their shards, the shard generations and the index metadata entries that `addSnapshot` maintains; proved for the data of every written generation. Distinct snapshots have distinct names (`SnapshotNameAlreadyInUseException`, `snapshot_name_of` injective on the snapshots), preserved because `start_snapshot` checks the name and `in_progress_not_in_repository` says the name of a snapshot in progress is not in the safe data. |
| `Repository_Data.thy`: `repository_data`, `reachable_blobs`, `intact`, `restorable` | `RepositoryData`, the reference graph of README.md section 3 | `repository_data` omits `uuid`, `clusterUUID`, snapshot details and `genId` (the blob name carries it). `index_meta_data_generations` maps a snapshot and an index straight to the blob UUID, without the identifier. |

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
- `finish_delete_snapshots` merges the commit task and the removal task of a delete; the model has no state between them (argued at `finish_delete_state`).
- The ghosts `written_repository_data`, `finalization_generations` and `finalized` have no Java counterpart. No rule reads them in a guard; they only record the history that `no_lost_updates` and `generation_monotonic` are stated over.

## Excluded

- `maybeWriteIndexLatest` (BSR 3301-3322): the best-effort overwrite of `index.latest` after the write of `index-<generation>`. A stuck master can overwrite `index.latest` with an older number, so it is not a sound way for a reader to find the root (assumption A10). Remote readers find the root by listing. The model has no rule, blob name or blob content for it.
- SIP machine: SIP-G6 (late or duplicate results) and SIP-G8 (failed, aborted or missing shards, node loss) need failures; abort of a running snapshot by a delete (`abortRunningSnapshots`, SDSB 661); `META_DATA` does not exist at the pinned commit; node events and the shard statuses `WAITING`, `FAILED`, `ABORTED`, `MISSING` and `PAUSED_FOR_NODE_REMOVAL`; clones; the concurrency limit; a master failover that removes a cleanup entry; the cleanup tail after a commit.
