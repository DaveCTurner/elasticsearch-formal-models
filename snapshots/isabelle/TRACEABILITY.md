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

- Reading the repository data: the model reads the root blob where the Java uses the cache (`get_repository_data`). Stronger freshness than the Java.
- The repository UUID update in step 3 of `writeIndexGen` is not modelled.
- JAVA-5 and JAVA-6 (JAVA_ISSUES.md) are candidates that touch the rules `write_metadata_blob` and `set_pending_generation`.
- `delete_old_metadata_blob` deletes one blob per step in any order, where the Java deletes the whole list in one bulk call that only logs a failure. The model is finer, which covers every order the bulk delete may take, but a failed or partial bulk delete is not modelled.
- The ghosts `written_repository_data`, `finalization_generations` and `finalized` have no Java counterpart. No rule reads them in a guard; they only record the history that `no_lost_updates` and `generation_monotonic` are stated over.

## Excluded

- `maybeWriteIndexLatest` (BSR 3301-3322): the best-effort overwrite of `index.latest` after the write of `index-<generation>`. A stuck master can overwrite `index.latest` with an older number, so it is not a sound way for a reader to find the root (assumption A10). Remote readers find the root by listing. The model has no rule, blob name or blob content for it.
