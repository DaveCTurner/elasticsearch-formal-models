theory Blob_Store_Repository_Restore_Reads
  imports Blob_Store_Repository
begin

section \<open>Rules of the restore reads\<close>

text \<open>
  The reads of a restore from @{text BlobStoreRepository}: the snapshot info, the global metadata, the index metadata, the shard snapshots and the data blobs.
\<close>

text \<open>
  Every read is one atomic step (assumption A9) and changes nothing in the store, the cluster state
  or any other operation's record. A read of a blob that is absent has no step, because the model
  has no blob store faults, and the cleanup deletes only blobs a restore never reads. In the Java such a read fails the restore
  (@{text NoSuchFileException} becomes @{text SnapshotMissingException}); the model does not
  represent that failure. A record moves to its next position by replacing itself in the set of records.
\<close>

text \<open>
  @{text getSnapshotInfo} (@{text "BlobStoreRepository.java:2328"}): a @{const read_blob} of the root
  @{text "snap-<snapshot uuid>.dat"}. The next position reads the global state if the restore
  includes it, and otherwise goes straight to the index metadata of the requested indices.
\<close>

definition read_snapshot_info :: "repository_state \<Rightarrow> repository_state \<Rightarrow> bool"
  where "read_snapshot_info state state' =
    (\<exists>snapshot repository_data include_global_state indices content repository_store'.
       Get_snapshot_info snapshot repository_data include_global_state indices
         \<in> restore_snapshots_in_flight state
       \<and> (Blob_content content, repository_store') \<in>
           read_blob (Snapshot_info_blob snapshot) (blob_store state)
       \<and> state' = state\<lparr>
         restore_snapshots_in_flight := insert
                                          (if include_global_state
                                           then Get_global_metadata snapshot repository_data indices
                                           else Get_index_metadata
                                                    snapshot
                                                    repository_data
                                                    indices
                                                    indices)
                                          (restore_snapshots_in_flight state
                                           - {Get_snapshot_info
                                                  snapshot
                                                  repository_data
                                                  include_global_state
                                                  indices})
       \<rparr>)"

text \<open>
  @{text getSnapshotGlobalMetadata} (@{text "BlobStoreRepository.java:2352-2370"}): a
  @{const read_blob} of the root @{text "meta-<snapshot uuid>.dat"}.
\<close>

definition read_global_metadata :: "repository_state \<Rightarrow> repository_state \<Rightarrow> bool"
  where "read_global_metadata state state' =
    (\<exists>snapshot repository_data indices content repository_store'.
       Get_global_metadata snapshot repository_data indices \<in> restore_snapshots_in_flight state
       \<and> (Blob_content content, repository_store') \<in>
           read_blob (Global_metadata_blob snapshot) (blob_store state)
       \<and> state' = state\<lparr>
         restore_snapshots_in_flight := insert
                                          (Get_index_metadata
                                               snapshot
                                               repository_data
                                               indices
                                               indices)
                                          (restore_snapshots_in_flight state
                                           - {Get_global_metadata snapshot repository_data indices})
       \<rparr>)"

text \<open>
  @{text getSnapshotIndexMetaData} (@{text "BlobStoreRepository.java:2373-2384"}): a
  @{const read_blob} of @{text "indices/<index id>/meta-<blob id>.dat"}, where the blob is the one
  @{const index_meta_data_generations} maps the snapshot and index to. The Java's fallback to the
  snapshot's UUID for the legacy layout is not modelled.
\<close>

definition read_index_metadata :: "repository_state \<Rightarrow> repository_state \<Rightarrow> bool"
  where "read_index_metadata state state' =
    (\<exists>snapshot repository_data indices outstanding index uuid content repository_store'.
       Get_index_metadata snapshot repository_data indices outstanding
         \<in> restore_snapshots_in_flight state
       \<and> index \<in> outstanding
       \<and> index_meta_data_generations repository_data snapshot index = Some uuid
       \<and> (Blob_content content, repository_store') \<in>
           read_blob (Index_metadata_blob index uuid) (blob_store state)
       \<and> state' = state\<lparr>
         restore_snapshots_in_flight := insert
                                          (Get_index_metadata
                                               snapshot
                                               repository_data
                                               indices
                                               (outstanding - {index}))
                                          (restore_snapshots_in_flight state
                                           - {Get_index_metadata
                                                  snapshot
                                                  repository_data
                                                  indices
                                                  outstanding})
       \<rparr>)"

text \<open>
  @{text loadShardSnapshot} (@{text "BlobStoreRepository.java:3925, 4207-4218"}): a
  @{const read_blob} of the shard-level @{text "snap-<snapshot uuid>.dat"}. It lists the data files
  of the shard snapshot, and the stored ones are the blobs @{text restoreFiles} then reads. The
  diff against the target shard (@{text FileRestoreContext}) is local, and the model reads every
  stored file, which is the most a restore can read.
\<close>

definition read_shard_snapshot :: "repository_state \<Rightarrow> repository_state \<Rightarrow> bool"
  where "read_shard_snapshot state state' =
    (\<exists>snapshot index shard files repository_store'.
       Load_shard_snapshot snapshot index shard \<in> restore_shards_in_flight state
       \<and> (Blob_content (Shard_snapshot_content files), repository_store') \<in>
           read_blob (Shard_snapshot_blob index shard snapshot) (blob_store state)
       \<and> state' = state\<lparr>
         restore_shards_in_flight := insert
                                       (Restore_files
                                            snapshot
                                            index
                                            shard
                                            {uuid. Stored_file uuid \<in> files})
                                       (restore_shards_in_flight state - {Load_shard_snapshot
                                                                              snapshot
                                                                              index
                                                                              shard})
       \<rparr>)"

text \<open>
  @{text restoreFiles} (@{text "BlobStoreRepository.java:3987"}): a @{const read_blob} of one data
  blob @{text "__<uuid>"}. The reads of a shard run concurrently in any order, so each step reads
  one outstanding blob. A record with none outstanding has finished its reads.
\<close>

definition read_data_blob :: "repository_state \<Rightarrow> repository_state \<Rightarrow> bool"
  where "read_data_blob state state' =
    (\<exists>snapshot index shard outstanding uuid content repository_store'.
       Restore_files snapshot index shard outstanding \<in> restore_shards_in_flight state
       \<and> uuid \<in> outstanding
       \<and> (Blob_content content, repository_store') \<in>
           read_blob (Data_blob index shard uuid) (blob_store state)
       \<and> state' = state\<lparr>
         restore_shards_in_flight := insert
                                       (Restore_files snapshot index shard (outstanding - {uuid}))
                                       (restore_shards_in_flight state - {Restore_files
                                                                              snapshot
                                                                              index
                                                                              shard
                                                                              outstanding})
       \<rparr>)"

end
