theory Restore_Service
  imports Blob_Store_Repository
begin

section \<open>@{text RestoreService}\<close>

text \<open>
  The start of a restore. The reads themselves are the repository's rules
  (@{text Blob_Store_Repository}), as they are @{text BlobStoreRepository} methods. A restore
  changes nothing in the store, the cluster state or any other operation's record, so it may start
  at any time, run beside a snapshot in flight, and run beside other restores.
\<close>

text \<open>
  @{text RestoreService.restoreSnapshot} (@{text "RestoreService.java:354-425"}): on a master
  thread, @{text getRepositoryData} returns the data of the safe generation and the request is
  resolved against it: the snapshot must be in the data, and the requested indices must be indices
  of the snapshot (here, indices the snapshot has a metadata blob for). Whether the global state is
  restored is the request's choice. The reply to @{text getRepositoryData} is a read of the root
  blob, which the model merges with the start of the restore.
\<close>

definition start_restore :: "repository_state \<Rightarrow> repository_state \<Rightarrow> bool"
  where "start_restore state state' =
    (\<exists>snapshot repository_data include_global_state indices.
       repository_data_at (blob_store state) (generation (repository_metadata state))
         = Some repository_data
       \<and> snapshot \<in> snapshots repository_data
       \<and> (\<forall>index \<in> indices. index_meta_data_generations repository_data snapshot index \<noteq> None)
       \<and> state' = state\<lparr>
         restore_snapshots_in_flight :=
           insert
             (Get_snapshot_info snapshot repository_data include_global_state indices)
             (restore_snapshots_in_flight state)
       \<rparr>)"

text \<open>
  @{text RestoreService.startRestore} (@{text "RestoreService.java:472-640"}), after the master has
  read the metadata of every requested index: a cluster-state task that records the restore, and
  the data nodes that hold the shards then start @{text restoreShard}. The model replaces the
  master's record by one record per shard of the requested indices. The cluster-state machinery
  (@{text RestoreInProgress}) is not modelled.
\<close>

definition start_restore_shards :: "repository_state \<Rightarrow> repository_state \<Rightarrow> bool"
  where "start_restore_shards state state' =
    (\<exists>snapshot repository_data indices.
       Get_index_metadata snapshot repository_data indices {} \<in> restore_snapshots_in_flight state
       \<and> state' = state\<lparr>
         restore_snapshots_in_flight := restore_snapshots_in_flight state - {Get_index_metadata
                                                                                 snapshot
                                                                                 repository_data
                                                                                 indices
                                                                                 {}},
         restore_shards_in_flight    := restore_shards_in_flight state
                                        \<union> {Load_shard_snapshot snapshot index shard
                                           | index shard.
                                             (index, shard) \<in> snapshot_shards repository_data snapshot
                                             \<and> index \<in> indices}
       \<rparr>)"

end
