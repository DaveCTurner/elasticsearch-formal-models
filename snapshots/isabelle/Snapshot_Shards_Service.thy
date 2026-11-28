theory Snapshot_Shards_Service
  imports Blob_Store_Repository
begin

section \<open>@{text SnapshotShardsService}: the data node\<close>

text \<open>
  The data node's part of a snapshot: it notices a shard assigned to it in the cluster state,
  runs @{text snapshotShard} on the repository (the rules of @{text Blob_Store_Repository}), and
  reports the result to the master.
\<close>

text \<open>
  @{text SnapshotShardsService.startNewShards} (@{text "SnapshotShardsService.java:668-675"}):
  the data node finds its shard in the @{const Shard_init} state and calls @{text snapshotShard}
  with the generation the master supplied. A shard that has no previous generation starts at the
  write of the new generation blob, since nothing is read. The shards of a snapshot are started in
  any order, and their shard snapshots run concurrently. A shard is started once: its status leaves
  @{const Shard_init} only when the data node reports it, which also removes its record.
\<close>

definition start_snapshot_shard :: "repository_state \<Rightarrow> repository_state \<Rightarrow> bool"
  where "start_snapshot_shard state state' =
    (\<exists>snapshot index shard statuses previous.
       shard_in_flight state (index, shard) = None
       \<and> snapshots_in_progress state snapshot = Some statuses
       \<and> statuses (index, shard) = Some (Shard_init previous)
       \<and> state' = state\<lparr>
         shard_in_flight := (shard_in_flight state)
                              ((index, shard) \<mapsto> initial_shard_position snapshot index shard previous)
       \<rparr>)"

text \<open>
  @{text SnapshotShardsService.notifySuccessfulSnapshotShard}
  (@{text "SnapshotShardsService.java:836-848"}): the data node reports the new generation. The
  Java sends a transport request that runs as a master-service task. The model makes the report
  one atomic cluster-state update, without a network. The task records the generation in the
  shard's status and the data node's operation ends.
\<close>

definition report_shard_generation :: "repository_state \<Rightarrow> repository_state \<Rightarrow> bool"
  where "report_shard_generation state state' =
    (\<exists>snapshot index shard new succeeded in_progress'.
       shard_in_flight state (index, shard) = Some (Report_shard_generation snapshot index shard new)
       \<and> (succeeded, in_progress') =
           report_shard_success_task
               snapshot
               index
               shard
               (Shard_generation new)
               (snapshots_in_progress state)
       \<and> state' = state\<lparr>
         snapshots_in_progress := in_progress',
         shard_in_flight       := (shard_in_flight state)((index, shard) := None)
       \<rparr>)"

end
