theory Snapshots_Service
  imports Blob_Store_Repository
begin

section \<open>@{text SnapshotsService}: the master\<close>

text \<open>
  The master's part of a snapshot: it starts the snapshot in the cluster state, and when every
  shard has reported it finalizes the snapshot on the repository.
\<close>

text \<open>
  The shard statuses a new snapshot starts with (@{text "SnapshotsService.java:324"}): one
  @{const Shard_init} status for each shard the snapshot covers, carrying the shard generation to
  build on. It is the generation that the repository data records for the shard, which names the
  shard generation blob the data node will read, or @{const New_shard_generation} if the data
  records none (the Java takes it from @{text ShardGenerations} when it builds the shard
  statuses). The shards of one snapshot are independent: one shard may have a history while
  another has none.
\<close>

definition initial_shard_statuses ::
  "repository_data \<Rightarrow> (index_id \<times> shard_id) set \<Rightarrow> shard_statuses"
  where "initial_shard_statuses repository_data shards key =
    (if key \<in> shards
     then Some (Shard_init (case shard_generations repository_data (fst key) (snd key) of
                              Some previous \<Rightarrow> previous
                            | None \<Rightarrow> New_shard_generation))
     else None)"

text \<open>
  @{text SnapshotsService.createSnapshot} (@{text "SnapshotsService.java:324"}), a master-service
  task. The snapshot has a fresh id, which the model takes as a snapshot that is neither in
  progress, nor finalized, nor in the repository data of the safe generation. The snapshot covers
  a finite set of shards of any indices, and the task hands each of them to a data node, in its
  @{text ShardSnapshotStatus}. The Java reads the repository data before it submits the task and
  the task checks that the generation it read is still the current one, so the model reads the
  safe generation's data in the same step. Snapshots follow one another: only one snapshot is in
  progress at a time.

  The task also rejects a snapshot whose name is already taken
  (@{text "SnapshotsServiceUtils.ensureSnapshotNameAvailableInRepo"} against the data of the safe
  generation and @{text ensureSnapshotNameNotRunning} against the snapshots in progress, both
  throwing @{text SnapshotNameAlreadyInUseException}), so the new snapshot's name is not the name
  of a snapshot in that data or in progress. A retried create that meets its own earlier execution
  would fail here; the model does not retry a create.
\<close>

definition start_snapshot :: "repository_state \<Rightarrow> repository_state \<Rightarrow> bool"
  where "start_snapshot state state' =
    (\<exists>snapshot shards repository_data in_progress'.
       finite shards
       \<and> (\<forall>other. snapshots_in_progress state other = None)
       \<and> snapshot \<notin> finalized state
       \<and> repository_data_at (blob_store state) (generation (repository_metadata state))
         = Some repository_data
       \<and> snapshot \<notin> snapshots repository_data
       \<and> snapshot_name_of snapshot \<notin> snapshot_name_of ` snapshots repository_data
       \<and> (\<forall>other. snapshots_in_progress state other \<noteq> None
              \<longrightarrow> snapshot_name_of other \<noteq> snapshot_name_of snapshot)
       \<and> (True, in_progress') =
           create_snapshot_task
               snapshot
               (initial_shard_statuses repository_data shards)
               (snapshots_in_progress state)
       \<and> state' = state\<lparr>snapshots_in_progress := in_progress'\<rparr>)"

text \<open>
  @{text SnapshotsService.endSnapshot} (@{text "SnapshotsService.java:2320"}): once every shard
  of the snapshot has completed, the master calls @{text finalizeSnapshot} on the repository with
  the shard generations the shards reported and the root generation it believes current.
\<close>

definition start_finalize_snapshot :: "repository_state \<Rightarrow> repository_state \<Rightarrow> bool"
  where "start_finalize_snapshot state state' =
    (\<exists>snapshot statuses.
       in_flight state = None
       \<and> snapshots_in_progress state snapshot = Some statuses
       \<and> all_shards_succeeded statuses
       \<and> state' = state\<lparr>
         in_flight := Some (Get_repository_data
                                snapshot
                                (success_generations statuses)
                                (generation (repository_metadata state)))
       \<rparr>)"

text \<open>
  The repository data that the finalize writes records every shard of the snapshot, with the
  generation its shard reported, and the index metadata blob of each of its indices. The shards of
  other snapshots keep their generations unless the snapshot's shard replaces them.
\<close>

lemma add_snapshot_records_all_shards:
  assumes "all_shards_succeeded statuses"
  shows "snapshot_shards (add_snapshot snapshot (success_generations statuses) metas repository_data)
           snapshot
         = {key. statuses key \<noteq> None}"
  using assms
  by (auto simp: add_snapshot_def success_generations_def all_shards_succeeded_def
      split: option.splits shard_snapshot_status.splits)

lemma add_snapshot_shard_generation:
  assumes "all_shards_succeeded statuses"
    and "statuses (index, shard) = Some (Shard_success reported)"
  shows "shard_generations
             (add_snapshot snapshot (success_generations statuses) metas repository_data)
             index
             shard
         =
          Some reported"
  using assms by (simp add: add_snapshot_def success_generations_def)

lemma add_snapshot_other_shard_generation:
  assumes "statuses (index, shard) = None"
  shows "shard_generations
             (add_snapshot snapshot (success_generations statuses) metas repository_data)
             index
             shard
         =
          shard_generations repository_data index shard"
  using assms by (simp add: add_snapshot_def success_generations_def)

end
