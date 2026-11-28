theory Repository_Data_Consistency
  imports Snapshots.Restore_Step
begin

section \<open>Internal consistency of the repository data\<close>

text \<open>
  The parts of a @{type repository_data} agree with each other: the shards a snapshot records are
  the shards of the shard generations, and the index metadata blobs are the snapshots' own. The
  Java derives these relations from the data's construction (@{text RepositoryData.addSnapshot}),
  and this family shows that every root blob the model writes has them, which later families rely
  on: a shard that no snapshot records has no shard generation, so no snapshot can have listed
  files in its blob.
\<close>

subsection \<open>The definition\<close>

text \<open>
  A @{type repository_data} is consistent when:

  \<^item> every shard a snapshot records has an entry in the shard generations;
  \<^item> every shard in the shard generations is recorded by some snapshot (the shard generations
    cover exactly the shards of the snapshots, since no snapshot is deleted);
  \<^item> every index of a snapshot, that is every index of a shard it records, has an index metadata
    blob entry for the snapshot;
  \<^item> every index metadata blob entry is for a snapshot of the data and an index of one of its
    recorded shards.

  Snapshot ids are unique because the model keeps them in a set. The Java also keeps snapshot
  names unique (@{text SnapshotNameAlreadyInUseException}); the model has no snapshot names,
  so that check, and what it excludes (two distinct ids with one name), is not represented.
\<close>

definition repository_data_consistent :: "repository_data \<Rightarrow> bool"
  where "repository_data_consistent repository_data =
    ((\<forall>snapshot \<in> snapshots repository_data. \<forall>index shard.
        (index, shard) \<in> snapshot_shards repository_data snapshot
        \<longrightarrow> shard_generations repository_data index shard \<noteq> None)
     \<and> (\<forall>index shard current.
          shard_generations repository_data index shard = Some current
          \<longrightarrow> (\<exists>snapshot \<in> snapshots repository_data.
                 (index, shard) \<in> snapshot_shards repository_data snapshot))
     \<and> (\<forall>snapshot \<in> snapshots repository_data. \<forall>index shard.
          (index, shard) \<in> snapshot_shards repository_data snapshot
          \<longrightarrow> index_meta_data_generations repository_data snapshot index \<noteq> None)
     \<and> (\<forall>snapshot index uuid.
          index_meta_data_generations repository_data snapshot index = Some uuid
          \<longrightarrow> snapshot \<in> snapshots repository_data
            \<and> (\<exists>shard. (index, shard) \<in> snapshot_shards repository_data snapshot)))"

lemma empty_repository_data_consistent: "repository_data_consistent empty_repository_data"
  by (simp add: repository_data_consistent_def empty_repository_data_def)

subsection \<open>Adding a snapshot\<close>

text \<open>
  @{const add_snapshot} gives consistent data by construction, provided the snapshot is new and the
  index metadata blobs are those of the indices of the snapshot's successful shards, which is what
  the finalize chooses.
\<close>

lemma add_snapshot_consistent:
  assumes "repository_data_consistent repository_data"
    and "snapshot \<notin> snapshots repository_data"
    and "\<forall>index. (metas index \<noteq> None) = (\<exists>shard. generations (index, shard) \<noteq> None)"
  shows "repository_data_consistent (add_snapshot snapshot generations metas repository_data)"
proof -
  from assms(1) have
    shards_have_generations:
      "\<And>other index shard. other \<in> snapshots repository_data
         \<Longrightarrow> (index, shard) \<in> snapshot_shards repository_data other
         \<Longrightarrow> shard_generations repository_data index shard \<noteq> None"
    and generations_are_recorded:
      "\<And>index shard current. shard_generations repository_data index shard = Some current
         \<Longrightarrow> \<exists>other \<in> snapshots repository_data.
               (index, shard) \<in> snapshot_shards repository_data other"
    and shards_have_metadata:
      "\<And>other index shard. other \<in> snapshots repository_data
         \<Longrightarrow> (index, shard) \<in> snapshot_shards repository_data other
         \<Longrightarrow> index_meta_data_generations repository_data other index \<noteq> None"
    and metadata_is_recorded:
      "\<And>other index uuid. index_meta_data_generations repository_data other index = Some uuid
         \<Longrightarrow> other \<in> snapshots repository_data
           \<and> (\<exists>shard. (index, shard) \<in> snapshot_shards repository_data other)"
    unfolding repository_data_consistent_def by blast+
  note metas_match = assms(3)
  show ?thesis
    unfolding repository_data_consistent_def
  proof (intro conjI allI impI ballI)
    fix other index shard
    assume "other \<in> snapshots (add_snapshot snapshot generations metas repository_data)"
      and "(index, shard) \<in> snapshot_shards
                              (add_snapshot snapshot generations metas repository_data) other"
    then show "shard_generations
                   (add_snapshot snapshot generations metas repository_data)
                   index
                   shard
               \<noteq> None"
      using shards_have_generations assms(2)
      by (cases "other = snapshot") (auto simp: add_snapshot_def split: option.splits)
  next
    fix index shard current
    assume "shard_generations (add_snapshot snapshot generations metas repository_data) index shard
            = Some current"
    show "\<exists>other \<in> snapshots (add_snapshot snapshot generations metas repository_data).
                 (index, shard) \<in> snapshot_shards
                                      (add_snapshot snapshot generations metas repository_data) other"
    proof (cases "generations (index, shard)")
      case None
      with \<open>shard_generations (add_snapshot snapshot generations metas repository_data) index shard
              = Some current\<close>
      have "shard_generations repository_data index shard = Some current"
        by (simp add: add_snapshot_def)
      from generations_are_recorded[OF this] obtain other where
        "other \<in> snapshots repository_data"
        "(index, shard) \<in> snapshot_shards repository_data other"
        by blast
      with assms(2) None show ?thesis
        by (intro bexI[of _ other]) (auto simp: add_snapshot_def)
    next
      case (Some reported)
      then show ?thesis
        by (intro bexI[of _ snapshot]) (auto simp: add_snapshot_def)
    qed
  next
    fix other index shard
    assume "other \<in> snapshots (add_snapshot snapshot generations metas repository_data)"
      and "(index, shard) \<in> snapshot_shards
                              (add_snapshot snapshot generations metas repository_data) other"
    then show "index_meta_data_generations
                   (add_snapshot snapshot generations metas repository_data)
                   other
                   index \<noteq> None"
      using shards_have_metadata metas_match assms(2)
      by (cases "other = snapshot") (auto simp: add_snapshot_def)
  next
    fix other index uuid
    assume "index_meta_data_generations
                (add_snapshot snapshot generations metas repository_data)
                other
                index
            =
             Some uuid"
    then show "other \<in> snapshots (add_snapshot snapshot generations metas repository_data)"
      using metadata_is_recorded metas_match
      by (cases "other = snapshot") (auto simp: add_snapshot_def)
  next
    fix other index uuid
    assume "index_meta_data_generations
                (add_snapshot snapshot generations metas repository_data)
                other
                index
            =
             Some uuid"
    then show "\<exists>shard. (index, shard) \<in> snapshot_shards
                                   (add_snapshot snapshot generations metas repository_data) other"
      using metadata_is_recorded metas_match[THEN spec, of index]
      by (cases "other = snapshot") (auto simp: add_snapshot_def)
  qed
qed

end
