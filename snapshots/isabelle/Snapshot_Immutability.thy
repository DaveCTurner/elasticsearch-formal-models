theory Snapshot_Immutability
  imports Snapshots.Shard_Generation_Steps
begin

section \<open>Snapshot immutability\<close>

text \<open>
  Once a snapshot is finalized, what it references never changes: the shards it records and the
  references of those shards are the same in the data of every generation written from its
  finalization on, and the blobs it names, which a restore reads, keep their content over a run.
  Restoring twice therefore reads the same blobs.

  The first statement is a clause of the invariant over the history of the root blobs, derived
  step by step from @{const keeps_snapshots}: the data a finalize writes keeps every snapshot of
  the data at the expected generation unchanged. The second is a statement about two states of a
  run, derived from the fact that no step changes a blob a restore reads once it is present
  (@{text blobs_never_overwritten}, and the cleanup removing none of them).
\<close>

subsection \<open>Definitions\<close>

text \<open>
  A snapshot is unchanged between two data: it records the same shards and its shards have the
  same references.
\<close>

definition snapshot_unchanged ::
  "repository_data \<Rightarrow> repository_data \<Rightarrow> snapshot_id \<Rightarrow> bool"
  where "snapshot_unchanged earlier later snapshot =
    (snapshot_shards later snapshot = snapshot_shards earlier snapshot
     \<and> snapshot_references later snapshot = snapshot_references earlier snapshot)"

text \<open>
  The data that a root blob written at a later generation holds keeps a snapshot unchanged, if it
  keeps the snapshots of the data it builds on. This is the step the clause below is built from.
\<close>

lemma keeps_snapshots_unchanged:
  assumes "keeps_snapshots earlier later"
    and "snapshot \<in> snapshots earlier"
  shows "snapshot_unchanged earlier later snapshot"
  using assms by (auto simp: keeps_snapshots_def snapshot_unchanged_def)

lemma snapshot_unchanged_trans:
  assumes "snapshot_unchanged first second snapshot"
    and "snapshot_unchanged second third snapshot"
  shows "snapshot_unchanged first third snapshot"
  using assms by (simp add: snapshot_unchanged_def)

text \<open>
  The blobs a snapshot names, which a restore of it reads: its root and index metadata blobs, its
  shard-level @{text "snap-"} blobs and the data blobs those list (@{const snapshot_blobs}). They
  are all of kinds a restore reads, and they are present when the snapshot is restorable.
\<close>

lemma snapshot_blobs_present:
  assumes "restorable_data repository_store repository_data snapshot"
  shows "snapshot_blobs repository_store repository_data snapshot \<subseteq> present_blobs repository_store"
    and "\<forall>blob_name \<in> snapshot_blobs repository_store repository_data snapshot.
           restore_read_blob blob_name"
proof -
  from assms have references: "snapshot_references repository_data snapshot \<subseteq> present_blobs repository_store"
    and shards: "\<And>index shard. (index, shard) \<in> snapshot_shards repository_data snapshot
                   \<Longrightarrow> shard_snapshot_blob_ok repository_store index shard snapshot"
    by (auto simp: restorable_data_def)
  have read: "\<And>root. root \<in> snapshot_references repository_data snapshot \<Longrightarrow> restore_read_blob root"
    by (auto simp: snapshot_references_def)
  have children: "\<And>root. root \<in> snapshot_references repository_data snapshot
                    \<Longrightarrow> blob_children repository_store root \<subseteq> present_blobs repository_store
                      \<and> (\<forall>child \<in> blob_children repository_store root. restore_read_blob child)"
  proof -
    fix root
    assume root: "root \<in> snapshot_references repository_data snapshot"
    show "blob_children repository_store root \<subseteq> present_blobs repository_store
          \<and> (\<forall>child \<in> blob_children repository_store root. restore_read_blob child)"
    proof (cases root)
      case (Shard_snapshot_blob index shard named)
      with root have named: "named = snapshot"
        and recorded: "(index, shard) \<in> snapshot_shards repository_data snapshot"
        by (auto simp: snapshot_references_def)
      from shard_snapshot_blob_ok_closure[OF shards[OF recorded]] named Shard_snapshot_blob
      have "blob_children repository_store root \<subseteq> present_blobs repository_store" by auto
      moreover have "\<forall>child \<in> blob_children repository_store root. restore_read_blob child"
        using blob_children_data_blob by fastforce
      ultimately show ?thesis by blast
    qed (use root in \<open>auto simp: blob_children_def snapshot_references_def\<close>)
  qed
  show "snapshot_blobs repository_store repository_data snapshot \<subseteq> present_blobs repository_store"
    using references children
    by (auto simp: snapshot_blobs_def blob_closure_def)
  show "\<forall>blob_name \<in> snapshot_blobs repository_store repository_data snapshot.
          restore_read_blob blob_name"
    using read children
    by (auto simp: snapshot_blobs_def blob_closure_def)
qed

subsection \<open>The clause\<close>

text \<open>
  A finalized snapshot has the data its root blob was first written with, at its finalization
  generation, and in the data of every generation written from then on it records the same shards
  with the same references. The clause is stated over the ghost history of the root blobs, so it
  covers the generations whose root blob the cleanup has deleted and the pending generation.
\<close>

definition finalized_snapshots_immutable :: "system_state \<Rightarrow> bool"
  where "finalized_snapshots_immutable state =
    (\<forall>snapshot finalization_gen.
       finalization_generations state snapshot = Some finalization_gen
       \<longrightarrow> (\<exists>finalization_data.
              written_repository_data state finalization_gen = Some finalization_data
              \<and> (\<forall>root_generation repository_data.
                    finalization_gen \<le> root_generation
                    \<longrightarrow> written_repository_data state root_generation = Some repository_data
                    \<longrightarrow> snapshot_unchanged finalization_data repository_data snapshot)))"

lemma finalized_snapshots_immutable_initial:
  "initial_state state \<Longrightarrow> finalized_snapshots_immutable state"
  by (simp add: initial_state_def finalized_snapshots_immutable_def)

end
