theory Safety
  imports System_Invariant
begin

section \<open>Safety theorems\<close>

text \<open>
  The generations a reader may use: the safe generation. A written but uncommitted pending
  generation is not yet readable by the elected master, which reads only the safe one.
\<close>

definition readable_generations :: "system_state \<Rightarrow> generation set"
  where "readable_generations state = {generation (repository_metadata state)}"

text \<open>Every generation a reader may use is intact.\<close>

theorem repository_never_corrupted:
  assumes "system.reachable state"
  shows "\<forall>readable_generation \<in> readable_generations state.
           intact (blob_store state) readable_generation"
  using reachable_system_invariant[OF assms]
  by (simp add: system_invariant_def integrity_invariant_def safe_generation_intact_def
      readable_generations_def)

text \<open>The corruption detector never fires: the safe generation is never the corrupted sentinel.\<close>

theorem repository_never_marked_corrupted:
  assumes "system.reachable state"
  shows "generation (repository_metadata state) \<noteq> corrupted_repo_gen"
  using reachable_system_invariant[OF assms]
  by (simp add: system_invariant_def integrity_invariant_def generation_not_corrupted_def)

text \<open>No create-if-absent write of an existing root blob is ever attempted.\<close>

theorem index_blobs_write_once:
  assumes "system.reachable state"
  shows "\<not> index_blob_written_twice state"
  using reachable_system_invariant[OF assms]
  by (simp add: system_invariant_def generation_invariant_def no_index_blob_overwrite_def)

text \<open>
  No blob is ever replaced: every write of a data node or of the master that may overwrite finds
  its target absent, so a blob that a readable generation references keeps the content it was written
  with. The one blob overwritten in place, @{text "index.latest"}, is never referenced.
\<close>

theorem blobs_never_overwritten:
  assumes "system.reachable state"
  shows "\<not> blob_overwritten state"
  using reachable_system_invariant[OF assms]
  by (simp add: system_invariant_def integrity_invariant_def no_blob_overwrite_def)

text \<open>The pending generation never falls below the safe one.\<close>

theorem pending_generation_at_least_generation:
  assumes "system.reachable state"
  shows "generation (repository_metadata state) \<le> pending_generation (repository_metadata state)"
  using reachable_system_invariant[OF assms]
  by (simp add: system_invariant_def generation_invariant_def generation_at_most_pending_def)

text \<open>
  A snapshot whose creation was acknowledged is restorable from then on, until a delete of it
  starts: it is in the data of the safe generation, which is intact, so every blob a restore of it
  reads is present. The statement is about the blobs. It does not say that a restore succeeds:
  version compatibility, metadata transformation and the allocation of the restored shards are
  outside it. @{const delete_started} is always empty, because deletes of snapshots are not modelled.
\<close>

theorem created_snapshot_restorable:
  assumes "system.reachable state"
    and "snapshot \<in> finalized state"
    and "snapshot \<notin> delete_started state"
  shows "restorable (blob_store state) (generation (repository_metadata state)) snapshot"
proof -
  note invariant = reachable_system_invariant[OF assms(1)]
  from invariant assms(2) obtain repository_data where
    read: "repository_data_at (blob_store state) (generation (repository_metadata state))
           = Some repository_data"
    and member: "snapshot \<in> snapshots repository_data"
    by (auto simp: system_invariant_def restore_invariant_def finalized_in_repository_def)
  from invariant have "intact (blob_store state) (generation (repository_metadata state))"
    and "\<forall>blob_name content. blob_store state blob_name = Some content
           \<longrightarrow> content_fits blob_name content"
    by (auto simp: system_invariant_def integrity_invariant_def safe_generation_intact_def
        blobs_typed_def)
  from intact_restorable[OF this(1) read member this(2)]
  show ?thesis .
qed

text \<open>
  Every read a restore performs succeeds: the blob that the next step of any restore in flight
  reads is present. This is what @{const restorable} guarantees. The same scope remark as for
  @{thm created_snapshot_restorable} applies.
\<close>

theorem restore_reads_succeed:
  assumes "system.reachable state"
  shows "\<forall>restore_record \<in> restore_snapshots_in_flight state.
           restore_snapshot_next_reads restore_record \<subseteq> present_blobs (blob_store state)"
    and "\<forall>restore_record \<in> restore_shards_in_flight state.
           restore_shard_next_reads restore_record \<subseteq> present_blobs (blob_store state)"
  using reachable_system_invariant[OF assms] restore_snapshot_next_reads_present
    restore_shard_next_reads_present
  by (auto simp: system_invariant_def restore_invariant_def)

end
