theory Integrity_Step
  imports Integrity_Write_Index_Gen
begin

section \<open>Preservation of the integrity invariant by every step\<close>

text \<open>A restore step changes only the restore records, which no clause mentions.\<close>

lemma restore_step_preserves_integrity_invariant:
  assumes "integrity_invariant state"
    and "restore_step state state'"
  shows "integrity_invariant state'"
proof -
  note same = restore_step_fields[OF assms(2)]
  have "operation_integrity state' = operation_integrity state"
    by (rule operation_integrity_cong[OF same(3) same(1) same(5)])
  moreover have "shard_snapshot_integrity state' = shard_snapshot_integrity state"
    by (rule shard_snapshot_integrity_cong[OF same(3) same(1) same(4)])
  moreover have "in_progress_integrity state' = in_progress_integrity state"
    by (rule in_progress_integrity_cong[OF same(3) same(1) same(6)])
  moreover have "blobs_typed state' = blobs_typed state"
    by (rule blobs_typed_cong[OF same(1)])
  moreover have "safe_generation_intact state' = safe_generation_intact state"
    by (rule safe_generation_intact_cong[OF same(1)]) (simp add: same(2))
  moreover have "generation_not_corrupted state' = generation_not_corrupted state"
    using same(2) by (simp add: generation_not_corrupted_def)
  moreover have "snapshot_blobs_owned state' = snapshot_blobs_owned state"
    using same by (simp add: snapshot_blobs_owned_def)
  moreover have "no_blob_overwrite state' = no_blob_overwrite state"
    using same(9) by (simp add: no_blob_overwrite_def)
  ultimately show ?thesis
    using assms(1) by (simp add: integrity_invariant_def)
qed

theorem system_step_preserves_integrity_invariant:
  assumes "generation_invariant state"
    and "integrity_invariant state"
    and "system_step state state'"
  shows "integrity_invariant state'"
proof -
  from assms(3) show ?thesis
    unfolding system_step_def
  proof (elim disjE)
    assume "start_snapshot state state'"
    then show ?thesis using assms(1,2) by (metis start_snapshot_preserves_integrity_invariant)
  next
    assume "start_snapshot_shard state state'"
    then show ?thesis using assms(1,2) by (metis start_snapshot_shard_preserves_integrity_invariant)
  next
    assume "read_shard_generation state state'"
    then show ?thesis using assms(1,2) by (metis read_shard_generation_preserves_integrity_invariant)
  next
    assume "write_shard_generation_blob state state'"
    then show ?thesis using assms(1,2) by (metis write_shard_generation_blob_preserves_integrity_invariant)
  next
    assume "write_data_blob state state'"
    then show ?thesis using assms(1,2) by (metis write_data_blob_preserves_integrity_invariant)
  next
    assume "write_shard_snapshot_blob state state'"
    then show ?thesis using assms(1,2) by (metis write_shard_snapshot_blob_preserves_integrity_invariant)
  next
    assume "report_shard_generation state state'"
    then show ?thesis using assms(1,2) by (metis report_shard_generation_preserves_integrity_invariant)
  next
    assume "start_finalize_snapshot state state'"
    then show ?thesis using assms(1,2) by (metis start_finalize_snapshot_preserves_integrity_invariant)
  next
    assume "get_repository_data state state'"
    then show ?thesis using assms(1,2) by (metis get_repository_data_preserves_integrity_invariant)
  next
    assume "write_metadata_blob state state'"
    then show ?thesis using assms(1,2) by (metis write_metadata_blob_preserves_integrity_invariant)
  next
    assume "start_write_index_gen state state'"
    then show ?thesis using assms(1,2) by (metis start_write_index_gen_preserves_integrity_invariant)
  next
    assume "set_pending_generation state state'"
    then show ?thesis using assms(1,2) by (metis set_pending_generation_preserves_integrity_invariant)
  next
    assume "ensure_safe_generation_exists state state'"
    then show ?thesis using assms(1,2) by (metis ensure_safe_generation_exists_preserves_integrity_invariant)
  next
    assume "mark_repo_corrupted state state'"
    then show ?thesis using assms(1,2) by (metis mark_repo_corrupted_preserves_integrity_invariant)
  next
    assume "write_index_blob state state'"
    then show ?thesis using assms(1,2) by (metis write_index_blob_preserves_integrity_invariant)
  next
    assume "write_index_latest state state'"
    then show ?thesis using assms(1,2) by (metis write_index_latest_preserves_integrity_invariant)
  next
    assume "set_safe_generation state state'"
    then show ?thesis using assms(1,2) by (metis set_safe_generation_preserves_integrity_invariant)
  next
    assume "restore_step state state'"
    then show ?thesis using assms(2) by (metis restore_step_preserves_integrity_invariant)
  qed
qed

end
