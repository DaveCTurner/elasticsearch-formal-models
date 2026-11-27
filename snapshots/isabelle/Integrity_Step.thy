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
  using assms unfolding system_step_def
  by (blast intro:
      start_snapshot_preserves_integrity_invariant
      start_snapshot_shard_preserves_integrity_invariant
      read_shard_generation_preserves_integrity_invariant
      write_shard_generation_blob_preserves_integrity_invariant
      write_data_blob_preserves_integrity_invariant
      write_shard_snapshot_blob_preserves_integrity_invariant
      report_shard_generation_preserves_integrity_invariant
      start_finalize_snapshot_preserves_integrity_invariant
      get_repository_data_preserves_integrity_invariant
      write_metadata_blob_preserves_integrity_invariant
      start_write_index_gen_preserves_integrity_invariant
      set_pending_generation_preserves_integrity_invariant
      ensure_safe_generation_exists_preserves_integrity_invariant
      mark_repo_corrupted_preserves_integrity_invariant
      write_index_blob_preserves_integrity_invariant
      write_index_latest_preserves_integrity_invariant
      set_safe_generation_preserves_integrity_invariant
      restore_step_preserves_integrity_invariant)

end
