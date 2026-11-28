theory Restore_Step
  imports Restore_Finalize_Extends Restore_Finalization_History Restore_In_Progress_Snapshots Restore_Later_Snapshots
begin

section \<open>The restore invariant is preserved by every step\<close>

theorem system_step_preserves_restore_invariant:
  assumes "generation_invariant state"
    and "integrity_invariant state"
    and "protection_invariant state"
    and "restore_invariant state"
    and "system_step state state'"
  shows "restore_invariant state'"
proof -
  have "integrity_invariant state'"
    using system_step_preserves_integrity_invariant[OF assms(1,2,3,5)] .
  then have no_overwrite: "\<not> blob_overwritten state'"
    by (simp add: integrity_invariant_def no_blob_overwrite_def)
  from assms(4) have
    records: "restore_snapshot_integrity state" "restore_shard_integrity state"
    and extends: "finalize_extends_repository state"
    and not_in_repository: "in_progress_not_in_repository state"
    and history: "finalization_history state"
    by (simp_all add: restore_invariant_def)
  show ?thesis
    using system_step_preserves_restore_records_integrity[OF assms(3,2) records assms(5) no_overwrite]
      system_step_preserves_finalization_history[OF assms(1,2) extends history assms(5)]
      system_step_preserves_finalize_extends_repository[OF assms(1,2) extends not_in_repository
        assms(5) no_overwrite assms(3)]
      system_step_preserves_in_progress_not_in_repository[OF assms(1,2,3) not_in_repository assms(5)
        no_overwrite]
    by (simp add: restore_invariant_def)
qed

subsection \<open>Every read of a restore finds its blob\<close>

text \<open>
  The blob the next step of a restore reads is present. The clauses say that the blobs a restore
  will read stay present, which is this statement for every position.
\<close>

lemma restore_snapshot_next_reads_present:
  assumes "restore_snapshot_integrity state"
    and "restore_record \<in> restore_snapshots_in_flight state"
  shows "restore_snapshot_next_reads restore_record \<subseteq> present_blobs (blob_store state)"
proof -
  from assms have "restorable_data
                       (blob_store state)
                       (snd (restore_snapshot_target restore_record))
                       (fst (restore_snapshot_target restore_record))"
    by (auto simp: restore_snapshot_integrity_def)
  then show ?thesis
    by (cases restore_record) (auto simp: restorable_data_def snapshot_references_def)
qed

lemma restore_shard_next_reads_present:
  assumes "restore_shard_integrity state"
    and "restore_record \<in> restore_shards_in_flight state"
  shows "restore_shard_next_reads restore_record \<subseteq> present_blobs (blob_store state)"
proof -
  from assms have "restore_shard_integrity_at state restore_record"
    by (auto simp: restore_shard_integrity_def)
  then show ?thesis
    by (cases restore_record)
       (auto simp: shard_snapshot_blob_ok_def present_blobs_def stored_data_blobs_def)
qed

end
