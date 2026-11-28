theory Protection_Step
  imports Protection_Data_Node Protection_Write_Index_Gen Protection_Cleanup
begin

section \<open>Protection under every step\<close>

text \<open>
  The preservation lemma of @{text protection_invariant} for every step of the system, and the frame lemma of the cleanup's delete.
\<close>

text \<open>A restore step changes only the restore records, which no clause mentions.\<close>

lemma restore_step_preserves_protection_invariant:
  assumes "protection_invariant state"
    and "restore_step state state'"
  shows "protection_invariant state'"
proof -
  from restore_step_records_only[OF assms(2)] obtain snapshot_records shard_records where
    "state' = state\<lparr>
      restore_snapshots_in_flight := snapshot_records,
      restore_shards_in_flight    := shard_records
    \<rparr>"
    by blast
  with assms(1) show ?thesis
    by (simp add: protection_invariant_def cleanup_blobs_removable_def cleanup_blobs_superseded_def
        protected_blobs_def finalize_protected_blobs_def existing_repository_data_def
        repository_data_at_def)
qed

theorem system_step_preserves_protection_invariant:
  assumes "generation_invariant state"
    and "integrity_invariant state"
    and "protection_invariant state"
    and "system_step state state'"
  shows "protection_invariant state'"
  using assms unfolding system_step_def
  by (blast intro:
      start_snapshot_preserves_protection_invariant
      start_snapshot_shard_preserves_protection_invariant
      read_shard_generation_preserves_protection_invariant
      write_shard_generation_blob_preserves_protection_invariant
      write_data_blob_preserves_protection_invariant
      write_shard_snapshot_blob_preserves_protection_invariant
      report_shard_generation_preserves_protection_invariant
      start_finalize_snapshot_preserves_protection_invariant
      get_repository_data_preserves_protection_invariant
      write_metadata_blob_preserves_protection_invariant
      start_write_index_gen_preserves_protection_invariant
      set_pending_generation_preserves_protection_invariant
      ensure_safe_generation_exists_preserves_protection_invariant
      mark_repo_corrupted_preserves_protection_invariant
      write_index_blob_preserves_protection_invariant
      write_index_latest_preserves_protection_invariant
      set_safe_generation_preserves_protection_invariant
      delete_old_metadata_blob_preserves_protection_invariant
      restore_step_preserves_protection_invariant)

text \<open>
  The delete of one blob of a cleanup changes the store and the cleanups, and nothing else. It
  leaves the root blob of the safe generation, and with it the data of the safe generation.
\<close>

lemma delete_old_metadata_blob_frame:
  assumes "protection_invariant state"
    and "delete_old_metadata_blob state state'"
  shows "repository_metadata state' = repository_metadata state"
    and "snapshots_in_progress state' = snapshots_in_progress state"
    and "shard_in_flight state' = shard_in_flight state"
    and "in_flight state' = in_flight state"
    and "finalized state' = finalized state"
    and "restore_snapshots_in_flight state' = restore_snapshots_in_flight state"
    and "restore_shards_in_flight state' = restore_shards_in_flight state"
    and "blob_store state' (Index_generation_blob (generation (repository_metadata state)))
         = blob_store state (Index_generation_blob (generation (repository_metadata state)))"
proof -
  from assms(2) obtain outstanding blob_name response repository_store' where
    cleanup: "Delete_old_metadata_blobs outstanding \<in> cleanup_in_flight state"
    and member: "blob_name \<in> outstanding"
    and deleted: "(response, repository_store')
                  \<in> delete_blobs_ignoring_if_not_exists {blob_name} (blob_store state)"
    and state': "state' = state\<lparr>
      blob_store        := repository_store',
      cleanup_in_flight := add_cleanup
                             (outstanding - {blob_name})
                             (cleanup_in_flight state - {Delete_old_metadata_blobs outstanding})
    \<rparr>"
    unfolding delete_old_metadata_blob_def by blast
  from assms(1) cleanup member have "blob_name \<notin> protected_blobs state"
    by (auto simp: protection_invariant_def cleanup_blobs_removable_def)
  with protected_blobs_root[of state] have "blob_name
      \<noteq> Index_generation_blob (generation (repository_metadata state))" by blast
  then show "blob_store state' (Index_generation_blob (generation (repository_metadata state)))
         = blob_store state (Index_generation_blob (generation (repository_metadata state)))"
    using delete_blobs_single[OF deleted] state' by simp
  show "repository_metadata state' = repository_metadata state" by (simp add: state')
  show "snapshots_in_progress state' = snapshots_in_progress state" by (simp add: state')
  show "shard_in_flight state' = shard_in_flight state" by (simp add: state')
  show "in_flight state' = in_flight state" by (simp add: state')
  show "finalized state' = finalized state" by (simp add: state')
  show "restore_snapshots_in_flight state' = restore_snapshots_in_flight state"
    by (simp add: state')
  show "restore_shards_in_flight state' = restore_shards_in_flight state" by (simp add: state')
qed

end
