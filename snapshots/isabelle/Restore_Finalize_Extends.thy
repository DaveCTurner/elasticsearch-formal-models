theory Restore_Finalize_Extends
  imports Restore_Invariants
begin

section \<open>Finalized snapshots stay in the repository: the finalize in flight\<close>

text \<open>
  A finalize in flight writes data that holds every snapshot of the generation it was built on.
  This is the clause @{const finalize_extends_repository}, its preservation by every step, and the
  fact that only two rules change the safe generation or the set of finalized snapshots.
\<close>

subsection \<open>The finalize in flight never loses a snapshot\<close>

text \<open>The data a protocol position writes stays above the data it was built on, whatever is added to the store.\<close>

lemma protocol_extends_data_move:
  assumes "protocol_extends_data state snapshot position"
    and "store_extends (blob_store state) (blob_store state')"
    and "operation_repository_data position' = operation_repository_data position"
    and "expected_generation position' = expected_generation position"
    and "claimed_generation position' = claimed_generation position"
  shows "protocol_extends_data state' snapshot position'"
proof -
  have "\<And>repository_data. operation_repository_data position = Some repository_data
          \<Longrightarrow> snapshot \<in> snapshots repository_data
            \<and> (\<exists>existing. repository_data_at (blob_store state') (expected_generation position)
                           = Some existing
                          \<and> keeps_snapshots existing repository_data)"
  proof -
    fix repository_data
    assume "operation_repository_data position = Some repository_data"
    with assms(1) obtain existing where
      "snapshot \<in> snapshots repository_data"
      "repository_data_at (blob_store state) (expected_generation position) = Some existing"
      "keeps_snapshots existing repository_data"
      by (auto simp: protocol_extends_data_def)
    with repository_data_at_extends[OF assms(2)] show
      "snapshot \<in> snapshots repository_data
       \<and> (\<exists>existing. repository_data_at (blob_store state') (expected_generation position)
                      = Some existing
                     \<and> keeps_snapshots existing repository_data)"
      by blast
  qed
  moreover from assms(1,5) have "\<forall>new. claimed_generation position' = Some new \<longrightarrow> empty_repo_gen < new"
    by (simp add: protocol_extends_data_def)
  ultimately show ?thesis
    using assms(3,4) by (simp add: protocol_extends_data_def)
qed

lemma finalize_data_extends_extends:
  assumes "finalize_data_extends state operation"
    and "store_extends (blob_store state) (blob_store state')"
  shows "finalize_data_extends state' operation"
proof (cases operation)
  case (Write_index_gen snapshot protocol)
  with assms show ?thesis
    using protocol_extends_data_move[OF _ assms(2)] by simp
qed simp_all

text \<open>
  A step that leaves the master's record alone and extends the store preserves the clause. Every
  rule of a data node and every restore rule is such a step.
\<close>

lemma finalize_extends_repository_extends:
  assumes "finalize_extends_repository state"
    and "store_extends (blob_store state) (blob_store state')"
    and "in_flight state' = in_flight state"
  shows "finalize_extends_repository state'"
  using assms finalize_data_extends_extends
  unfolding finalize_extends_repository_def by metis

lemma start_finalize_snapshot_preserves_finalize_extends_repository:
  assumes "start_finalize_snapshot state state'"
  shows "finalize_extends_repository state'"
  using assms
  by (auto simp: start_finalize_snapshot_def finalize_extends_repository_def)

lemma get_repository_data_preserves_finalize_extends_repository:
  assumes "get_repository_data state state'"
  shows "finalize_extends_repository state'"
  using assms
  by (auto simp: get_repository_data_def finalize_extends_repository_def)

lemma write_metadata_blob_preserves_finalize_extends_repository:
  assumes "write_metadata_blob state state'"
  shows "finalize_extends_repository state'"
  using assms
  by (auto simp: write_metadata_blob_def finalize_extends_repository_def)

lemma mark_repo_corrupted_preserves_finalize_extends_repository:
  assumes "mark_repo_corrupted state state'"
  shows "finalize_extends_repository state'"
  using assms by (auto simp: mark_repo_corrupted_def finalize_extends_repository_def)

lemma set_safe_generation_preserves_finalize_extends_repository:
  assumes "set_safe_generation state state'"
  shows "finalize_extends_repository state'"
  using assms by (auto simp: set_safe_generation_def finalize_extends_repository_def)

text \<open>
  Once the finalize has its @{type repository_data}, it is the existing data of the expected
  generation with the snapshot added. The snapshot is in progress, so it is not in the existing
  data, which is the data of the safe generation, and the new data keeps each earlier snapshot.
\<close>

lemma start_write_index_gen_preserves_finalize_extends_repository:
  assumes "generation_invariant state"
    and "integrity_invariant state"
    and "in_progress_not_in_repository state"
    and "start_write_index_gen state state'"
  shows "finalize_extends_repository state'"
proof -
  from assms(4) obtain snapshot generations expected existing metas where
    in_flight: "in_flight state = Some (Write_metadata_blobs
                                            snapshot
                                            generations
                                            expected
                                            existing
                                            metas
                                            {})"
    and state': "state' = state\<lparr>
       in_flight := Some (Write_index_gen snapshot
                            (Set_pending_generation
                               (add_snapshot snapshot generations metas existing)
                               expected))
     \<rparr>"
    by (auto simp: start_write_index_gen_def)
  from assms(2) in_flight
  have existing: "repository_data_at (blob_store state) expected = Some existing"
    and progress: "snapshots_in_progress state snapshot \<noteq> None"
    by (auto simp: integrity_invariant_def operation_integrity_def in_progress_matches_def)
  from generation_invariant_operation[OF assms(1) in_flight]
  have "generation (repository_metadata state) = expected" by simp
  with assms(3) progress existing have "snapshot \<notin> snapshots existing"
    by (auto simp: in_progress_not_in_repository_def)
  from add_snapshot_keeps_snapshots[OF this, of generations metas] existing state'
  show ?thesis
    by (auto simp: finalize_extends_repository_def protocol_extends_data_def add_snapshot_def)
qed

lemma set_pending_generation_preserves_finalize_extends_repository:
  assumes "generation_invariant state"
    and "finalize_extends_repository state"
    and "set_pending_generation state state'"
  shows "finalize_extends_repository state'"
proof -
  from assms(3) obtain snapshot repository_data expected new metadata' where
    in_flight: "in_flight state = Some (Write_index_gen snapshot
                                          (Set_pending_generation repository_data expected))"
    and task: "(new, metadata') = set_pending_generation_task (repository_metadata state)"
    and state': "state' = state\<lparr>
      repository_metadata := metadata',
      in_flight           := Some (Write_index_gen snapshot
                                     (Ensure_safe_generation_exists repository_data expected new))
    \<rparr>"
    by (auto simp: set_pending_generation_def)
  from assms(1) task have "empty_repo_gen < new"
    by (auto simp: generation_invariant_def pending_at_least_empty_def set_pending_generation_task_def)
  with assms(2) in_flight state' show ?thesis
    by (auto simp: finalize_extends_repository_def protocol_extends_data_def)
qed

lemma ensure_safe_generation_exists_preserves_finalize_extends_repository:
  assumes "finalize_extends_repository state"
    and "ensure_safe_generation_exists state state'"
  shows "finalize_extends_repository state'"
proof -
  from assms(2) obtain snapshot repository_data expected new where
    in_flight: "in_flight state = Some (Write_index_gen snapshot
                                          (Ensure_safe_generation_exists
                                               repository_data
                                               expected
                                               new))"
    and store: "blob_store state' = blob_store state"
    and state': "state' = state\<lparr>
       in_flight := Some (Write_index_gen snapshot
                            (if expected = empty_repo_gen
                                \<or> blob_store state (Index_generation_blob expected) \<noteq> None
                             then Write_index_blob repository_data expected new
                             else Mark_repo_corrupted expected))
     \<rparr>"
    by (auto simp: ensure_safe_generation_exists_def blob_exists_def split: if_splits)
  from assms(1) in_flight
  have old: "protocol_extends_data
                 state
                 snapshot
                 (Ensure_safe_generation_exists repository_data expected new)"
    by (auto simp: finalize_extends_repository_def)
  have extends: "store_extends (blob_store state) (blob_store state')"
    using store by (simp add: store_extends_refl)
  have "protocol_extends_data
            state'
            snapshot
            (if expected = empty_repo_gen \<or> blob_store state (Index_generation_blob expected) \<noteq> None
             then Write_index_blob repository_data expected new
             else Mark_repo_corrupted expected)"
  proof (cases "expected = empty_repo_gen \<or> blob_store state (Index_generation_blob expected) \<noteq> None")
    case True
    from protocol_extends_data_move[OF old extends, of "Write_index_blob
                                                            repository_data
                                                            expected
                                                            new"]
    show ?thesis using True by simp
  next
    case False
    then show ?thesis by (simp add: protocol_extends_data_def)
  qed
  with state' show ?thesis by (simp add: finalize_extends_repository_def)
qed

lemma write_index_blob_preserves_finalize_extends_repository:
  assumes "finalize_extends_repository state"
    and "write_index_blob state state'"
  shows "finalize_extends_repository state'"
proof -
  from assms(2) obtain snapshot repository_data expected new response written_store where
    in_flight: "in_flight state = Some (Write_index_gen snapshot
                                          (Write_index_blob repository_data expected new))"
    and write_result: "(response, written_store) \<in> write_blob
                                                       True
                                                       (Index_generation_blob new)
                                                       (Repository_data_blob repository_data)
                                                       (blob_store state)"
    and state': "state' = state\<lparr>
      blob_store               := written_store,
      in_flight                := (case response of
                                     Write_succeeded \<Rightarrow>
                                       Some (Write_index_gen snapshot
                                               (Write_index_latest repository_data expected new))
                                   | Already_exists \<Rightarrow> None),
      index_blob_written_twice := (index_blob_written_twice state \<or> response = Already_exists),
      written_repository_data  := (case response of
                                    Write_succeeded \<Rightarrow>
                                      (written_repository_data state)(new \<mapsto> repository_data)
                                  | Already_exists \<Rightarrow> written_repository_data state)
    \<rparr>"
    by (auto simp: write_index_blob_def)
  have extends: "store_extends (blob_store state) (blob_store state')"
    using write_blob_store_extends[OF write_result] state' by simp
  from assms(1) in_flight
  have old: "protocol_extends_data state snapshot (Write_index_blob repository_data expected new)"
    by (auto simp: finalize_extends_repository_def)
  show ?thesis
    unfolding finalize_extends_repository_def
  proof (intro allI impI)
    fix operation
    assume "in_flight state' = Some operation"
    with state' have operation_is:
      "operation = Write_index_gen snapshot (Write_index_latest repository_data expected new)"
      by (auto split: write_response.splits)
    from protocol_extends_data_move[OF old extends, of "Write_index_latest
                                                            repository_data
                                                            expected
                                                            new"]
    show "finalize_data_extends state' operation"
      using operation_is by simp
  qed
qed

lemma write_index_latest_preserves_finalize_extends_repository:
  assumes "finalize_extends_repository state"
    and "write_index_latest state state'"
  shows "finalize_extends_repository state'"
proof -
  from assms(2) obtain snapshot repository_data expected new response written_store where
    in_flight: "in_flight state = Some (Write_index_gen snapshot
                                          (Write_index_latest repository_data expected new))"
    and write_result: "(response, written_store) \<in> write_blob
                                                       False
                                                       Index_latest_blob
                                                       (Index_latest_generation new)
                                                       (blob_store state)"
    and state': "state' = state\<lparr>
      blob_store := written_store,
      in_flight  := Some (Write_index_gen snapshot
                            (Set_safe_generation repository_data expected new))
    \<rparr>"
    by (auto simp: write_index_latest_def)
  have extends: "store_extends (blob_store state) (blob_store state')"
    using write_blob_store_extends[OF write_result] state' by simp
  from assms(1) in_flight
  have old: "protocol_extends_data state snapshot (Write_index_latest repository_data expected new)"
    by (auto simp: finalize_extends_repository_def)
  from protocol_extends_data_move[OF old extends, of "Set_safe_generation
                                                          repository_data
                                                          expected
                                                          new"]
  show ?thesis using state' by (auto simp: finalize_extends_repository_def)
qed

subsection \<open>Finalized snapshots stay in the repository\<close>

text \<open>
  Only two rules change the safe generation or the set of finalized snapshots: the last step of
  @{text writeIndexGen} and the corruption detector.
\<close>

lemma system_step_generation_finalized:
  assumes "system_step state state'"
    and "\<not> set_safe_generation state state'"
    and "\<not> mark_repo_corrupted state state'"
  shows "generation (repository_metadata state') = generation (repository_metadata state)"
    and "finalized state' = finalized state"
  using assms unfolding system_step_def
  by (auto simp: start_snapshot_def start_snapshot_shard_def read_shard_generation_def
      write_shard_generation_blob_def write_data_blob_def write_shard_snapshot_blob_def
      report_shard_generation_def start_finalize_snapshot_def get_repository_data_def
      write_metadata_blob_def start_write_index_gen_def set_pending_generation_def
      set_pending_generation_task_def ensure_safe_generation_exists_def write_index_blob_def
      write_index_latest_def restore_step_def start_restore_def read_snapshot_info_def
      read_global_metadata_def read_index_metadata_def start_restore_shards_def
      read_shard_snapshot_def read_data_blob_def delete_old_metadata_blob_def split: if_splits)

subsection \<open>The cleanup keeps the data a finalize was built on\<close>

text \<open>
  The cleanup's delete keeps the root blob of the safe generation, which is the generation the
  finalize in flight builds on, so the data it was built on is still read there.
\<close>

lemma delete_old_metadata_blob_preserves_finalize_extends_repository:
  assumes "generation_invariant state"
    and "protection_invariant state"
    and "finalize_extends_repository state"
    and "delete_old_metadata_blob state state'"
  shows "finalize_extends_repository state'"
proof -
  note frame = delete_old_metadata_blob_frame[OF assms(2,4)]
  show ?thesis
    unfolding finalize_extends_repository_def
  proof (intro allI impI)
    fix operation
    assume "in_flight state' = Some operation"
    with frame(4) have operation: "in_flight state = Some operation" by simp
    from assms(3) operation have old: "finalize_data_extends state operation"
      by (simp add: finalize_extends_repository_def)
    from generation_invariant_operation[OF assms(1) operation]
    have generation: "generation (repository_metadata state) = finalize_expected_generation operation"
      by simp
    show "finalize_data_extends state' operation"
    proof (cases operation)
      case (Write_index_gen snapshot protocol)
      with old generation frame(1,8) show ?thesis
        by (auto simp: protocol_extends_data_def repository_data_at_def split: if_splits)
    qed simp_all
  qed
qed

lemma system_step_preserves_finalize_extends_repository:
  assumes "generation_invariant state"
    and "integrity_invariant state"
    and "finalize_extends_repository state"
    and "in_progress_not_in_repository state"
    and "system_step state state'"
    and "\<not> blob_overwritten state'"
    and "protection_invariant state"
  shows "finalize_extends_repository state'"
proof (cases "delete_old_metadata_blob state state'")
  case True
  with assms(1,7,3) show ?thesis
    by (rule delete_old_metadata_blob_preserves_finalize_extends_repository)
next
  case not_delete: False
  note extends = system_step_store_extends[OF assms(5,6) not_delete]
  from assms(5) show ?thesis
    unfolding system_step_def
  proof (elim disjE)
    assume "start_snapshot state state'"
    then have "in_flight state' = in_flight state" by (auto simp: start_snapshot_def)
    then show ?thesis by (rule finalize_extends_repository_extends[OF assms(3) extends])
  next
    assume "start_snapshot_shard state state'"
    then have "in_flight state' = in_flight state" by (auto simp: start_snapshot_shard_def)
    then show ?thesis by (rule finalize_extends_repository_extends[OF assms(3) extends])
  next
    assume "read_shard_generation state state'"
    then have "in_flight state' = in_flight state" by (auto simp: read_shard_generation_def)
    then show ?thesis by (rule finalize_extends_repository_extends[OF assms(3) extends])
  next
    assume "write_shard_generation_blob state state'"
    then have "in_flight state' = in_flight state" by (auto simp: write_shard_generation_blob_def)
    then show ?thesis by (rule finalize_extends_repository_extends[OF assms(3) extends])
  next
    assume "write_data_blob state state'"
    then have "in_flight state' = in_flight state" by (auto simp: write_data_blob_def)
    then show ?thesis by (rule finalize_extends_repository_extends[OF assms(3) extends])
  next
    assume "write_shard_snapshot_blob state state'"
    then have "in_flight state' = in_flight state" by (auto simp: write_shard_snapshot_blob_def)
    then show ?thesis by (rule finalize_extends_repository_extends[OF assms(3) extends])
  next
    assume "report_shard_generation state state'"
    then have "in_flight state' = in_flight state" by (auto simp: report_shard_generation_def)
    then show ?thesis by (rule finalize_extends_repository_extends[OF assms(3) extends])
  next
    assume "start_finalize_snapshot state state'"
    then show ?thesis by (rule start_finalize_snapshot_preserves_finalize_extends_repository)
  next
    assume "get_repository_data state state'"
    then show ?thesis by (rule get_repository_data_preserves_finalize_extends_repository)
  next
    assume "write_metadata_blob state state'"
    then show ?thesis by (rule write_metadata_blob_preserves_finalize_extends_repository)
  next
    assume "start_write_index_gen state state'"
    then show ?thesis
      by (rule start_write_index_gen_preserves_finalize_extends_repository[OF assms(1,2,4)])
  next
    assume "set_pending_generation state state'"
    then show ?thesis
      by (rule set_pending_generation_preserves_finalize_extends_repository[OF assms(1,3)])
  next
    assume "ensure_safe_generation_exists state state'"
    then show ?thesis
      by (rule ensure_safe_generation_exists_preserves_finalize_extends_repository[OF assms(3)])
  next
    assume "mark_repo_corrupted state state'"
    then show ?thesis by (rule mark_repo_corrupted_preserves_finalize_extends_repository)
  next
    assume "write_index_blob state state'"
    then show ?thesis
      by (rule write_index_blob_preserves_finalize_extends_repository[OF assms(3)])
  next
    assume "write_index_latest state state'"
    then show ?thesis
      by (rule write_index_latest_preserves_finalize_extends_repository[OF assms(3)])
  next
    assume "set_safe_generation state state'"
    then show ?thesis by (rule set_safe_generation_preserves_finalize_extends_repository)
  next
    assume "delete_old_metadata_blob state state'"
    with not_delete show ?thesis by simp
  next
    assume "restore_step state state'"
    then have "in_flight state' = in_flight state" by (rule restore_step_fields)
    then show ?thesis by (rule finalize_extends_repository_extends[OF assms(3) extends])
  qed
qed

end
