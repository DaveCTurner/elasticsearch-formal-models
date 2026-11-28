theory Restore_In_Progress_Snapshots
  imports Restore_Finalize_Extends
begin

section \<open>A snapshot in progress is not in the repository data\<close>

text \<open>
  The clause that no snapshot in progress is in the data of any written generation that a finalize
  could build on, and its preservation by every step.
\<close>

subsection \<open>A snapshot in progress is not in the repository data\<close>

text \<open>
  Only the start of a snapshot adds to the snapshots in progress, and only the last step of
  @{text writeIndexGen} changes the safe generation to data that holds the finalizing snapshot.
\<close>

lemma report_shard_success_task_domain:
  assumes "(succeeded, in_progress')
           = report_shard_success_task snapshot index shard reported in_progress"
    and "in_progress' other \<noteq> None"
  shows "in_progress other \<noteq> None"
  using assms
  by (auto simp: report_shard_success_task_def split: option.splits shard_snapshot_status.splits
      if_splits)

lemma system_step_in_progress_domain:
  assumes "system_step state state'"
    and "\<not> start_snapshot state state'"
    and "\<not> set_safe_generation state state'"
    and "snapshots_in_progress state' other \<noteq> None"
  shows "snapshots_in_progress state other \<noteq> None"
proof (cases "report_shard_generation state state'")
  case True
  then obtain snapshot index shard new succeeded where
    "(succeeded, snapshots_in_progress state')
     = report_shard_success_task
           snapshot
           index
           shard
           (Shard_generation new)
           (snapshots_in_progress state)"
    by (auto simp: report_shard_generation_def)
  from report_shard_success_task_domain[OF this assms(4)]
  show ?thesis .
next
  case False
  with assms(1,2,3) have "snapshots_in_progress state' = snapshots_in_progress state"
    unfolding system_step_def
    by (auto simp: start_snapshot_shard_def read_shard_generation_def
        write_shard_generation_blob_def write_data_blob_def write_shard_snapshot_blob_def
        start_finalize_snapshot_def get_repository_data_def
        write_metadata_blob_def start_write_index_gen_def set_pending_generation_def
        ensure_safe_generation_exists_def mark_repo_corrupted_def write_index_blob_def
        restore_step_def start_restore_def read_snapshot_info_def
        read_global_metadata_def read_index_metadata_def start_restore_shards_def
        read_shard_snapshot_def read_data_blob_def delete_old_metadata_blob_def split: if_splits)
  with assms(4) show ?thesis by simp
qed

lemma in_progress_not_in_repository_extends:
  assumes "in_progress_not_in_repository state"
    and "safe_generation_intact state"
    and "store_extends (blob_store state) (blob_store state')"
    and "generation (repository_metadata state') = generation (repository_metadata state)"
    and "\<And>snapshot. snapshots_in_progress state' snapshot \<noteq> None
            \<Longrightarrow> snapshots_in_progress state snapshot \<noteq> None"
  shows "in_progress_not_in_repository state'"
  unfolding in_progress_not_in_repository_def
proof (intro allI impI)
  fix snapshot repository_data
  assume progress: "snapshots_in_progress state' snapshot \<noteq> None"
    and read: "repository_data_at (blob_store state') (generation (repository_metadata state'))
               = Some repository_data"
  from assms(2) obtain old where
    old: "repository_data_at (blob_store state) (generation (repository_metadata state)) = Some old"
    by (auto simp: safe_generation_intact_def intact_def)
  from repository_data_at_extends[OF assms(3) old] read assms(4)
  have "repository_data = old" by simp
  with assms(1) old assms(5)[OF progress]
  show "snapshot_name_of snapshot \<notin> snapshot_name_of ` snapshots repository_data"
    by (auto simp: in_progress_not_in_repository_def)
qed

lemma start_snapshot_preserves_in_progress_not_in_repository:
  assumes "in_progress_not_in_repository state"
    and "start_snapshot state state'"
  shows "in_progress_not_in_repository state'"
proof -
  from assms(2) obtain snapshot shards repository_data in_progress' where
    empty: "\<forall>other. snapshots_in_progress state other = None"
    and read: "repository_data_at (blob_store state) (generation (repository_metadata state))
               = Some repository_data"
    and fresh: "snapshot_name_of snapshot \<notin> snapshot_name_of ` snapshots repository_data"
    and task: "(True, in_progress') = create_snapshot_task
                                          snapshot
                                          (initial_shard_statuses repository_data shards)
                                          (snapshots_in_progress state)"
    and state': "state' = state\<lparr>snapshots_in_progress := in_progress'\<rparr>"
    by (auto simp: start_snapshot_def)
  from task empty have in_progress': "\<And>other. in_progress' other \<noteq> None \<Longrightarrow> other = snapshot"
    by (auto simp: create_snapshot_task_def split: if_splits)
  show ?thesis
    unfolding in_progress_not_in_repository_def
  proof (intro allI impI)
    fix other data
    assume "snapshots_in_progress state' other \<noteq> None"
      and "repository_data_at (blob_store state') (generation (repository_metadata state'))
           = Some data"
    with state' in_progress' read fresh
    show "snapshot_name_of other \<notin> snapshot_name_of ` snapshots data" by auto
  qed
qed

lemma set_safe_generation_preserves_in_progress_not_in_repository:
  assumes "integrity_invariant state"
    and "in_progress_not_in_repository state"
    and "set_safe_generation state state'"
  shows "in_progress_not_in_repository state'"
proof -
  from assms(3) obtain snapshot repository_data expected new succeeded metadata' cleanups where
    in_flight: "in_flight state = Some (Write_index_gen snapshot
                                          (Set_safe_generation repository_data expected new))"
    and task: "(succeeded, metadata')
               = set_safe_generation_task expected new (repository_metadata state)"
    and state': "state' = state\<lparr>
      repository_metadata      := metadata',
      in_flight                := None,
      snapshots_in_progress    := (if succeeded
                                   then complete_snapshot_task snapshot (snapshots_in_progress state)
                                   else snapshots_in_progress state),
      finalized                := (if succeeded then insert snapshot (finalized state)
                                   else finalized state),
      finalization_generations := (if succeeded
                                then (finalization_generations state)(snapshot \<mapsto> new)
                                else finalization_generations state),
      cleanup_in_flight        := cleanups
    \<rparr>"
    by (auto simp: set_safe_generation_def)
  from assms(1) have single: "\<And>one other. snapshots_in_progress state one \<noteq> None
                                \<Longrightarrow> snapshots_in_progress state other \<noteq> None \<Longrightarrow> one = other"
    by (auto simp: integrity_invariant_def in_progress_integrity_def)
  from operation_integrity_in_progress[of state] assms(1) in_flight
  obtain statuses where "snapshots_in_progress state snapshot = Some statuses"
    by (auto simp: integrity_invariant_def operation_integrity_def finalize_integrity_def
        in_progress_matches_def dest: operation_integrity_in_progress)
  show ?thesis
  proof (cases succeeded)
    case False
    with task have "metadata' = repository_metadata state"
      by (auto simp: set_safe_generation_task_def split: if_splits)
    with False state' assms(2) show ?thesis by (simp add: in_progress_not_in_repository_def)
  next
    case True
    with state' have "snapshots_in_progress state' = (snapshots_in_progress state)(snapshot := None)"
      by (simp add: complete_snapshot_task_def)
    moreover have "\<And>other. other \<noteq> snapshot \<Longrightarrow> snapshots_in_progress state other = None"
    proof (rule ccontr)
      fix other
      assume "other \<noteq> snapshot" and "snapshots_in_progress state other \<noteq> None"
      with single \<open>snapshots_in_progress state snapshot = Some statuses\<close>
      show False by auto
    qed
    ultimately have "\<And>other. snapshots_in_progress state' other = None" by auto
    then show ?thesis by (simp add: in_progress_not_in_repository_def)
  qed
qed

lemma delete_old_metadata_blob_preserves_in_progress_not_in_repository:
  assumes "protection_invariant state"
    and "in_progress_not_in_repository state"
    and "delete_old_metadata_blob state state'"
  shows "in_progress_not_in_repository state'"
proof -
  note frame = delete_old_metadata_blob_frame[OF assms(1,3)]
  from assms(2) show ?thesis
    unfolding in_progress_not_in_repository_def
    using frame by (auto simp: repository_data_at_def split: if_splits)
qed

lemma system_step_preserves_in_progress_not_in_repository:
  assumes "generation_invariant state"
    and "integrity_invariant state"
    and "protection_invariant state"
    and "in_progress_not_in_repository state"
    and "system_step state state'"
    and "\<not> blob_overwritten state'"
  shows "in_progress_not_in_repository state'"
proof (cases "delete_old_metadata_blob state state'")
  case True
  with assms(3,4) show ?thesis
    by (rule delete_old_metadata_blob_preserves_in_progress_not_in_repository)
next
  case not_delete: False
  show ?thesis
  proof (cases "start_snapshot state state'")
    case True
    with assms(4) show ?thesis by (rule start_snapshot_preserves_in_progress_not_in_repository)
  next
    case False
    note not_start = False
    show ?thesis
    proof (cases "set_safe_generation state state'")
      case True
      with assms(2,4) show ?thesis
        by (rule set_safe_generation_preserves_in_progress_not_in_repository)
    next
      case False
      note not_set = False
      show ?thesis
      proof (cases "mark_repo_corrupted state state'")
        case True
        with assms(1,2) show ?thesis using mark_repo_corrupted_impossible by blast
      next
        case False
        from assms(2) have "safe_generation_intact state" by (simp add: integrity_invariant_def)
        from in_progress_not_in_repository_extends[OF assms(4) this
            system_step_store_extends[OF assms(5,6) not_delete]
            system_step_generation_finalized(1)[OF assms(5) not_set False]]
          system_step_in_progress_domain[OF assms(5) not_start not_set]
        show ?thesis by blast
      qed
    qed
  qed
qed

end
