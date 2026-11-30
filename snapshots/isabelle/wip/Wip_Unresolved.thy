theory Wip_Unresolved
  imports "Snapshots.System_Closure"
begin

lemma root_fault_step_pending_bound:
  assumes "root_fault_step local shared event local' shared'"
    and "pending_generation (root_metadata shared) \<le> generation (root_metadata shared) + 1"
    and "root_guarantee local shared"
  shows "pending_generation (root_metadata shared') \<le> generation (root_metadata shared') + 1"
  using assms
  unfolding root_fault_step_def root_protocol_step_def root_set_pending_generation_def
    root_ensure_safe_generation_exists_def root_mark_repo_corrupted_def root_write_index_blob_def
    root_start_write_index_gen_def root_set_safe_generation_def root_write_index_blob_failed_def
    root_start_resolution_def root_resolve_list_def root_resolve_read_def root_resolve_copy_def
    root_answer_publish_failed_def root_resolve_adopt_def
  by (elim disjE exE conjE)
     (auto simp: set_pending_generation_task_def set_safe_generation_task_def
        resolve_generation_task_def mark_repo_corrupted_task_def root_guarantee_def
        split: if_splits write_response.splits)

lemma root_fault_step_quiet:
  assumes "root_fault_step local shared event local' shared'"
    and "root_quiet_operation (root_operation local)"
    and "generation (root_metadata shared) < pending_generation (root_metadata shared)"
    and "\<forall>candidate repository_data. event \<noteq> Some (Root_resolved candidate repository_data)"
  shows "root_quiet_operation (root_operation local') \<and> root_metadata shared' = root_metadata shared"
  using assms
  unfolding root_fault_step_def root_protocol_step_def root_set_pending_generation_def
    root_ensure_safe_generation_exists_def root_mark_repo_corrupted_def root_write_index_blob_def
    root_start_write_index_gen_def root_set_safe_generation_def root_write_index_blob_failed_def
    root_start_resolution_def root_resolve_list_def root_resolve_read_def root_resolve_copy_def
    root_answer_publish_failed_def root_resolve_adopt_def root_quiet_operation_def
  by (elim disjE exE conjE) (auto split: option.splits)

lemma root_published_commit:
  assumes "root_protocol_step local shared (Some (Root_answered (Published new))) local' shared'"
  shows "\<exists>repository_data expected. root_operation local = Some (Commit_root repository_data expected new)"
  using assms
  by (auto simp: root_protocol_step_def root_set_safe_generation_def)


lemma root_protocol_fault_step: "root_protocol_step local shared event local' shared' \<Longrightarrow> root_fault_step local shared event local' shared'"
  by (simp add: root_fault_step_def)

lemma root_fault_step_unresolved:
  assumes "root_fault_step local shared event local' shared'"
    and "pending_generation (root_metadata shared) \<le> generation (root_metadata shared) + 1"
    and "root_guarantee local shared"
    and "\<forall>candidate repository_data. event \<noteq> Some (Root_resolved candidate repository_data)"
  shows "pending_generation (root_metadata shared') \<le> generation (root_metadata shared') + 1
         \<and> (generation (root_metadata shared) < pending_generation (root_metadata shared)
            \<and> root_quiet_operation (root_operation local)
            \<longrightarrow> generation (root_metadata shared') < pending_generation (root_metadata shared')
                \<and> root_quiet_operation (root_operation local'))"
  using root_fault_step_pending_bound[OF assms(1-3)] root_fault_step_quiet[OF assms(1) _ _ assms(4)]
  by auto

lemma system_step_unresolved_frame:
  assumes "system_step participants sys sys'" and "Root_component \<notin> participants"
  shows "system_unresolved sys' = system_unresolved sys"
  using assms by (cases rule: system_step.cases) auto

lemma link_unresolved_roots_step_basic:
  assumes guarantee: "system_guarantee sys" and roots: "link_unresolved_roots sys"
    and step: "system_step participants sys sys'"
  shows "pending_generation (system_metadata (system_common sys'))
           \<le> generation (system_metadata (system_common sys')) + 1
         \<and> (system_unresolved sys' \<noteq> {}
            \<longrightarrow> generation (system_metadata (system_common sys'))
                  < pending_generation (system_metadata (system_common sys'))
                \<and> root_quiet_operation (root_operation (system_root sys')))"
proof -
  from guarantee have rg: "root_guarantee (system_root sys) (root_view (system_common sys))"
    by (simp add: system_guarantee_def)
  from roots have b1: "pending_generation (system_metadata (system_common sys))
                         \<le> generation (system_metadata (system_common sys)) + 1"
    and b2: "system_unresolved sys \<noteq> {} \<longrightarrow> generation (system_metadata (system_common sys))
               < pending_generation (system_metadata (system_common sys))
             \<and> root_quiet_operation (root_operation (system_root sys))"
    by (simp_all add: link_unresolved_roots_def)
  have b1': "pending_generation (root_metadata (root_view (system_common sys)))
               \<le> generation (root_metadata (root_view (system_common sys))) + 1"
    using b1 by (simp add: root_view_def)
  show ?thesis
  proof (cases "Root_component \<in> participants")
    case False
    from system_step_frame_metadata[OF step False] system_step_frame_locals[OF step] False
      system_step_unresolved_frame[OF step False] b1 b2
    show ?thesis by simp
  next
    case True
    from step show ?thesis
    proof (cases rule: system_step.cases)
      case (root_alone root_after shared_after)
      from root_fault_step_unresolved[OF root_protocol_fault_step[OF root_alone(2)] b1' rg, simplified] root_alone b1 b2
      show ?thesis by (auto simp: root_inject_def root_view_def)
    next
      case (root_fault_alone root_after shared_after)
      have "root_fault_step (system_root sys) (root_view (system_common sys)) None root_after shared_after"
        using root_fault_alone(2) by (simp add: root_fault_step_def root_fault_alone_step_def)
      from root_fault_step_unresolved[OF this b1' rg, simplified] root_fault_alone b1 b2
      show ?thesis by (auto simp: root_inject_def root_view_def)
    next
      case (root_request_finalize request finalize_after root_after)
      from root_fault_step_unresolved[OF root_protocol_fault_step[OF root_request_finalize(3)] b1' rg, simplified] root_request_finalize b1 b2
      show ?thesis by (auto simp: root_view_def)
    next
      case (root_request_delete request delete_after root_after)
      from root_fault_step_unresolved[OF root_protocol_fault_step[OF root_request_delete(3)] b1' rg, simplified] root_request_delete b1 b2
      show ?thesis by (auto simp: root_view_def)
    next
      case (root_publish_finalize new_generation root_after shared_after snapshot_id expected existing new_data
          finalize_after sip_after)
      from root_published_commit[OF root_publish_finalize(2)] b2 root_publish_finalize
        root_fault_step_pending_bound[OF root_protocol_fault_step[OF root_publish_finalize(2)] b1' rg]
      show ?thesis by (auto simp: root_quiet_operation_def root_inject_def root_view_def)
    next
      case (root_publish_delete new_generation root_after shared_after run rewrite_map new_data delete_after sip_after)
      from root_published_commit[OF root_publish_delete(2)] b2 root_publish_delete
        root_fault_step_pending_bound[OF root_protocol_fault_step[OF root_publish_delete(2)] b1' rg]
      show ?thesis by (auto simp: root_quiet_operation_def root_inject_def root_view_def)
    next
      case (root_fail_answer_finalize root_after snapshot_id expected existing new_data finalize_after sip_after)
      from root_fault_step_answer_failed[OF root_fail_answer_finalize(2)] root_fail_answer_finalize b1 b2
      show ?thesis by (auto simp: root_view_def root_quiet_operation_def split: if_splits)
    next
      case (root_fail_answer_delete root_after run rewrite_map new_data delete_after sip_after)
      from root_fault_step_answer_failed[OF root_fail_answer_delete(2)] root_fail_answer_delete b1 b2
      show ?thesis by (auto simp: root_view_def root_quiet_operation_def split: if_splits)
    next
      case (root_resolve_adopt candidate repository_data root_after shared_after sip_after)
      from root_fault_step_adopt[OF root_resolve_adopt(2)] root_fault_step_pending_bound[OF root_resolve_adopt(2) b1' rg] b1 root_resolve_adopt
      show ?thesis by (auto simp: root_inject_def root_view_def root_adopt_step_def)
    qed (use True in auto)
  qed
qed


lemma root_fault_step_writing_stays:
  assumes "root_fault_step local shared event local' shared'"
    and "root_writing_operation (root_operation local)"
    and "root_guarantee local shared" and "root_guarantee local' shared'"
    and "\<forall>result. event \<noteq> Some (Root_answered result)"
    and "\<forall>candidate repository_data. event \<noteq> Some (Root_resolved candidate repository_data)"
  shows "root_writing_operation (root_operation local')"
  using assms
  unfolding root_fault_step_def root_protocol_step_def root_set_pending_generation_def
    root_ensure_safe_generation_exists_def root_mark_repo_corrupted_def root_write_index_blob_def
    root_start_write_index_gen_def root_set_safe_generation_def root_write_index_blob_failed_def
    root_start_resolution_def root_resolve_list_def root_resolve_read_def root_resolve_copy_def
    root_answer_publish_failed_def root_resolve_adopt_def root_writing_operation_def
  by (elim disjE exE conjE) (auto simp: root_guarantee_def split: option.splits if_splits write_response.splits)

lemma root_fault_step_new_blob_writing:
  assumes "root_fault_step local shared event local' shared'"
    and "root_store shared (Index_generation_blob root_generation) = None"
    and "root_store shared' (Index_generation_blob root_generation) \<noteq> None"
    and "root_operation local = Some operation" and "root_write_data operation = Some data"
    and "root_guarantee local' shared'"
  shows "root_writing_operation (root_operation local')"
  using assms
  unfolding root_fault_step_def root_protocol_step_def root_set_pending_generation_def
    root_ensure_safe_generation_exists_def root_mark_repo_corrupted_def root_write_index_blob_def
    root_start_write_index_gen_def root_set_safe_generation_def root_write_index_blob_failed_def
    root_start_resolution_def root_resolve_list_def root_resolve_read_def root_resolve_copy_def
    root_answer_publish_failed_def root_resolve_adopt_def root_writing_operation_def
  by (elim disjE exE conjE)
     (auto simp: root_guarantee_def split: option.splits if_splits write_response.splits dest: blob_exists_store)


lemma finalizer_fault_step_await_event:
  assumes "finalizer_fault_step local shared event local' shared'"
    and "local = Some (Finalizer_Contract.Await_publication snapshot_id expected existing new_data)"
  shows "\<exists>result. event = Some (Root_published result)"
proof -
  from assms(1) consider (plain) "finalizer_step local shared event local' shared'"
    | (writing) snapshot where "event = Some (Finalize_failure_reported snapshot)"
    | (failed) "event = Some (Root_published Publish_failed)"
    unfolding finalizer_fault_step_def by blast
  then show ?thesis
  proof cases
    case plain
    from finalizer_await_leaves[OF plain assms(2)] show ?thesis by blast
  next
    case writing
    from finalizer_fault_step_failure_writing[OF assms(1)[unfolded writing]] assms(2) show ?thesis by auto
  next
    case failed
    then show ?thesis by blast
  qed
qed

lemma delete_fault_step_await_event:
  assumes "delete_fault_step local shared event local' shared'"
    and "local = Some (Delete_Snapshots_Contract.Await_publication run rewrite_map new_data)"
  shows "\<exists>result preserved. event = Some (Delete_published result preserved)"
proof -
  from assms(1) consider (plain) "delete_step local shared event local' shared'"
    | (writing) key where "event = Some (Delete_reported Delete_failed)"
                          "delete_write_shard_generation_failed key local shared local' shared'"
    | (failed) preserved where "event = Some (Delete_published Publish_failed preserved)"
                               "delete_receive_publish_failed local shared local' shared'"
    unfolding delete_fault_step_def by blast
  then show ?thesis
  proof cases
    case plain
    from delete_await_leaves[OF plain assms(2)] show ?thesis by blast
  next
    case writing
    then show ?thesis using assms(2) by (auto simp: delete_write_shard_generation_failed_def)
  next
    case failed
    then show ?thesis by blast
  qed
qed


lemma system_step_await_stays:
  assumes "system_step participants sys sys'" and "Root_component \<notin> participants"
  shows "(\<forall>snapshot_id expected existing new_data.
            system_finalize sys = Some (Finalizer_Contract.Await_publication snapshot_id expected existing new_data)
            \<longrightarrow> system_finalize sys' = system_finalize sys)
         \<and> (\<forall>run rewrite_map new_data.
              system_delete sys = Some (Delete_Snapshots_Contract.Await_publication run rewrite_map new_data)
              \<longrightarrow> system_delete sys' = system_delete sys)"
  using assms
  by (cases rule: system_step.cases)
     (auto dest: finalizer_await_leaves finalizer_fault_step_await_event delete_await_leaves
        delete_fault_step_await_event simp: delete_write_shard_generation_failed_def)

end
