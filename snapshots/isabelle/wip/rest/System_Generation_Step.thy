theory System_Generation_Step
  imports "System_Generation_Links"
begin

section \<open>The register's generation under every step\<close>

text \<open>
  The link @{text link_register_safe} is kept by every step of the system, and the link
  @{text link_expected_safe} (a finalize or delete that has not yet written its root blob expects the
  safe generation) is defined and kept. Together they give @{text expected_is_register_generation}.
\<close>

lemma link_register_safe_step:
  assumes "system_guarantee sys" and "link_register_safe sys" and "system_step participants sys sys'"
  shows "link_register_safe sys'"
proof -
  have root_g: "root_guarantee (system_root sys) (root_view (system_common sys))"
    using assms(1) by (simp add: system_guarantee_def)
  have R_same: "Root_component \<notin> participants \<Longrightarrow>
      generation (system_metadata (system_common sys')) = generation (system_metadata (system_common sys))"
    by (simp add: system_step_frame_metadata[OF assms(3)])
  from assms(3) show ?thesis
  proof (cases rule: system_step.cases)
    case (sip_alone event sip_after)
    have S: "safe_generation sip_after = safe_generation (system_sip sys)"
      using sip_step_safe_cases[OF sip_alone(2)] sip_alone(3) by (auto simp: sip_local_event_def)
    have R: "generation (system_metadata (system_common sys')) = generation (system_metadata (system_common sys))"
      by (rule R_same) (use sip_alone(1) in simp)
    show ?thesis by (rule link_register_safe_transfer[OF assms(2) R]) (use sip_alone S in auto)
  next
    case (publish_snapshot_statuses snapshot_status_entry snapshot_status_index snapshot_status_shard snapshot_status_previous)
    have R: "generation (system_metadata (system_common sys')) = generation (system_metadata (system_common sys))"
      by (rule R_same) (use publish_snapshot_statuses(1) in simp)
    show ?thesis by (rule link_register_safe_transfer[OF assms(2) R]) (use publish_snapshot_statuses in auto)
  next
    case (shard_alone shard_after shared_after)
    have R: "generation (system_metadata (system_common sys')) = generation (system_metadata (system_common sys))"
      by (rule R_same) (use shard_alone(1) in simp)
    show ?thesis by (rule link_register_safe_transfer[OF assms(2) R]) (use shard_alone in auto)
  next
    case (root_alone root_after shared_after)
    have "generation (root_metadata shared_after)
          = generation (root_metadata (root_view (system_common sys)))"
      by (rule root_step_generation_stays[OF root_g root_alone(2)]) simp
    then have R: "generation (system_metadata (system_common sys')) = generation (system_metadata (system_common sys))"
      using root_alone(3) by (simp add: root_inject_def root_view_def)
    show ?thesis by (rule link_register_safe_transfer[OF assms(2) R]) (use root_alone in auto)
  next
    case (root_fault_alone root_after shared_after)
    have R: "generation (system_metadata (system_common sys')) = generation (system_metadata (system_common sys))"
      using root_fault_alone_step_metadata[OF root_fault_alone(2)] root_fault_alone(3)
      by (simp add: root_inject_def root_view_def)
    show ?thesis by (rule link_register_safe_transfer[OF assms(2) R]) (use root_fault_alone in auto)
  next
    case (finalize_alone finalize_after shared_after)
    have R: "generation (system_metadata (system_common sys')) = generation (system_metadata (system_common sys))"
      by (rule R_same) (use finalize_alone(1) in simp)
    show ?thesis by (rule link_register_safe_transfer[OF assms(2) R]) (use finalize_alone in auto)
  next
    case (delete_alone delete_after shared_after)
    note Q = delete_step_quiet[OF delete_alone(2), simplified]
    have R: "generation (system_metadata (system_common sys')) = generation (system_metadata (system_common sys))"
      by (rule R_same) (use delete_alone(1) in simp)
    show ?thesis by (rule link_register_safe_transfer[OF assms(2) R]) (use delete_alone Q in auto)
  next
    case (removal_alone removal_after shared_after)
    have R: "generation (system_metadata (system_common sys')) = generation (system_metadata (system_common sys))"
      by (rule R_same) (use removal_alone(1) in simp)
    show ?thesis by (rule link_register_safe_transfer[OF assms(2) R]) (use removal_alone in auto)
  next
    case (repository_cleanup_list old blobs containers removal_after)
    have R: "generation (system_metadata (system_common sys')) = generation (system_metadata (system_common sys))"
      by (rule R_same) (use repository_cleanup_list(1) in simp)
    show ?thesis by (rule link_register_safe_transfer[OF assms(2) R]) (use repository_cleanup_list in auto)
  next
    case (restore_alone restore_after shared_after)
    have R: "generation (system_metadata (system_common sys')) = generation (system_metadata (system_common sys))"
      by (rule R_same) (use restore_alone(1) in simp)
    show ?thesis by (rule link_register_safe_transfer[OF assms(2) R]) (use restore_alone in auto)
  next
    case (shard_result result shard_after shared_after sip_after)
    have S: "safe_generation sip_after = safe_generation (system_sip sys)"
      using sip_step_safe_cases[OF shard_result(3)] by simp
    have R: "generation (system_metadata (system_common sys')) = generation (system_metadata (system_common sys))"
      by (rule R_same) (use shard_result(1) in simp)
    show ?thesis by (rule link_register_safe_transfer[OF assms(2) R]) (use shard_result S in auto)
  next
    case (finalize_request request sip_after finalize_after)
    have S: "safe_generation sip_after = safe_generation (system_sip sys)"
      using sip_step_safe_cases[OF finalize_request(2)] by simp
    have R: "generation (system_metadata (system_common sys')) = generation (system_metadata (system_common sys))"
      by (rule R_same) (use finalize_request(1) in simp)
    show ?thesis by (rule link_register_safe_transfer[OF assms(2) R]) (use finalize_request S in auto)
  next
    case (finalize_write_failed failed_id finalize_after shared_after sip_after)
    have S: "safe_generation sip_after = safe_generation (system_sip sys)"
      using sip_step_safe_cases[OF finalize_write_failed(3)] by simp
    have R: "generation (system_metadata (system_common sys')) = generation (system_metadata (system_common sys))"
      by (rule R_same) (use finalize_write_failed(1) in simp)
    show ?thesis by (rule link_register_safe_transfer[OF assms(2) R]) (use finalize_write_failed S in auto)
  next
    case (root_fail_answer_finalize root_after snapshot_id expected existing new_data finalize_after sip_after)
    have S: "safe_generation sip_after = safe_generation (system_sip sys)"
      using sip_step_safe_cases[OF root_fail_answer_finalize(5)] by simp
    have R: "generation (system_metadata (system_common sys')) = generation (system_metadata (system_common sys))"
      using root_fail_answer_finalize by simp
    show ?thesis by (rule link_register_safe_transfer[OF assms(2) R]) (use root_fail_answer_finalize S in auto)
  next
    case (root_request_finalize request finalize_after root_after)
    have R: "generation (system_metadata (system_common sys')) = generation (system_metadata (system_common sys))"
      using root_request_finalize(4) by simp
    show ?thesis by (rule link_register_safe_transfer[OF assms(2) R]) (use root_request_finalize in auto)
  next
    case (root_publish_finalize new_generation root_after shared_after snapshot_id expected existing new_data
        finalize_after sip_after)
    have R: "generation (system_metadata (system_common sys')) = new_generation"
      using root_step_published[OF root_publish_finalize(2)] root_publish_finalize(6)
      by (simp add: root_inject_def)
    have S: "safe_generation sip_after = new_generation"
      using sip_step_finalize_done[OF root_publish_finalize(5)] .
    show ?thesis unfolding link_register_safe_def using R S root_publish_finalize(6) by simp
  next
    case (delete_request request sip_after delete_after)
    note Q = delete_step_quiet[OF delete_request(3), simplified]
    have S: "safe_generation sip_after = safe_generation (system_sip sys)"
      using sip_step_safe_cases[OF delete_request(2)] by simp
    have R: "generation (system_metadata (system_common sys')) = generation (system_metadata (system_common sys))"
      by (rule R_same) (use delete_request(1) in simp)
    show ?thesis by (rule link_register_safe_transfer[OF assms(2) R]) (use delete_request S Q in auto)
  next
    case (root_request_delete request delete_after root_after)
    note Q = delete_step_quiet[OF root_request_delete(2), simplified]
    have R: "generation (system_metadata (system_common sys')) = generation (system_metadata (system_common sys))"
      using root_request_delete(4) by simp
    show ?thesis by (rule link_register_safe_transfer[OF assms(2) R]) (use root_request_delete Q in auto)
  next
    case (root_publish_delete publish_generation root_after shared_after publish_run publish_rewrite publish_data delete_after publish_sip)
    have R: "generation (system_metadata (system_common sys')) = publish_generation"
      using root_step_published[OF root_publish_delete(2)] root_publish_delete(6)
      by (simp add: root_inject_def)
    have S: "safe_generation publish_sip = publish_generation"
      using sip_step_delete_published[OF root_publish_delete(5)] .
    show ?thesis unfolding link_register_safe_def using R S root_publish_delete(6) by simp
  next
    case (delete_report reported_generation reported_shards delete_after sip_after)
    have S: "safe_generation sip_after = safe_generation (system_sip sys)"
      using sip_step_safe_cases[OF delete_report(3)] by simp
    have R: "generation (system_metadata (system_common sys')) = generation (system_metadata (system_common sys))"
      by (rule R_same) (use delete_report(1) in simp)
    show ?thesis by (rule link_register_safe_transfer[OF assms(2) R]) (use delete_report S in auto)
  next
    case (finalize_list request finalize_after removal_after)
    have R: "generation (system_metadata (system_common sys')) = generation (system_metadata (system_common sys))"
      by (rule R_same) (use finalize_list(1) in simp)
    show ?thesis by (rule link_register_safe_transfer[OF assms(2) R]) (use finalize_list in auto)
  next
    case (delete_list request delete_after removal_after)
    note Q = delete_step_quiet[OF delete_list(2), simplified]
    have R: "generation (system_metadata (system_common sys')) = generation (system_metadata (system_common sys))"
      by (rule R_same) (use delete_list(1) in simp)
    show ?thesis by (rule link_register_safe_transfer[OF assms(2) R]) (use delete_list Q in auto)
  next
    case (restore_marker marker restore_after sip_after)
    have S: "safe_generation sip_after = safe_generation (system_sip sys)"
      using sip_step_safe_cases[OF restore_marker(3)] by simp
    have R: "generation (system_metadata (system_common sys')) = generation (system_metadata (system_common sys))"
      by (rule R_same) (use restore_marker(1) in simp)
    show ?thesis by (rule link_register_safe_transfer[OF assms(2) R]) (use restore_marker S in auto)
  next
    case (delete_write_failed key delete_after shared_after sip_after)
    have S: "safe_generation sip_after = safe_generation (system_sip sys)"
      using sip_step_safe_cases[OF delete_write_failed(3)] by simp
    have R: "generation (system_metadata (system_common sys')) = generation (system_metadata (system_common sys))"
      by (rule R_same) (use delete_write_failed(1) in simp)
    show ?thesis by (rule link_register_safe_transfer[OF assms(2) R]) (use delete_write_failed S in auto)
  next
    case (root_fail_answer_delete root_after run rewrite_map new_data delete_after sip_after)
    have S: "safe_generation sip_after = safe_generation (system_sip sys)"
      using sip_step_safe_cases[OF root_fail_answer_delete(5)] by simp
    have R: "generation (system_metadata (system_common sys')) = generation (system_metadata (system_common sys))"
      using root_fail_answer_delete by simp
    show ?thesis by (rule link_register_safe_transfer[OF assms(2) R]) (use root_fail_answer_delete S in auto)
  next
    case (root_resolve_adopt candidate repository_data root_after shared_after sip_after)
    from assms(1) have fault_g: "root_fault_guarantee (system_root sys) (root_view (system_common sys))"
      by (simp add: system_guarantee_def root_fault_guarantee_iff)
    from root_resolve_adopt_data[OF fault_g root_fault_step_resolved[OF root_resolve_adopt(2)]]
    have "generation (root_metadata shared_after) = candidate" by simp
    moreover from sip_step_root_resolved[OF root_resolve_adopt(3)] have "safe_generation sip_after = candidate" by simp
    ultimately show ?thesis
      using root_resolve_adopt(4) by (simp add: link_register_safe_def root_inject_def)
  next
    case master_takeover
    then show ?thesis using assms(2) by (auto simp: link_register_safe_def system_takeover_def)
    next
    case full_cluster_restart
    then show ?thesis using assms(2) by (auto simp: link_register_safe_def system_takeover_def)
  qed
qed


section \<open>A root write in flight has a requester\<close>

text \<open>
  The finalize or the delete that asked for a root write waits for the publication until the root
  protocol answers: an operation of the root protocol in flight has such a requester. So the
  adoption of a resolved generation, which moves the safe generation under a root write, never
  finds an operation that has not yet sent its write, and the position waiting for the publication
  is the one that the root answers with a failure.
\<close>

definition finalize_awaits :: "finalize_local \<Rightarrow> bool"
  where "finalize_awaits local =
    (\<exists>snapshot expected existing new_data.
       local = Some (Finalizer_Contract.Await_publication snapshot expected existing new_data))"

definition delete_awaits :: "delete_local \<Rightarrow> bool"
  where "delete_awaits local =
    (\<exists>run rewrite_map new_data.
       local = Some (Delete_Snapshots_Contract.Await_publication run rewrite_map new_data))"

lemma finalizer_fault_step_awaiting:
  assumes "finalizer_fault_step local shared event local' shared'"
  shows "(finalize_awaits local' \<longrightarrow> finalize_awaits local
                                   \<or> (\<exists>request. event = Some (Root_write_sent request)))
         \<and> (finalize_awaits local \<longrightarrow> \<not> finalize_awaits local'
              \<longrightarrow> (\<exists>result. event = Some (Root_published result)))
         \<and> (\<forall>request. event = Some (Root_write_sent request) \<longrightarrow> finalize_awaits local')"
proof -
  from assms consider (plain) "finalizer_step local shared event local' shared'"
    | (writing) snapshot where "event = Some (Finalize_failure_reported snapshot)"
    | (failed) "event = Some (Root_published Publish_failed)"
    unfolding finalizer_fault_step_def by blast
  then show ?thesis
  proof cases
    case plain
    from finalizer_step_shape[OF plain] show ?thesis
      by (elim disjE exE conjE) (auto simp: finalize_awaits_def)
  next
    case writing
    from finalizer_fault_step_failure_ends[OF assms[unfolded writing]] writing
      finalizer_fault_step_failure_writing[OF assms[unfolded writing]]
    show ?thesis by (auto simp: finalize_awaits_def)
  next
    case failed
    from finalizer_fault_step_publish_failed[OF assms[unfolded failed]] failed
    show ?thesis by (auto simp: finalize_awaits_def)
  qed
qed

lemma delete_fault_step_awaiting:
  assumes "delete_fault_step local shared event local' shared'"
  shows "(delete_awaits local' \<longrightarrow> delete_awaits local
                                 \<or> (\<exists>request. event = Some (Delete_write_sent request)))
         \<and> (delete_awaits local \<longrightarrow> \<not> delete_awaits local'
              \<longrightarrow> (\<exists>result preserved. event = Some (Delete_published result preserved)))
         \<and> (\<forall>request. event = Some (Delete_write_sent request) \<longrightarrow> delete_awaits local')"
proof -
  from assms consider (plain) "delete_step local shared event local' shared'"
    | (writing) key where "event = Some (Delete_reported Delete_failed)"
                          "delete_write_shard_generation_failed key local shared local' shared'"
    | (failed) preserved where "event = Some (Delete_published Publish_failed preserved)"
                               "delete_receive_publish_failed local shared local' shared'"
    unfolding delete_fault_step_def by blast
  then show ?thesis
  proof cases
    case plain
    then show ?thesis
      unfolding delete_step_def delete_list_root_blobs_def delete_read_old_data_def
        delete_list_index_containers_def delete_list_shard_def delete_read_shard_generation_def
        delete_write_shard_generation_def delete_start_def delete_send_write_index_gen_def
        delete_receive_published_def delete_report_done_def delete_emit_removal_list_def
      by (elim disjE exE conjE) (auto simp: delete_awaits_def)
  next
    case writing
    then show ?thesis
      by (auto simp: delete_write_shard_generation_failed_def delete_awaits_def)
  next
    case failed
    then show ?thesis by (auto simp: delete_receive_publish_failed_def delete_awaits_def)
  qed
qed

definition link_root_requested :: "system \<Rightarrow> bool"
  where "link_root_requested sys =
    (root_operation (system_root sys) \<noteq> None
     \<longrightarrow> finalize_awaits (system_finalize sys) \<or> delete_awaits (system_delete sys))"

lemma link_root_requested_initial:
  assumes "system_initial sys"
  shows "link_root_requested sys"
  using assms by (simp add: link_root_requested_def system_initial_def root_initial_def)

lemma link_root_requested_step:
  assumes "link_root_requested sys" and "system_step participants sys sys'"
  shows "link_root_requested sys'"
  using assms(2)
proof (cases rule: system_step.cases)
  case (root_alone root_after shared_after)
  have step: "root_fault_step
                  (system_root sys)
                  (root_view (system_common sys))
                  None
                  root_after
                  shared_after"
    unfolding root_fault_step_def using root_alone(2) by blast
  show ?thesis
  proof (cases "root_operation (system_root sys) = None")
    case True
    from root_fault_step_busy[OF step True] have "root_operation root_after = None" by simp
    with root_alone show ?thesis by (simp add: link_root_requested_def)
  next
    case False
    with assms(1) root_alone show ?thesis by (simp add: link_root_requested_def)
  qed
next
  case (root_fault_alone root_after shared_after)
  from root_fault_alone_step_busy[OF root_fault_alone(2)] assms(1) root_fault_alone
  show ?thesis by (auto simp: link_root_requested_def)
next
  case (finalize_alone finalize_after shared_after)
  have step: "finalizer_fault_step
                  (system_finalize sys)
                  (finalize_view (system_common sys))
                  None
                  finalize_after
                  shared_after"
    using finalize_alone(2) by (simp add: finalizer_fault_step_def)
  from finalizer_fault_step_awaiting[OF step] assms(1) finalize_alone
  show ?thesis by (auto simp: link_root_requested_def)
next
  case (delete_alone delete_after shared_after)
  have step: "delete_fault_step
                  (system_delete sys)
                  (delete_view (system_common sys))
                  None
                  delete_after
                  shared_after"
    using delete_alone(2) by (simp add: delete_fault_step_def)
  from delete_fault_step_awaiting[OF step] assms(1) delete_alone
  show ?thesis by (auto simp: link_root_requested_def)
next
  case (finalize_request request sip_after finalize_after)
  have step: "finalizer_fault_step
                  (system_finalize sys)
                  (finalize_view (system_common sys))
                  (Some (Finalize_requested request))
                  finalize_after
                  (finalize_view (system_common sys))"
    using finalize_request(3) by (simp add: finalizer_fault_step_def)
  from finalizer_fault_step_awaiting[OF step] assms(1) finalize_request
  show ?thesis by (auto simp: link_root_requested_def)
next
  case (finalize_write_failed snapshot_id finalize_after shared_after sip_after)
  from finalizer_fault_step_awaiting[OF finalize_write_failed(2)] assms(1) finalize_write_failed
  show ?thesis by (auto simp: link_root_requested_def)
next
  case (root_fail_answer_finalize root_after snapshot_id expected existing new_data finalize_after sip_after)
  from root_fault_step_answered[OF root_fail_answer_finalize(2)] root_fail_answer_finalize
  show ?thesis by (simp add: link_root_requested_def)
next
  case (delete_write_failed key delete_after shared_after sip_after)
  have step: "delete_fault_step
                  (system_delete sys)
                  (delete_view (system_common sys))
                  (Some (Delete_reported Delete_failed))
                  delete_after
                  shared_after"
    unfolding delete_fault_step_def using delete_write_failed(2) by blast
  from delete_fault_step_awaiting[OF step] assms(1) delete_write_failed
  show ?thesis by (auto simp: link_root_requested_def)
next
  case (root_fail_answer_delete root_after run rewrite_map new_data delete_after sip_after)
  from root_fault_step_answered[OF root_fail_answer_delete(2)] root_fail_answer_delete
  show ?thesis by (simp add: link_root_requested_def)
next
  case (root_resolve_adopt candidate repository_data root_after shared_after sip_after)
  from root_adopt_step_busy[OF root_fault_step_adopt[OF root_resolve_adopt(2)]] assms(1) root_resolve_adopt
  show ?thesis by (auto simp: link_root_requested_def)
next
  case (root_request_finalize request finalize_after root_after)
  have step: "finalizer_fault_step
                  (system_finalize sys)
                  (finalize_view (system_common sys))
                  (Some (Root_write_sent request))
                  finalize_after
                  (finalize_view (system_common sys))"
    using root_request_finalize(2) by (simp add: finalizer_fault_step_def)
  from finalizer_fault_step_awaiting[OF step] root_request_finalize
  show ?thesis by (auto simp: link_root_requested_def)
next
  case (root_publish_finalize new_generation root_after shared_after snapshot_id expected existing new_data
      finalize_after sip_after)
  have step: "root_fault_step
                  (system_root sys)
                  (root_view (system_common sys))
                  (Some (Root_answered (Published new_generation)))
                  root_after
                  shared_after"
    using root_publish_finalize(2) by (simp add: root_fault_step_def)
  from root_fault_step_answered[OF step] root_publish_finalize
  show ?thesis by (simp add: link_root_requested_def)
next
  case (delete_request request sip_after delete_after)
  have step: "delete_fault_step
                  (system_delete sys)
                  (delete_view (system_common sys))
                  (Some (Delete_requested request))
                  delete_after
                  (delete_view (system_common sys))"
    using delete_request(3) by (simp add: delete_fault_step_def)
  from delete_fault_step_awaiting[OF step] assms(1) delete_request
  show ?thesis by (auto simp: link_root_requested_def)
next
  case (root_request_delete request delete_after root_after)
  have step: "delete_fault_step
                  (system_delete sys)
                  (delete_view (system_common sys))
                  (Some (Delete_write_sent request))
                  delete_after
                  (delete_view (system_common sys))"
    using root_request_delete(2) by (simp add: delete_fault_step_def)
  from delete_fault_step_awaiting[OF step] root_request_delete
  show ?thesis by (auto simp: link_root_requested_def)
next
  case (root_publish_delete publish_generation root_after shared_after publish_run publish_rewrite publish_data
      delete_after publish_sip)
  have step: "root_fault_step
                  (system_root sys)
                  (root_view (system_common sys))
                  (Some (Root_answered (Published publish_generation)))
                  root_after
                  shared_after"
    using root_publish_delete(2) by (simp add: root_fault_step_def)
  from root_fault_step_answered[OF step] root_publish_delete
  show ?thesis by (simp add: link_root_requested_def)
next
  case (delete_report reported_generation reported_shards delete_after sip_after)
  have step: "delete_fault_step
                  (system_delete sys)
                  (delete_view (system_common sys))
                  (Some (Delete_reported (Delete_done reported_generation reported_shards)))
                  delete_after
                  (delete_view (system_common sys))"
    using delete_report(2) by (simp add: delete_fault_step_def)
  from delete_fault_step_awaiting[OF step] assms(1) delete_report
  show ?thesis by (auto simp: link_root_requested_def)
next
  case (finalize_list request finalize_after removal_after)
  have step: "finalizer_fault_step
                  (system_finalize sys)
                  (finalize_view (system_common sys))
                  (Some (Cleanup_emitted request))
                  finalize_after
                  (finalize_view (system_common sys))"
    using finalize_list(2) by (simp add: finalizer_fault_step_def)
  from finalizer_fault_step_awaiting[OF step] assms(1) finalize_list
  show ?thesis by (auto simp: link_root_requested_def)
next
  case (delete_list request delete_after removal_after)
  have step: "delete_fault_step
                  (system_delete sys)
                  (delete_view (system_common sys))
                  (Some (Removal_emitted request))
                  delete_after
                  (delete_view (system_common sys))"
    using delete_list(2) by (simp add: delete_fault_step_def)
  from delete_fault_step_awaiting[OF step] assms(1) delete_list
  show ?thesis by (auto simp: link_root_requested_def)
qed (use assms(1) in \<open>auto simp: link_root_requested_def\<close>)

section \<open>The generations the operations expect\<close>

text \<open>
  A finalize or a delete that has not yet sent its write expects the safe generation of the master:
  it started with it, and the master's safe generation moves only when the operation holding the
  write slot reports.
\<close>

definition link_expected_safe :: "system \<Rightarrow> bool"
  where "link_expected_safe sys =
    ((\<forall>position expected. system_finalize sys = Some position
        \<longrightarrow> finalize_position_expected position = Some expected
        \<longrightarrow> expected = safe_generation (system_sip sys))
     \<and> (\<forall>position expected. system_delete sys = Some position
        \<longrightarrow> delete_position_expected position = Some expected
        \<longrightarrow> expected = safe_generation (system_sip sys)))"

lemma link_expected_safe_initial:
  assumes "system_initial sys"
  shows "link_expected_safe sys"
  using assms by (simp add: link_expected_safe_def system_initial_def finalizer_initial_def delete_initial_def)

lemma finalizer_step_expected_safe:
  assumes "finalizer_step local shared event local' shared'"
    and "\<forall>snapshot_id expected request_results. event = Some (Finalize_requested (Finalize_start
                                                                                      snapshot_id
                                                                                      expected
                                                                                      request_results))
           \<longrightarrow> expected = current"
  shows "\<forall>position' expected. local' = Some position' \<longrightarrow> finalize_position_expected position' = Some expected
           \<longrightarrow> expected = current
             \<or> (\<exists>position. local = Some position
                           \<and> finalize_position_expected position = Some expected)"
  using finalizer_step_expected[OF assms(1)] assms(2) by blast

lemma delete_step_expected_safe:
  assumes "delete_step local shared event local' shared'"
    and "\<forall>targets expected. event = Some (Delete_requested (Delete_start targets expected))
           \<longrightarrow> expected = current"
  shows "\<forall>position' expected. local' = Some position' \<longrightarrow> delete_position_expected position' = Some expected
           \<longrightarrow> expected = current
             \<or> (\<exists>position. local = Some position \<and> delete_position_expected position = Some expected)"
  using delete_step_expected[OF assms(1)] assms(2) by blast

lemma link_expected_safe_transfer:
  assumes "link_expected_safe sys"
    and "safe_generation (system_sip sys') = safe_generation (system_sip sys)"
    and "\<forall>position' expected. system_finalize sys' = Some position'
           \<longrightarrow> finalize_position_expected position' = Some expected
           \<longrightarrow> expected = safe_generation (system_sip sys)
             \<or> (\<exists>position. system_finalize sys = Some position
                           \<and> finalize_position_expected position = Some expected)"
    and "\<forall>position' expected. system_delete sys' = Some position'
           \<longrightarrow> delete_position_expected position' = Some expected
           \<longrightarrow> expected = safe_generation (system_sip sys)
             \<or> (\<exists>position. system_delete sys = Some position
                           \<and> delete_position_expected position = Some expected)"
  shows "link_expected_safe sys'"
  using assms unfolding link_expected_safe_def by metis

lemma link_expected_safe_step:
  assumes "link_finalize_slot sys" and "link_delete_slot sys"
    and "link_expected_safe sys" and "system_step participants sys sys'" and "link_root_requested sys"
  shows "link_expected_safe sys'"
  using assms(4)
proof (cases rule: system_step.cases)
  case (sip_alone event sip_after)
  have S: "safe_generation sip_after = safe_generation (system_sip sys)"
    using sip_step_safe_cases[OF sip_alone(2)] sip_alone(3) by (auto simp: sip_local_event_def)
  show ?thesis by (rule link_expected_safe_transfer[OF assms(3)]) (use sip_alone S in auto)
next
  case (publish_snapshot_statuses snapshot_status_entry snapshot_status_index snapshot_status_shard snapshot_status_previous)
  show ?thesis by (rule link_expected_safe_transfer[OF assms(3)]) (use publish_snapshot_statuses in auto)
next
  case (shard_alone shard_after shared_after)
  show ?thesis by (rule link_expected_safe_transfer[OF assms(3)]) (use shard_alone in auto)
next
  case (root_alone root_after shared_after)
  show ?thesis by (rule link_expected_safe_transfer[OF assms(3)]) (use root_alone in auto)
next
  case (root_fault_alone root_after shared_after)
  show ?thesis by (rule link_expected_safe_transfer[OF assms(3)]) (use root_fault_alone in auto)
next
  case (finalize_alone finalize_after shared_after)
  note FX = finalizer_step_expected_safe[OF finalize_alone(2), of "safe_generation (system_sip sys)", simplified]
  show ?thesis by (rule link_expected_safe_transfer[OF assms(3)]) (use finalize_alone FX in auto)
next
  case (delete_alone delete_after shared_after)
  note DX = delete_step_expected_safe[OF delete_alone(2), of "safe_generation (system_sip sys)", simplified]
  show ?thesis by (rule link_expected_safe_transfer[OF assms(3)]) (use delete_alone DX in auto)
next
  case (removal_alone removal_after shared_after)
  show ?thesis by (rule link_expected_safe_transfer[OF assms(3)]) (use removal_alone in auto)
next
  case (repository_cleanup_list old blobs containers removal_after)
  show ?thesis by (rule link_expected_safe_transfer[OF assms(3)]) (use repository_cleanup_list in auto)
next
  case (restore_alone restore_after shared_after)
  show ?thesis by (rule link_expected_safe_transfer[OF assms(3)]) (use restore_alone in auto)
next
  case (shard_result result shard_after shared_after sip_after)
  have S: "safe_generation sip_after = safe_generation (system_sip sys)"
    using sip_step_safe_cases[OF shard_result(3)] by simp
  show ?thesis by (rule link_expected_safe_transfer[OF assms(3)]) (use shard_result S in auto)
next
  case (finalize_request request sip_after finalize_after)
  obtain snapshot_id expected request_results where request: "request = Finalize_start
                                                                            snapshot_id
                                                                            expected
                                                                            request_results"
    by (cases request)
  from sip_step_send_finalize[OF finalize_request(2)[unfolded request]]
  have S: "safe_generation sip_after = safe_generation (system_sip sys)" "expected = safe_generation (system_sip sys)"
    by simp_all
  note FX = finalizer_step_expected_safe[OF finalize_request(3), of "safe_generation (system_sip sys)"]
  have "\<forall>snapshot_id' expected' request_results'. Some (Finalize_requested request)
          = Some (Finalize_requested (Finalize_start snapshot_id' expected' request_results'))
          \<longrightarrow> expected' = safe_generation (system_sip sys)"
    using S(2) request by simp
  note FX' = FX[OF this]
  show ?thesis by (rule link_expected_safe_transfer[OF assms(3)]) (use finalize_request S FX' in auto)
next
  case (root_request_finalize request finalize_after root_after)
  note FX = finalizer_step_expected_safe[OF root_request_finalize(2), of "safe_generation (system_sip sys)", simplified]
  show ?thesis by (rule link_expected_safe_transfer[OF assms(3)]) (use root_request_finalize FX in auto)
next
  case (root_publish_finalize new_generation root_after shared_after snapshot_id expected0 existing new_data
      finalize_after sip_after)
  from finalizer_step_shape[OF root_publish_finalize(4)] root_publish_finalize(3)
  obtain cleanup_list where
    after: "finalize_after = Some (Emit_cleanup_list
                                       snapshot_id
                                       expected0
                                       existing
                                       new_data
                                       new_generation
                                       cleanup_list)"
    by auto
  have position: "system_finalize sys = Some (Finalizer_Contract.Await_publication
                                                  snapshot_id
                                                  expected0
                                                  existing
                                                  new_data)"
    using root_publish_finalize(3) .
  show ?thesis
    unfolding link_expected_safe_def
  proof (intro conjI allI impI)
    fix position2 expected
    assume "system_finalize sys' = Some position2" "finalize_position_expected position2 = Some expected"
    with after root_publish_finalize(6) show "expected = safe_generation (system_sip sys')"
      by (cases position2) auto
  next
    fix position2 expected
    assume "system_delete sys' = Some position2" "delete_position_expected position2 = Some expected"
    then have "system_delete sys = Some position2" "\<not> delete_position_emitting position2"
      using root_publish_finalize(6) delete_expected_not_emitting by auto
    from slots_exclusive[OF assms(1,2) position _ this]
    show "expected = safe_generation (system_sip sys')" by simp
  qed
next
  case (delete_request request sip_after delete_after)
  obtain targets expected where request: "request = Delete_start targets expected"
    by (cases request)
  from sip_step_send_delete[OF delete_request(2)[unfolded request]]
  have S: "safe_generation sip_after = safe_generation (system_sip sys)" "expected = safe_generation (system_sip sys)"
    by simp_all
  note DX = delete_step_expected_safe[OF delete_request(3), of "safe_generation (system_sip sys)"]
  have "\<forall>targets' expected'. Some (Delete_requested request)
          = Some (Delete_requested (Delete_start targets' expected'))
          \<longrightarrow> expected' = safe_generation (system_sip sys)"
    using S(2) request by simp
  note DX' = DX[OF this]
  show ?thesis by (rule link_expected_safe_transfer[OF assms(3)]) (use delete_request S DX' in auto)
next
  case (root_request_delete request delete_after root_after)
  note DX = delete_step_expected_safe[OF root_request_delete(2), of "safe_generation (system_sip sys)", simplified]
  show ?thesis by (rule link_expected_safe_transfer[OF assms(3)]) (use root_request_delete DX in auto)
next
  case (root_publish_delete publish_generation root_after shared_after publish_run publish_rewrite publish_data delete_after publish_sip)
  from delete_step_root_published[OF root_publish_delete(4)]
  obtain position' where after: "delete_after = Some position'" "delete_published position' = Some publish_generation"
    by blast
  have position: "system_delete sys = Some (Delete_Snapshots_Contract.Await_publication
                                                publish_run
                                                publish_rewrite
                                                publish_data)"
    using root_publish_delete(3) .
  show ?thesis
    unfolding link_expected_safe_def
  proof (intro conjI allI impI)
    fix position2 expected
    assume "system_finalize sys' = Some position2" "finalize_position_expected position2 = Some expected"
    then have "system_finalize sys = Some position2" "\<not> finalize_position_emitting position2"
      using root_publish_delete(6) finalize_expected_not_emitting by auto
    from slots_exclusive[OF assms(1,2) this position]
    show "expected = safe_generation (system_sip sys')" by simp
  next
    fix position2 expected
    assume "system_delete sys' = Some position2" "delete_position_expected position2 = Some expected"
    with after root_publish_delete(6) show "expected = safe_generation (system_sip sys')"
      by (cases position') auto
  qed
next
  case (delete_report reported_generation reported_shards delete_after sip_after)
  from delete_step_reported[OF delete_report(2)] obtain position position' where
    position: "system_delete sys = Some position" "\<not> delete_position_emitting position"
    and after: "delete_after = Some position'" "delete_position_expected position' = None"
    by blast
  have S: "safe_generation sip_after = safe_generation (system_sip sys)"
    using sip_step_safe_cases[OF delete_report(3)] by simp
  show ?thesis
    unfolding link_expected_safe_def
  proof (intro conjI allI impI)
    fix position2 expected
    assume "system_finalize sys' = Some position2" "finalize_position_expected position2 = Some expected"
    then have "system_finalize sys = Some position2" "\<not> finalize_position_emitting position2"
      using delete_report(4) finalize_expected_not_emitting by auto
    from slots_exclusive[OF assms(1,2) this position]
    show "expected = safe_generation (system_sip sys')" by simp
  next
    fix position2 expected
    assume "system_delete sys' = Some position2" "delete_position_expected position2 = Some expected"
    with after delete_report(4) show "expected = safe_generation (system_sip sys')" by simp
  qed
next
  case (finalize_write_failed failed_id finalize_after shared_after sip_after)
  have S: "safe_generation sip_after = safe_generation (system_sip sys)"
    using sip_step_safe_cases[OF finalize_write_failed(3)] by simp
  from finalize_write_failed have none: "finalize_after = None"
    using finalizer_fault_step_failure_ends by blast
  show ?thesis by (rule link_expected_safe_transfer[OF assms(3)]) (use finalize_write_failed S none in auto)
next
  case (root_fail_answer_finalize root_after snapshot_id expected existing new_data finalize_after sip_after)
  have S: "safe_generation sip_after = safe_generation (system_sip sys)"
    using sip_step_safe_cases[OF root_fail_answer_finalize(5)] by simp
  from root_fail_answer_finalize have none: "finalize_after = None"
    using finalizer_fault_step_publish_failed by blast
  show ?thesis by (rule link_expected_safe_transfer[OF assms(3)]) (use root_fail_answer_finalize S none in auto)
next
  case (finalize_list request finalize_after removal_after)
  note FX = finalizer_step_expected_safe[OF finalize_list(2), of "safe_generation (system_sip sys)", simplified]
  show ?thesis by (rule link_expected_safe_transfer[OF assms(3)]) (use finalize_list FX in auto)
next
  case (delete_list request delete_after removal_after)
  note DX = delete_step_expected_safe[OF delete_list(2), of "safe_generation (system_sip sys)", simplified]
  show ?thesis by (rule link_expected_safe_transfer[OF assms(3)]) (use delete_list DX in auto)
next
  case (restore_marker marker restore_after sip_after)
  have S: "safe_generation sip_after = safe_generation (system_sip sys)"
    using sip_step_safe_cases[OF restore_marker(3)] by simp
  show ?thesis by (rule link_expected_safe_transfer[OF assms(3)]) (use restore_marker S in auto)
next
  case (root_fail_answer_delete root_after run rewrite_map new_data delete_after sip_after)
  have S: "safe_generation sip_after = safe_generation (system_sip sys)"
    using sip_step_safe_cases[OF root_fail_answer_delete(5)] by simp
  from delete_fault_step_publish_failed[OF root_fail_answer_delete(4)]
  have none: "delete_after = None" by simp
  show ?thesis by (rule link_expected_safe_transfer[OF assms(3)]) (use root_fail_answer_delete S none in auto)
next
  case (delete_write_failed key delete_after shared_after sip_after)
  have S: "safe_generation sip_after = safe_generation (system_sip sys)"
    using sip_step_safe_cases[OF delete_write_failed(3)] by simp
  from dc_g3_failed_delete_ends[OF delete_write_failed(2)]
  have none: "delete_after = None" by simp
  show ?thesis by (rule link_expected_safe_transfer[OF assms(3)]) (use delete_write_failed S none in auto)
next
  case (root_resolve_adopt candidate repository_data root_after shared_after sip_after)
  from root_adopt_step_busy[OF root_fault_step_adopt[OF root_resolve_adopt(2)]] assms(5)
  have awaiting: "finalize_awaits (system_finalize sys) \<or> delete_awaits (system_delete sys)"
    by (simp add: link_root_requested_def)
  have F: "system_finalize sys' = system_finalize sys" and D: "system_delete sys' = system_delete sys"
    using root_resolve_adopt by simp_all
  from awaiting show ?thesis
  proof
    assume "finalize_awaits (system_finalize sys)"
    then obtain fs fe fx fn where fpos: "system_finalize sys
        = Some (Finalizer_Contract.Await_publication fs fe fx fn)"
      by (auto simp: finalize_awaits_def)
    show ?thesis unfolding link_expected_safe_def
    proof (intro conjI allI impI)
      fix position expected
      assume "system_finalize sys' = Some position" "finalize_position_expected position = Some expected"
      with F fpos show "expected = safe_generation (system_sip sys')" by simp
    next
      fix position expected
      assume "system_delete sys' = Some position" "delete_position_expected position = Some expected"
      then have "system_delete sys = Some position" "\<not> delete_position_emitting position"
        using D delete_expected_not_emitting by auto
      from slots_exclusive[OF assms(1,2) fpos _ this]
      show "expected = safe_generation (system_sip sys')" by simp
    qed
  next
    assume "delete_awaits (system_delete sys)"
    then obtain dr dm dn where dpos: "system_delete sys
        = Some (Delete_Snapshots_Contract.Await_publication dr dm dn)"
      by (auto simp: delete_awaits_def)
    show ?thesis unfolding link_expected_safe_def
    proof (intro conjI allI impI)
      fix position expected
      assume "system_finalize sys' = Some position" "finalize_position_expected position = Some expected"
      then have "system_finalize sys = Some position" "\<not> finalize_position_emitting position"
        using F finalize_expected_not_emitting by auto
      from slots_exclusive[OF assms(1,2) this dpos]
      show "expected = safe_generation (system_sip sys')" by simp
    next
      fix position expected
      assume "system_delete sys' = Some position" "delete_position_expected position = Some expected"
      with D dpos show "expected = safe_generation (system_sip sys')" by simp
    qed
  qed
next
  case master_takeover
  then show ?thesis using assms(3) by (auto simp: link_expected_safe_def system_takeover_def)
  next
  case full_cluster_restart
  then show ?thesis using assms(3) by (auto simp: link_expected_safe_def system_takeover_def)
qed

text \<open>
  The operations that have not sent their write expect the register's generation: the register
  holds the safe generation, since neither operation is at its report.
\<close>

lemma expected_is_register_generation:
  assumes "link_register_safe sys" and "link_expected_safe sys"
  shows "system_finalize sys = Some position \<Longrightarrow> finalize_position_expected position = Some expected
           \<Longrightarrow> expected = generation (system_metadata (system_common sys))"
    and "system_delete sys = Some delete_pos \<Longrightarrow> delete_position_expected delete_pos = Some expected
           \<Longrightarrow> expected = generation (system_metadata (system_common sys))"
  using assms by (auto simp: link_register_safe_def link_expected_safe_def)

end
