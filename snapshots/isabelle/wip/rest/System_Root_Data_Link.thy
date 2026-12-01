theory System_Root_Data_Link
  imports Snapshots_Base.System_Index_Growth
begin

section \<open>The data of the root operation in flight is the data an operation awaits\<close>

text \<open>
  The data of the root write in flight is the data of the finalize or the delete that awaits its publication (link_root_data), with its initial and step lemmas.
\<close>

text \<open>
  The write in flight of the root protocol carries the new data of the finalize or the delete that
  sent it, and that operation stays at its awaiting position until the write is answered.
\<close>

lemma root_step_data:
  assumes "root_protocol_step local shared event local' shared'"
    and "root_operation local' = Some op'" and "root_write_data op' = Some root_data"
  shows "(\<exists>op. root_operation local = Some op \<and> root_write_data op = Some root_data)
         \<or> (\<exists>expected. event = Some (Root_requested (Write_index_gen root_data expected)))"
  using assms
  unfolding root_protocol_step_def root_set_pending_generation_def root_ensure_safe_generation_exists_def
    root_mark_repo_corrupted_def root_write_index_blob_def root_start_write_index_gen_def
    root_set_safe_generation_def
  by (elim disjE exE conjE) (auto split: if_splits write_response.splits)

lemma root_step_answered:
  assumes "root_protocol_step local shared (Some (Root_answered result)) local' shared'"
  shows "root_operation local' = None"
  using assms
  unfolding root_protocol_step_def root_set_safe_generation_def
  by auto

lemma finalizer_await_leaves:
  assumes "finalizer_step local shared event local' shared'"
    and "local = Some (Finalizer_Contract.Await_publication snapshot_id expected existing new_data)"
  shows "\<exists>published. event = Some (Root_published (Published published))"
  using finalizer_step_shape[OF assms(1)] assms(2) by auto

lemma delete_await_leaves:
  assumes "delete_step local shared event local' shared'"
    and "local = Some (Delete_Snapshots_Contract.Await_publication run rewrite_map new_data)"
  shows "\<exists>published preserved. event = Some (Delete_published (Published published) preserved)"
  using assms
  unfolding delete_step_def delete_list_root_blobs_def delete_read_old_data_def
    delete_list_index_containers_def delete_list_shard_def delete_read_shard_generation_def
    delete_write_shard_generation_def delete_start_def delete_send_write_index_gen_def
    delete_receive_published_def delete_report_done_def delete_emit_removal_list_def
  by (elim disjE exE conjE) auto

definition link_root_data :: "system \<Rightarrow> bool"
  where "link_root_data sys =
    (\<forall>op data. root_operation (system_root sys) = Some op \<longrightarrow> root_write_data op = Some data
       \<longrightarrow> (\<exists>snapshot_id expected existing.
              system_finalize sys = Some (Finalizer_Contract.Await_publication
                                              snapshot_id
                                              expected
                                              existing
                                              data))
         \<or> (\<exists>run rewrite_map.
              system_delete sys = Some (Delete_Snapshots_Contract.Await_publication
                                            run
                                            rewrite_map
                                            data)))"

lemma link_root_data_initial:
  assumes "system_initial sys"
  shows "link_root_data sys"
  using assms by (simp add: link_root_data_def system_initial_def root_initial_def)

lemma finalizer_await_leaves_rule:
  "finalizer_step local shared event local' shared'
   \<Longrightarrow> local = Some (Finalizer_Contract.Await_publication snapshot_id expected existing new_data)
   \<Longrightarrow> \<exists>published. event = Some (Root_published (Published published))"
  by (rule finalizer_await_leaves)

lemma delete_await_leaves_rule:
  "delete_step local shared event local' shared'
   \<Longrightarrow> local = Some (Delete_Snapshots_Contract.Await_publication run rewrite_map new_data)
   \<Longrightarrow> \<exists>published preserved. event = Some (Delete_published (Published published) preserved)"
  by (rule delete_await_leaves)

lemma delete_write_sent_await:
  assumes "delete_step
               local
               shared
               (Some (Delete_write_sent (Write_index_gen data expected)))
               local'
               shared'"
  shows "\<exists>run rewrite_map.
           local' = Some (Delete_Snapshots_Contract.Await_publication run rewrite_map data)"
  using assms
  unfolding delete_step_def delete_send_write_index_gen_def
  by auto

lemma link_root_data_step:
  assumes "link_root_data sys" and "system_step participants sys sys'"
  shows "link_root_data sys'"
  using assms(2)
proof (cases rule: system_step.cases)
  case (sip_alone event sip_after)
  with assms(1) show ?thesis by (simp add: link_root_data_def)
next
  case (publish_snapshot_statuses snapshot_status_entry snapshot_status_index snapshot_status_shard snapshot_status_previous)
  with assms(1) show ?thesis by (simp add: link_root_data_def)
next
  case (shard_alone shard_after shared_after)
  with assms(1) show ?thesis by (simp add: link_root_data_def)
next
  case (removal_alone removal_after shared_after)
  with assms(1) show ?thesis by (simp add: link_root_data_def)
next
  case (repository_cleanup_list old blobs containers removal_after)
  with assms(1) show ?thesis by (simp add: link_root_data_def)
next
  case (restore_alone restore_after shared_after)
  with assms(1) show ?thesis by (simp add: link_root_data_def)
next
  case (shard_result result shard_after shared_after sip_after)
  with assms(1) show ?thesis by (simp add: link_root_data_def)
next
  case (restore_marker marker restore_after sip_after)
  with assms(1) show ?thesis by (simp add: link_root_data_def)
next
  case (root_fault_alone root_after shared_after)
  show ?thesis
    unfolding link_root_data_def
  proof (intro allI impI)
    fix op data
    assume op': "root_operation (system_root sys') = Some op" and data: "root_write_data op = Some data"
    from root_fault_alone_step_no_data[OF root_fault_alone(2)] root_fault_alone(3) op' data
    have landing: "root_late_landing
                       (system_root sys)
                       (root_view (system_common sys))
                       root_after
                       shared_after"
      by simp
    then have "root_operation root_after = root_operation (system_root sys)"
      by (auto simp: root_late_landing_def)
    with op' root_fault_alone(3) have "root_operation (system_root sys) = Some op" by simp
    from assms(1)[unfolded link_root_data_def] this data
    show "(\<exists>snapshot_id expected existing.
              system_finalize sys' = Some (Finalizer_Contract.Await_publication
                                               snapshot_id
                                               expected
                                               existing
                                               data))
          \<or> (\<exists>run rewrite_map.
                system_delete sys' = Some (Delete_Snapshots_Contract.Await_publication
                                               run
                                               rewrite_map
                                               data))"
      using root_fault_alone(3) by simp
  qed
  next
    case (root_resolve_adopt candidate repository_data root_after shared_after sip_after)
    show ?thesis
      unfolding link_root_data_def
    proof (intro allI impI)
      fix op data
      assume "root_operation (system_root sys') = Some op" and "root_write_data op = Some data"
      with root_adopt_step_no_data[OF root_fault_step_adopt[OF root_resolve_adopt(2)]] root_resolve_adopt(4)
      show "(\<exists>snapshot_id expected existing.
                system_finalize sys' = Some (Finalizer_Contract.Await_publication
                                                 snapshot_id
                                                 expected
                                                 existing
                                                 data))
            \<or> (\<exists>run rewrite_map.
                  system_delete sys' = Some (Delete_Snapshots_Contract.Await_publication
                                                 run
                                                 rewrite_map
                                                 data))"
        by simp
    qed
next
  case (root_alone root_after shared_after)
  show ?thesis
    unfolding link_root_data_def
  proof (intro allI impI)
    fix op data
    assume "root_operation (system_root sys') = Some op" and "root_write_data op = Some data"
    with root_step_data[OF root_alone(2)] root_alone(3)
    obtain op0 where "root_operation (system_root sys) = Some op0" "root_write_data op0 = Some data"
      by auto
    with assms(1) root_alone(3) show "(\<exists>snapshot_id expected existing.
              system_finalize sys' = Some (Finalizer_Contract.Await_publication
                                               snapshot_id
                                               expected
                                               existing
                                               data))
                                      \<or> (\<exists>run rewrite_map.
                                           system_delete sys' = Some (Delete_Snapshots_Contract.Await_publication
                                                                          run
                                                                          rewrite_map
                                                                          data))"
      by (auto simp: link_root_data_def)
  qed
next
  case (finalize_alone finalize_after shared_after)
  from assms(1) show ?thesis
    using finalize_alone finalizer_await_leaves_rule[OF finalize_alone(2)]
    by (auto simp: link_root_data_def)
next
  case (delete_alone delete_after shared_after)
  from assms(1) show ?thesis
    using delete_alone delete_await_leaves_rule[OF delete_alone(2)]
    by (auto simp: link_root_data_def)
next
  case (finalize_write_failed failed_id finalize_after shared_after sip_after)
  from finalize_write_failed have none: "finalize_after = None"
    using finalizer_fault_step_failure_ends by blast
  from finalizer_fault_step_failure_writing[OF finalize_write_failed(2)]
  have not_await: "\<And>snapshot_id expected existing new_data.
      system_finalize sys \<noteq> Some (Finalizer_Contract.Await_publication
                                      snapshot_id
                                      expected
                                      existing
                                      new_data)"
    by auto
  from assms(1) show ?thesis
    using finalize_write_failed none not_await by (auto simp: link_root_data_def)
next
  case (root_fail_answer_finalize root_after snapshot_id expected existing new_data finalize_after sip_after)
  have root_none: "root_operation root_after = None"
    using root_fault_step_answer_failed[OF root_fail_answer_finalize(2)] by simp
  show ?thesis
    unfolding link_root_data_def
  proof (intro allI impI)
    fix op data
    assume "root_operation (system_root sys') = Some op"
    with root_fail_answer_finalize root_none show "(\<exists>snapshot_id expected existing.
            system_finalize sys' = Some (Finalizer_Contract.Await_publication
                                             snapshot_id
                                             expected
                                             existing
                                             data))
                                                   \<or> (\<exists>run rewrite_map.
                                                         system_delete sys' = Some (Delete_Snapshots_Contract.Await_publication
                                                                                        run
                                                                                        rewrite_map
                                                                                        data))"
      by simp
  qed
next
  case (finalize_request request finalize_after sip_after)
  from assms(1) show ?thesis
    using finalize_request finalizer_await_leaves_rule[OF finalize_request(3)]
    by (auto simp: link_root_data_def)
next
  case (delete_request request delete_after sip_after)
  from assms(1) show ?thesis
    using delete_request delete_await_leaves_rule[OF delete_request(3)]
    by (auto simp: link_root_data_def)
next
  case (delete_report reported_generation reported_shards delete_after sip_after)
  from assms(1) show ?thesis
    using delete_report delete_await_leaves_rule[OF delete_report(2)]
    by (auto simp: link_root_data_def)
next
  case (finalize_list request finalize_after removal_after)
  from assms(1) show ?thesis
    using finalize_list finalizer_await_leaves_rule[OF finalize_list(2)]
    by (auto simp: link_root_data_def)
next
  case (delete_list request delete_after removal_after)
  from assms(1) show ?thesis
    using delete_list delete_await_leaves_rule[OF delete_list(2)]
    by (auto simp: link_root_data_def)
next
  case (root_request_finalize request finalize_after root_after)
  show ?thesis
    unfolding link_root_data_def
  proof (intro allI impI)
    fix op data
    assume "root_operation (system_root sys') = Some op" and "root_write_data op = Some data"
    with root_step_data[OF root_request_finalize(3)] root_request_finalize(4)
    consider (old) op0 where "root_operation (system_root sys) = Some op0" "root_write_data op0 = Some data"
      | (new) expected where "request = Write_index_gen data expected"
      by (cases request) auto
    then show "(\<exists>snapshot_id expected existing.
              system_finalize sys' = Some (Finalizer_Contract.Await_publication
                                               snapshot_id
                                               expected
                                               existing
                                               data))
               \<or> (\<exists>run rewrite_map.
                    system_delete sys' = Some (Delete_Snapshots_Contract.Await_publication
                                                   run
                                                   rewrite_map
                                                   data))"
    proof cases
      case old
      with assms(1) have "(\<exists>snapshot_id expected existing.
              system_finalize sys = Some (Finalizer_Contract.Await_publication
                                              snapshot_id
                                              expected
                                              existing
                                              data))
                          \<or> (\<exists>run rewrite_map.
                               system_delete sys = Some (Delete_Snapshots_Contract.Await_publication
                                                             run
                                                             rewrite_map
                                                             data))"
        by (auto simp: link_root_data_def)
      with root_request_finalize(2) finalizer_await_leaves_rule[OF root_request_finalize(2)] root_request_finalize(4)
      show ?thesis by auto
    next
      case new
      from root_request_finalize(2) new finalizer_step_shape[OF root_request_finalize(2)]
      show ?thesis using root_request_finalize(4) by auto
    qed
  qed
next
  case (root_request_delete request delete_after root_after)
  show ?thesis
    unfolding link_root_data_def
  proof (intro allI impI)
    fix op data
    assume "root_operation (system_root sys') = Some op" and "root_write_data op = Some data"
    with root_step_data[OF root_request_delete(3)] root_request_delete(4)
    consider (old) op0 where "root_operation (system_root sys) = Some op0" "root_write_data op0 = Some data"
      | (new) expected where "request = Write_index_gen data expected"
      by (cases request) auto
    then show "(\<exists>snapshot_id expected existing.
              system_finalize sys' = Some (Finalizer_Contract.Await_publication
                                               snapshot_id
                                               expected
                                               existing
                                               data))
               \<or> (\<exists>run rewrite_map.
                    system_delete sys' = Some (Delete_Snapshots_Contract.Await_publication
                                                   run
                                                   rewrite_map
                                                   data))"
    proof cases
      case old
      with assms(1) have "(\<exists>snapshot_id expected existing.
              system_finalize sys = Some (Finalizer_Contract.Await_publication
                                              snapshot_id
                                              expected
                                              existing
                                              data))
                          \<or> (\<exists>run rewrite_map.
                               system_delete sys = Some (Delete_Snapshots_Contract.Await_publication
                                                             run
                                                             rewrite_map
                                                             data))"
        by (auto simp: link_root_data_def)
      with root_request_delete(2) delete_await_leaves_rule[OF root_request_delete(2)] root_request_delete(4)
      show ?thesis by auto
    next
      case new
      from root_request_delete(2) new
      have "delete_step
                (system_delete sys)
                (delete_view (system_common sys))
                (Some (Delete_write_sent (Write_index_gen data expected)))
                delete_after
                (delete_view (system_common sys))" by simp
      from delete_write_sent_await[OF this] root_request_delete(4)
      show ?thesis by auto
    qed
  qed
next
  case (root_publish_finalize new_generation root_after shared_after snapshot_id expected existing new_data finalize_after sip_after)
  from root_step_answered[OF root_publish_finalize(2)] root_publish_finalize(6)
  show ?thesis by (auto simp: link_root_data_def)
next
  case (root_publish_delete publish_generation root_after delete_after publish_run publish_rewrite publish_data shared_after publish_sip)
  from root_step_answered[OF root_publish_delete(2)] root_publish_delete(6)
  show ?thesis by (auto simp: link_root_data_def)
next
  case (delete_write_failed key delete_after shared_after sip_after)
  from dc_g3_failed_delete_ends[OF delete_write_failed(2)]
  have none: "delete_after = None" by simp
  from delete_write_failed(2) have not_await: "\<And>run rewrite_map new_data.
      system_delete sys \<noteq> Some (Delete_Snapshots_Contract.Await_publication run rewrite_map new_data)"
    by (auto simp: delete_write_shard_generation_failed_def)
  from assms(1) show ?thesis
    using delete_write_failed none not_await by (auto simp: link_root_data_def)
next
  case (root_fail_answer_delete root_after run rewrite_map new_data delete_after sip_after)
  have root_none: "root_operation root_after = None"
    using root_fault_step_answer_failed[OF root_fail_answer_delete(2)] by simp
  show ?thesis
    unfolding link_root_data_def
  proof (intro allI impI)
    fix op data
    assume "root_operation (system_root sys') = Some op"
    with root_fail_answer_delete root_none show "(\<exists>snapshot_id expected existing.
            system_finalize sys' = Some (Finalizer_Contract.Await_publication
                                             snapshot_id
                                             expected
                                             existing
                                             data))
                                                 \<or> (\<exists>run rewrite_map.
                                                       system_delete sys' = Some (Delete_Snapshots_Contract.Await_publication
                                                                                      run
                                                                                      rewrite_map
                                                                                      data))"
      by simp
  qed
next
  case master_takeover
  then show ?thesis by (auto simp: link_root_data_def system_takeover_def)
  next
  case full_cluster_restart
  then show ?thesis by (auto simp: link_root_data_def system_takeover_def)
qed

end
