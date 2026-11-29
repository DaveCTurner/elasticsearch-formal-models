theory System_Generation_Step
  imports System_Generation_Links
begin

section \<open>The register's generation under every step\<close>

lemma link_register_safe_step:
  assumes "system_guarantee sys" and "link_finalize_slot sys" and "link_delete_slot sys"
    and "link_register_safe sys" and "system_step participants sys sys'"
  shows "link_register_safe sys'"
proof -
  have root_g: "root_guarantee (system_root sys) (root_view (system_common sys))"
    using assms(1) by (simp add: system_guarantee_def)
  have R_same: "Root_component \<notin> participants \<Longrightarrow>
      generation (system_metadata (system_common sys')) = generation (system_metadata (system_common sys))"
    by (simp add: system_step_frame_metadata[OF assms(5)])
  from assms(5) show ?thesis
  proof (cases rule: system_step.cases)
    case (sip_alone event sip_after)
    have S: "safe_generation sip_after = safe_generation (system_sip sys)"
      using sip_step_safe_cases[OF sip_alone(2)] sip_alone(3) by (auto simp: sip_local_event_def)
    have R: "generation (system_metadata (system_common sys')) = generation (system_metadata (system_common sys))"
      by (rule R_same) (use sip_alone(1) in simp)
    show ?thesis by (rule link_register_safe_transfer[OF assms(4) R]) (use sip_alone S in auto)
  next
    case (publish_markers marker_entry marker_index marker_shard marker_previous)
    have R: "generation (system_metadata (system_common sys')) = generation (system_metadata (system_common sys))"
      by (rule R_same) (use publish_markers(1) in simp)
    show ?thesis by (rule link_register_safe_transfer[OF assms(4) R]) (use publish_markers in auto)
  next
    case (shard_alone shard_after shared_after)
    have R: "generation (system_metadata (system_common sys')) = generation (system_metadata (system_common sys))"
      by (rule R_same) (use shard_alone(1) in simp)
    show ?thesis by (rule link_register_safe_transfer[OF assms(4) R]) (use shard_alone in auto)
  next
    case (root_alone root_after shared_after)
    have "generation (root_metadata shared_after)
          = generation (root_metadata (root_view (system_common sys)))"
      by (rule root_step_generation_stays[OF root_g root_alone(2)]) simp
    then have R: "generation (system_metadata (system_common sys')) = generation (system_metadata (system_common sys))"
      using root_alone(3) by (simp add: root_inject_def root_view_def)
    show ?thesis by (rule link_register_safe_transfer[OF assms(4) R]) (use root_alone in auto)
  next
    case (finalize_alone finalize_after shared_after)
    note Q = finalizer_step_quiet[OF finalize_alone(2), simplified]
    have R: "generation (system_metadata (system_common sys')) = generation (system_metadata (system_common sys))"
      by (rule R_same) (use finalize_alone(1) in simp)
    show ?thesis by (rule link_register_safe_transfer[OF assms(4) R]) (use finalize_alone Q in auto)
  next
    case (delete_alone delete_after shared_after)
    note Q = delete_step_quiet[OF delete_alone(2), simplified]
    have R: "generation (system_metadata (system_common sys')) = generation (system_metadata (system_common sys))"
      by (rule R_same) (use delete_alone(1) in simp)
    show ?thesis by (rule link_register_safe_transfer[OF assms(4) R]) (use delete_alone Q in auto)
  next
    case (removal_alone removal_after shared_after)
    have R: "generation (system_metadata (system_common sys')) = generation (system_metadata (system_common sys))"
      by (rule R_same) (use removal_alone(1) in simp)
    show ?thesis by (rule link_register_safe_transfer[OF assms(4) R]) (use removal_alone in auto)
  next
    case (restore_alone restore_after shared_after)
    have R: "generation (system_metadata (system_common sys')) = generation (system_metadata (system_common sys))"
      by (rule R_same) (use restore_alone(1) in simp)
    show ?thesis by (rule link_register_safe_transfer[OF assms(4) R]) (use restore_alone in auto)
  next
    case (shard_result result shard_after shared_after sip_after)
    have S: "safe_generation sip_after = safe_generation (system_sip sys)"
      using sip_step_safe_cases[OF shard_result(3)] by simp
    have R: "generation (system_metadata (system_common sys')) = generation (system_metadata (system_common sys))"
      by (rule R_same) (use shard_result(1) in simp)
    show ?thesis by (rule link_register_safe_transfer[OF assms(4) R]) (use shard_result S in auto)
  next
    case (finalize_request request sip_after finalize_after)
    note Q = finalizer_step_quiet[OF finalize_request(3), simplified]
    have S: "safe_generation sip_after = safe_generation (system_sip sys)"
      using sip_step_safe_cases[OF finalize_request(2)] by simp
    have R: "generation (system_metadata (system_common sys')) = generation (system_metadata (system_common sys))"
      by (rule R_same) (use finalize_request(1) in simp)
    show ?thesis by (rule link_register_safe_transfer[OF assms(4) R]) (use finalize_request S Q in auto)
  next
    case (root_request_finalize request finalize_after root_after)
    note Q = finalizer_step_quiet[OF root_request_finalize(2), simplified]
    have R: "generation (system_metadata (system_common sys')) = generation (system_metadata (system_common sys))"
      using root_request_finalize(4) by simp
    show ?thesis by (rule link_register_safe_transfer[OF assms(4) R]) (use root_request_finalize Q in auto)
  next
    case (root_publish_finalize result root_after shared_after finalize_after)
    from finalizer_step_root_published[OF root_publish_finalize(3)]
    obtain published snapshot_id expected
      existing new_data position' where
      result: "result = Published published"
      and position: "system_finalize sys = Some (Finalizer_Contract.Await_publication
                                                     snapshot_id
                                                     expected
                                                     existing
                                                     new_data)"
      and after: "finalize_after = Some position'" and reported: "finalize_published position' = Some published"
      by blast
    from root_step_published[OF root_publish_finalize(2)[unfolded result]]
    have R: "generation (system_metadata (system_common sys')) = published"
      using root_publish_finalize(4) by (simp add: root_inject_def)
    show ?thesis
      unfolding link_register_safe_def
    proof (intro conjI allI impI)
      fix position reported'
      assume "system_finalize sys' = Some position" "finalize_published position = Some reported'"
      with after reported R root_publish_finalize(4)
      show "generation (system_metadata (system_common sys')) = reported'"
        by simp
    next
      fix position reported'
      assume "system_delete sys' = Some position" "delete_published position = Some reported'"
      then have "system_delete sys = Some position" "\<not> delete_position_emitting position"
        using root_publish_finalize(4) delete_published_not_emitting by auto
      from slots_exclusive[OF assms(2,3) position _ this]
      show "generation (system_metadata (system_common sys')) = reported'"
        by simp
    next
      assume "\<forall>position. system_finalize sys' = Some position \<longrightarrow> finalize_published position = None"
      with after reported root_publish_finalize(4)
      show "generation (system_metadata (system_common sys')) = safe_generation (system_sip sys')"
        by simp
    qed
  next
    case (finalize_report response finalize_after sip_after)
    obtain snapshot_id reported where resp: "response = Finalize_done snapshot_id reported"
      using finalizer_step_shape[OF finalize_report(2)] by (cases response) auto
    from finalizer_step_reported[OF finalize_report(2)[unfolded resp]]
    obtain position position' where
      position: "system_finalize sys = Some position" "finalize_published position = Some reported"
      "\<not> finalize_position_emitting position"
      and after: "finalize_after = Some position'" "finalize_published position' = None"
      by blast
    from sip_step_finalize_done[OF finalize_report(3)[unfolded resp]]
    have S: "safe_generation sip_after = reported" .
    have R: "generation (system_metadata (system_common sys')) = generation (system_metadata (system_common sys))"
      by (rule R_same) (use finalize_report(1) in simp)
    from assms(4) position have R2: "generation (system_metadata (system_common sys)) = reported"
      by (simp add: link_register_safe_def)
    show ?thesis
      unfolding link_register_safe_def
    proof (intro conjI allI impI)
      fix position2 reported'
      assume "system_finalize sys' = Some position2" "finalize_published position2 = Some reported'"
      with after finalize_report(4) show "generation (system_metadata (system_common sys')) = reported'" by simp
    next
      fix position2 reported'
      assume "system_delete sys' = Some position2" "delete_published position2 = Some reported'"
      then have "system_delete sys = Some position2" "\<not> delete_position_emitting position2"
        using finalize_report(4) delete_published_not_emitting by auto
      from slots_exclusive[OF assms(2,3) position(1) position(3) this]
      show "generation (system_metadata (system_common sys')) = reported'" by simp
    next
      assume "\<forall>position. system_finalize sys' = Some position \<longrightarrow> finalize_published position = None"
      with R R2 S finalize_report(4) show "generation (system_metadata (system_common sys')) = safe_generation (system_sip sys')"
        by simp
    qed
  next
    case (delete_request request sip_after delete_after)
    note Q = delete_step_quiet[OF delete_request(3), simplified]
    have S: "safe_generation sip_after = safe_generation (system_sip sys)"
      using sip_step_safe_cases[OF delete_request(2)] by simp
    have R: "generation (system_metadata (system_common sys')) = generation (system_metadata (system_common sys))"
      by (rule R_same) (use delete_request(1) in simp)
    show ?thesis by (rule link_register_safe_transfer[OF assms(4) R]) (use delete_request S Q in auto)
  next
    case (root_request_delete request delete_after root_after)
    note Q = delete_step_quiet[OF root_request_delete(2), simplified]
    have R: "generation (system_metadata (system_common sys')) = generation (system_metadata (system_common sys))"
      using root_request_delete(4) by simp
    show ?thesis by (rule link_register_safe_transfer[OF assms(4) R]) (use root_request_delete Q in auto)
  next
    case (root_publish_delete result root_after shared_after delete_after)
    from delete_step_root_published[OF root_publish_delete(3)]
    obtain published run rewrite_map new_data position' where
      result: "result = Published published"
      and position: "system_delete sys = Some (Delete_Snapshots_Contract.Await_publication
                                                   run
                                                   rewrite_map
                                                   new_data)"
      and after: "delete_after = Some position'" and reported: "delete_published position' = Some published"
      by blast
    from root_step_published[OF root_publish_delete(2)[unfolded result]]
    have R: "generation (system_metadata (system_common sys')) = published"
      using root_publish_delete(4) by (simp add: root_inject_def)
    show ?thesis
      unfolding link_register_safe_def
    proof (intro conjI allI impI)
      fix position reported'
      assume "system_finalize sys' = Some position" "finalize_published position = Some reported'"
      then have "system_finalize sys = Some position" "\<not> finalize_position_emitting position"
        using root_publish_delete(4) finalize_published_not_emitting by auto
      from slots_exclusive[OF assms(2,3) this(1) this(2) position]
      show "generation (system_metadata (system_common sys')) = reported'"
        by simp
    next
      fix position reported'
      assume "system_delete sys' = Some position" "delete_published position = Some reported'"
      with after reported R root_publish_delete(4)
      show "generation (system_metadata (system_common sys')) = reported'"
        by simp
    next
      assume "\<forall>position. system_finalize sys' = Some position \<longrightarrow> finalize_published position = None"
        and "\<forall>position. system_delete sys' = Some position \<longrightarrow> delete_published position = None"
      with after reported root_publish_delete(4) show "generation (system_metadata (system_common sys')) = safe_generation (system_sip sys')"
        by simp
    qed
  next
    case (delete_report reported_generation reported_shards delete_after sip_after)
    from delete_step_reported[OF delete_report(2)]
    obtain position position' where
      position: "system_delete sys = Some position" "delete_published position = Some reported_generation"
      "\<not> delete_position_emitting position"
      and after: "delete_after = Some position'" "delete_published position' = None"
      by blast
    from sip_step_delete_done[OF delete_report(3)]
    have S: "safe_generation sip_after = reported_generation" .
    have R: "generation (system_metadata (system_common sys')) = generation (system_metadata (system_common sys))"
      by (rule R_same) (use delete_report(1) in simp)
    from assms(4) position have R2: "generation (system_metadata (system_common sys)) = reported_generation"
      by (simp add: link_register_safe_def)
    show ?thesis
      unfolding link_register_safe_def
    proof (intro conjI allI impI)
      fix position2 reported'
      assume "system_finalize sys' = Some position2" "finalize_published position2 = Some reported'"
      then have "system_finalize sys = Some position2" "\<not> finalize_position_emitting position2"
        using delete_report(4) finalize_published_not_emitting by auto
      from slots_exclusive[OF assms(2,3) this(1) this(2) position(1) position(3)]
      show "generation (system_metadata (system_common sys')) = reported'" by simp
    next
      fix position2 reported'
      assume "system_delete sys' = Some position2" "delete_published position2 = Some reported'"
      with after delete_report(4) show "generation (system_metadata (system_common sys')) = reported'" by simp
    next
      assume "\<forall>position. system_finalize sys' = Some position \<longrightarrow> finalize_published position = None"
        and "\<forall>position. system_delete sys' = Some position \<longrightarrow> delete_published position = None"
      with R R2 S delete_report(4) show "generation (system_metadata (system_common sys')) = safe_generation (system_sip sys')"
        by simp
    qed
  next
    case (finalize_list request finalize_after removal_after)
    note Q = finalizer_step_quiet[OF finalize_list(2), simplified]
    have R: "generation (system_metadata (system_common sys')) = generation (system_metadata (system_common sys))"
      by (rule R_same) (use finalize_list(1) in simp)
    show ?thesis by (rule link_register_safe_transfer[OF assms(4) R]) (use finalize_list Q in auto)
  next
    case (delete_list request delete_after removal_after)
    note Q = delete_step_quiet[OF delete_list(2), simplified]
    have R: "generation (system_metadata (system_common sys')) = generation (system_metadata (system_common sys))"
      by (rule R_same) (use delete_list(1) in simp)
    show ?thesis by (rule link_register_safe_transfer[OF assms(4) R]) (use delete_list Q in auto)
  next
    case (restore_marker marker restore_after sip_after)
    have S: "safe_generation sip_after = safe_generation (system_sip sys)"
      using sip_step_safe_cases[OF restore_marker(3)] by simp
    have R: "generation (system_metadata (system_common sys')) = generation (system_metadata (system_common sys))"
      by (rule R_same) (use restore_marker(1) in simp)
    show ?thesis by (rule link_register_safe_transfer[OF assms(4) R]) (use restore_marker S in auto)
  qed
qed

end
