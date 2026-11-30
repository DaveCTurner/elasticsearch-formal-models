theory Wip_Members
  imports "Snapshots.System_Closure"
begin

lemma new_member_cases:
  assumes empty: "system_unresolved sys = {}" and member: "member_data \<in> system_unresolved sys'"
    and step: "system_step participants sys sys'"
  shows "(\<exists>snapshot_id expected existing sip_after.
            system_finalize sys = Some (Finalizer_Contract.Await_publication snapshot_id expected existing member_data)
            \<and> root_operation (system_root sys) = Some Fail_publish
            \<and> generation (system_metadata (system_common sys)) < pending_generation (system_metadata (system_common sys))
            \<and> sip_step (system_sip sys) (Some (Receive_finalize_response (Finalize_failed snapshot_id))) sip_after
            \<and> system_sip sys' = sip_after \<and> system_common sys' = system_common sys
            \<and> system_restore sys' = system_restore sys \<and> system_finalize sys' = None
            \<and> system_delete sys' = system_delete sys)
         \<or> (\<exists>run rewrite_map sip_after.
            system_delete sys = Some (Delete_Snapshots_Contract.Await_publication run rewrite_map member_data)
            \<and> root_operation (system_root sys) = Some Fail_publish
            \<and> generation (system_metadata (system_common sys)) < pending_generation (system_metadata (system_common sys))
            \<and> sip_step (system_sip sys) (Some Receive_delete_failed) sip_after
            \<and> system_sip sys' = sip_after \<and> system_common sys' = system_common sys
            \<and> system_restore sys' = system_restore sys \<and> system_delete sys' = None
            \<and> system_finalize sys' = system_finalize sys)"
  using step member empty
proof (cases rule: system_step.cases)
  case (root_fail_answer_finalize root_after snapshot_id expected existing new_data finalize_after sip_after)
  from root_fault_step_answer_failed[OF root_fail_answer_finalize(2)] have
    op: "root_operation (system_root sys) = Some Fail_publish" by simp
  from root_fail_answer_finalize(6) member empty have lt: "generation (system_metadata (system_common sys))
        < pending_generation (system_metadata (system_common sys))" and eq: "member_data = new_data"
    by (auto split: if_splits)
  from finalizer_fault_step_publish_failed[OF root_fail_answer_finalize(4)] have "finalize_after = None" by simp
  with root_fail_answer_finalize(6) show ?thesis
    using op lt eq root_fail_answer_finalize(3,5) by (intro disjI1 exI[of _ snapshot_id] exI[of _ expected]
        exI[of _ existing] exI[of _ sip_after]) simp
next
  case (root_fail_answer_delete root_after run rewrite_map new_data delete_after sip_after)
  from root_fault_step_answer_failed[OF root_fail_answer_delete(2)] have
    op: "root_operation (system_root sys) = Some Fail_publish" by simp
  from root_fail_answer_delete(6) member empty have lt: "generation (system_metadata (system_common sys))
        < pending_generation (system_metadata (system_common sys))" and eq: "member_data = new_data"
    by (auto split: if_splits)
  from delete_fault_step_publish_failed[OF root_fail_answer_delete(4)] have "delete_after = None" by simp
  with root_fail_answer_delete(6) show ?thesis
    using op lt eq root_fail_answer_delete(3,5) by (intro disjI2 exI[of _ run] exI[of _ rewrite_map]
        exI[of _ sip_after]) simp
qed auto

lemma establish_old_data:
  assumes roots: "link_unresolved_roots sys"
    and op: "root_operation (system_root sys) = Some Fail_publish"
    and lt: "generation (system_metadata (system_common sys)) < pending_generation (system_metadata (system_common sys))"
  shows "old_data_awaiting sys"
proof -
  from roots have "root_failing_operation (root_operation (system_root sys))
                   \<longrightarrow> generation (system_metadata (system_common sys))
                         < pending_generation (system_metadata (system_common sys))
                   \<longrightarrow> old_data_awaiting sys"
    by (simp add: link_unresolved_roots_def)
  with op lt show ?thesis by (simp add: root_failing_operation_def)
qed

lemma link_unresolved_rows_step:
  assumes guarantee: "system_guarantee sys" and roots: "link_unresolved_roots sys"
    and restores: "link_restores sys" and targets: "link_delete_targets sys"
    and rows: "link_unresolved_rows sys" and old_rows: "link_restore_rows sys"
    and rg': "root_guarantee (system_root sys') (root_view (system_common sys'))"
    and step: "system_step participants sys sys'"
  shows "link_unresolved_rows sys'"
  unfolding link_unresolved_rows_def
proof (intro allI impI)
  fix member_data key run
  assume member': "member_data \<in> system_unresolved sys'"
    and run': "restore_runs (system_restore sys') key = Some run"
  show "(\<forall>data. register_data sys' = Some data
              \<longrightarrow> restore_run_snapshot run \<in> snapshots data
              \<longrightarrow> restore_run_snapshot run \<in> snapshots member_data)
        \<and> (\<forall>index \<in> restore_run_indices run.
              restore_run_snapshot run \<in> index_snapshots member_data index)"
  proof (cases "system_unresolved sys = {}")
    case False
    from frozen_step[OF guarantee roots False _ step] member' have
      same: "system_unresolved sys' = system_unresolved sys"
      and gen: "generation (system_metadata (system_common sys')) = generation (system_metadata (system_common sys))"
      by auto
    from register_data_exists[OF guarantee] obtain data0 where reg0: "register_data sys = Some data0" by blast
    from register_data_kept[OF guarantee rg' step gen reg0] have reg': "register_data sys' = Some data0" .
    from roots False have lt: "generation (system_metadata (system_common sys))
                               < pending_generation (system_metadata (system_common sys))"
      by (simp add: link_unresolved_roots_def)
    from restore_run_source[OF step run'] show ?thesis
    proof
      assume "\<exists>run0. restore_runs (system_restore sys) key = Some run0
                     \<and> restore_run_snapshot run0 = restore_run_snapshot run
                     \<and> restore_run_indices run0 = restore_run_indices run"
      then obtain run0 where run0: "restore_runs (system_restore sys) key = Some run0"
        and snap: "restore_run_snapshot run0 = restore_run_snapshot run"
        and indices: "restore_run_indices run0 = restore_run_indices run" by blast
      from rows[unfolded link_unresolved_rows_def, rule_format, of member_data key run0] member' same run0
      show ?thesis using reg' reg0 snap indices by auto
    next
      assume "restore_runs (system_restore sys) key = None
              \<and> pending_generation (system_metadata (system_common sys))
                  = generation (system_metadata (system_common sys))
              \<and> restore_run_snapshot run \<in> snapshots (restore_run_data run)
              \<and> repository_data_at (system_store (system_common sys)) (safe_generation (system_sip sys))
                  = Some (restore_run_data run)"
      with lt show ?thesis by simp
    qed
  next
    case True
    from new_member_cases[OF True member' step] show ?thesis
    proof
      assume "\<exists>snapshot_id expected existing sip_after.
                system_finalize sys = Some (Finalizer_Contract.Await_publication snapshot_id expected existing member_data)
                \<and> root_operation (system_root sys) = Some Fail_publish
                \<and> generation (system_metadata (system_common sys))
                    < pending_generation (system_metadata (system_common sys))
                \<and> sip_step (system_sip sys) (Some (Receive_finalize_response (Finalize_failed snapshot_id))) sip_after
                \<and> system_sip sys' = sip_after \<and> system_common sys' = system_common sys
                \<and> system_restore sys' = system_restore sys \<and> system_finalize sys' = None
                \<and> system_delete sys' = system_delete sys"
      then obtain snapshot_id expected existing where
        pos: "system_finalize sys = Some (Finalizer_Contract.Await_publication snapshot_id expected existing member_data)"
        and op: "root_operation (system_root sys) = Some Fail_publish"
        and lt: "generation (system_metadata (system_common sys))
                    < pending_generation (system_metadata (system_common sys))"
        and common: "system_common sys' = system_common sys"
        and restore: "system_restore sys' = system_restore sys" by blast
      from establish_old_data[OF roots op lt] pos have reg: "register_data sys = Some existing"
        by (auto simp: old_data_awaiting_def)
      from guarantee pos have "finalize_position_ok (finalize_view (system_common sys))
          (Finalizer_Contract.Await_publication snapshot_id expected existing member_data)"
        by (simp add: system_guarantee_def finalizer_guarantee_def)
      then have keeps: "keeps_snapshots existing member_data" by simp
      from common have reg_same: "register_data sys' = register_data sys" by (simp add: register_data_def)
      from run' restore have run0: "restore_runs (system_restore sys) key = Some run" by simp
      show ?thesis
      proof (intro conjI allI impI ballI)
        fix data
        assume "register_data sys' = Some data" and "restore_run_snapshot run \<in> snapshots data"
        with reg reg_same keeps show "restore_run_snapshot run \<in> snapshots member_data"
          by (auto simp: keeps_snapshots_def)
      next
        fix index
        assume "index \<in> restore_run_indices run"
        from old_rows[unfolded link_restore_rows_def, rule_format, OF run0 this] reg
        obtain data where "register_data sys = Some data"
          "restore_run_snapshot run \<in> index_snapshots data index" by blast
        with reg keeps_snapshots_index_snapshots[OF keeps]
        show "restore_run_snapshot run \<in> index_snapshots member_data index" by auto
      qed
    next
      assume "\<exists>run rewrite_map sip_after.
                system_delete sys = Some (Delete_Snapshots_Contract.Await_publication run rewrite_map member_data)
                \<and> root_operation (system_root sys) = Some Fail_publish
                \<and> generation (system_metadata (system_common sys))
                    < pending_generation (system_metadata (system_common sys))
                \<and> sip_step (system_sip sys) (Some Receive_delete_failed) sip_after
                \<and> system_sip sys' = sip_after \<and> system_common sys' = system_common sys
                \<and> system_restore sys' = system_restore sys \<and> system_delete sys' = None
                \<and> system_finalize sys' = system_finalize sys"
      then obtain delete_run rewrite_map where
        pos: "system_delete sys = Some (Delete_Snapshots_Contract.Await_publication delete_run rewrite_map member_data)"
        and op: "root_operation (system_root sys) = Some Fail_publish"
        and lt: "generation (system_metadata (system_common sys))
                    < pending_generation (system_metadata (system_common sys))"
        and common: "system_common sys' = system_common sys"
        and restore: "system_restore sys' = system_restore sys" by blast
      from establish_old_data[OF roots op lt] pos have reg: "register_data sys = Some (run_old delete_run)"
        by (auto simp: old_data_awaiting_def)
      from common have reg_same: "register_data sys' = register_data sys" by (simp add: register_data_def)
      from run' restore have run0: "restore_runs (system_restore sys) key = Some run" by simp
      from link_restores_marker[OF restores run0] have marked: "restore_run_snapshot run \<in> set (restores (system_sip sys))" .
      from targets[unfolded link_delete_targets_def, rule_format, OF pos]
      obtain deletion where "deletion \<in> set (deletions (system_sip sys))"
        and tg: "delete_position_targets (Delete_Snapshots_Contract.Await_publication delete_run rewrite_map member_data)
                   \<subseteq> deletion_snapshots deletion" by auto
      moreover from guarantee have "restores_not_deleted (system_sip sys)"
        by (simp add: system_guarantee_def sip_guarantee_def exclusion_def)
      ultimately have not_target: "restore_run_snapshot run \<notin> run_targets delete_run"
        using marked tg by (auto simp: restores_not_deleted_def)
      from guarantee have del_g: "delete_guarantee (system_delete sys) (delete_view (system_common sys))"
        by (simp add: system_guarantee_def)
      from del_g pos have "delete_position_ok (delete_view (system_common sys))
          (Delete_Snapshots_Contract.Await_publication delete_run rewrite_map member_data)"
        unfolding delete_guarantee_def by blast
      then have nd: "member_data = remove_snapshots (run_targets delete_run) (rewrite_updates rewrite_map) (run_old delete_run)"
        by simp
      show ?thesis
      proof (intro conjI allI impI ballI)
        fix data
        assume "register_data sys' = Some data" and "restore_run_snapshot run \<in> snapshots data"
        with reg reg_same not_target show "restore_run_snapshot run \<in> snapshots member_data"
          by (simp add: nd)
      next
        fix index
        assume "index \<in> restore_run_indices run"
        from old_rows[unfolded link_restore_rows_def, rule_format, OF run0 this] reg
        obtain data where "register_data sys = Some data"
          "restore_run_snapshot run \<in> index_snapshots data index" by blast
        with reg not_target
        show "restore_run_snapshot run \<in> index_snapshots member_data index"
          by (simp add: nd remove_snapshots_index_snapshots)
      qed
    qed
  qed
qed

lemma emit_stays_quiet:
  assumes step: "system_step participants sys sys'" and quiet: "root_quiet_operation (root_operation (system_root sys))"
    and new: "system_finalize sys' = Some (Emit_cleanup_list snapshot_id expected existing new_data published cleanup_list)"
  shows "system_finalize sys = Some (Emit_cleanup_list snapshot_id expected existing new_data published cleanup_list)"
  using step new
proof (cases rule: system_step.cases)
  case (root_publish_finalize new_generation root_after shared_after snapshot_id' expected' existing' new_data' finalize_after sip_after)
  from root_published_commit[OF root_publish_finalize(2)] quiet show ?thesis by (auto simp: root_quiet_operation_def)
next
  case (finalize_alone finalize_after shared_after)
  from finalizer_step_shape[OF finalize_alone(2)] new finalize_alone show ?thesis by auto
next
  case (finalize_request request sip_after finalize_after)
  from finalizer_step_shape[OF finalize_request(3)] new finalize_request show ?thesis by auto
next
  case (finalize_list request finalize_after removal_after)
  from finalizer_step_shape[OF finalize_list(2)] new finalize_list show ?thesis by auto
next
  case (finalize_write_failed failed_id finalize_after shared_after sip_after)
  from finalizer_fault_step_failure_ends[OF finalize_write_failed(2)] new finalize_write_failed show ?thesis by auto
next
  case (root_fail_answer_finalize root_after snapshot_id' expected' existing' new_data' finalize_after sip_after)
  from finalizer_fault_step_publish_failed[OF root_fail_answer_finalize(4)] new root_fail_answer_finalize
  show ?thesis by auto
next
  case (root_request_finalize request finalize_after root_after)
  from finalizer_step_shape[OF root_request_finalize(2)] new root_request_finalize show ?thesis by auto
qed auto

lemma link_unresolved_cleanup_step:
  assumes guarantee: "system_guarantee sys" and roots: "link_unresolved_roots sys"
    and cleanup: "link_unresolved_cleanup sys"
    and fresh: "link_rewrites_fresh sys" and unused: "link_cleanup_unused sys"
    and register: "link_register_safe sys"
    and rg': "root_guarantee (system_root sys') (root_view (system_common sys'))"
    and step: "system_step participants sys sys'"
  shows "link_unresolved_cleanup sys'"
  unfolding link_unresolved_cleanup_def
proof (intro allI impI)
  fix member_data snapshot_id expected existing new_data published cleanup_list index shard uuid
  assume member': "member_data \<in> system_unresolved sys'"
    and new: "system_finalize sys' = Some (Emit_cleanup_list snapshot_id expected existing new_data published cleanup_list)"
    and listed: "Shard_generation_blob index shard uuid \<in> cleanup_list"
  show "shard_generations member_data index shard \<noteq> Some (Shard_generation uuid)"
  proof (cases "system_unresolved sys = {}")
    case False
    from frozen_step[OF guarantee roots False _ step] member' have
      same: "system_unresolved sys' = system_unresolved sys" by auto
    from roots False have quiet: "root_quiet_operation (root_operation (system_root sys))"
      by (simp add: link_unresolved_roots_def)
    from emit_stays_quiet[OF step quiet new] have old: "system_finalize sys = Some (Emit_cleanup_list snapshot_id expected existing new_data published cleanup_list)" .
    from cleanup[unfolded link_unresolved_cleanup_def, rule_format, of member_data] member' same old listed
    show ?thesis by simp
  next
    case True
    from new_member_cases[OF True member' step] show ?thesis
    proof
      assume "\<exists>snapshot_id expected existing sip_after.
                system_finalize sys = Some (Finalizer_Contract.Await_publication snapshot_id expected existing member_data)
                \<and> root_operation (system_root sys) = Some Fail_publish
                \<and> generation (system_metadata (system_common sys))
                    < pending_generation (system_metadata (system_common sys))
                \<and> sip_step (system_sip sys) (Some (Receive_finalize_response (Finalize_failed snapshot_id))) sip_after
                \<and> system_sip sys' = sip_after \<and> system_common sys' = system_common sys
                \<and> system_restore sys' = system_restore sys \<and> system_finalize sys' = None
                \<and> system_delete sys' = system_delete sys"
      with new show ?thesis by auto
    next
      assume "\<exists>run rewrite_map sip_after.
                system_delete sys = Some (Delete_Snapshots_Contract.Await_publication run rewrite_map member_data)
                \<and> root_operation (system_root sys) = Some Fail_publish
                \<and> generation (system_metadata (system_common sys))
                    < pending_generation (system_metadata (system_common sys))
                \<and> sip_step (system_sip sys) (Some Receive_delete_failed) sip_after
                \<and> system_sip sys' = sip_after \<and> system_common sys' = system_common sys
                \<and> system_restore sys' = system_restore sys \<and> system_delete sys' = None
                \<and> system_finalize sys' = system_finalize sys"
      then obtain delete_run rewrite_map where
        pos: "system_delete sys = Some (Delete_Snapshots_Contract.Await_publication delete_run rewrite_map member_data)"
        and op: "root_operation (system_root sys) = Some Fail_publish"
        and lt: "generation (system_metadata (system_common sys))
                    < pending_generation (system_metadata (system_common sys))"
        and fin: "system_finalize sys' = system_finalize sys" by blast
      from establish_old_data[OF roots op lt] pos have reg: "register_data sys = Some (run_old delete_run)"
        by (auto simp: old_data_awaiting_def)
      then have at: "repository_data_at (system_store (system_common sys)) (safe_generation (system_sip sys))
                       = Some (run_old delete_run)"
        using register by (simp add: register_data_def link_register_safe_def)
      from new fin have old: "system_finalize sys = Some (Emit_cleanup_list snapshot_id expected existing new_data published cleanup_list)"
        by simp
      from delete_data_not_cleanup_generation[OF guarantee fresh unused old listed pos at]
      show ?thesis .
    qed
  qed
qed

end
