theory System_Unresolved_Shape
  imports System_Unresolved_Answers
begin

section \<open>The links of the unresolved writes\<close>

text \<open>
  The links about the unresolved roots, the frozen state and the shape of the registered data, and the rows and the cleanup entries of the unresolved writes keep holding under every step.
\<close>
lemma link_unresolved_roots_step:
  assumes guarantee: "system_guarantee sys" and roots: "link_unresolved_roots sys"
    and root_data: "link_root_data sys" and slots: "link_finalize_slot sys" "link_delete_slot sys"
    and old: "link_old_data sys"
    and rg': "root_guarantee (system_root sys') (root_view (system_common sys'))"
    and step: "system_step participants sys sys'"
  shows "link_unresolved_roots sys'"
proof -
  from link_unresolved_roots_step_basic[OF guarantee roots step]
  have basic: "pending_generation (system_metadata (system_common sys'))
                 \<le> generation (system_metadata (system_common sys')) + 1
               \<and> (system_unresolved sys' \<noteq> {}
                  \<longrightarrow> generation (system_metadata (system_common sys'))
                        < pending_generation (system_metadata (system_common sys'))
                    \<and> root_resolving_operation (root_operation (system_root sys')))" .
  from roots have blobs: "unresolved_blobs_adoptable sys"
    and bound: "pending_generation (system_metadata (system_common sys))
                \<le> generation (system_metadata (system_common sys)) + 1"
    and r4: "root_failing_operation (root_operation (system_root sys))
             \<longrightarrow> generation (system_metadata (system_common sys))
                   < pending_generation (system_metadata (system_common sys))
             \<longrightarrow> old_data_awaiting sys"
    by (simp_all add: link_unresolved_roots_def unresolved_blobs_adoptable_def)
  from r3_step[OF guarantee blobs root_data slots step rg']
  have "unresolved_blobs_adoptable sys'" .
  from r4_step[OF guarantee rg' old bound r4 step]
  have "root_failing_operation (root_operation (system_root sys'))
        \<longrightarrow> generation (system_metadata (system_common sys'))
              < pending_generation (system_metadata (system_common sys'))
        \<longrightarrow> old_data_awaiting sys'" .
  with basic \<open>unresolved_blobs_adoptable sys'\<close>
  show ?thesis by (simp add: link_unresolved_roots_def unresolved_blobs_adoptable_def)
qed

text \<open>
  While the set of unresolved data is nonempty the root is resolving: no step publishes or moves the
  safe generation, and a member of the set that is still a member after a step (the set only grows,
  except at the adoption of a generation above the safe one, which empties it) has seen the safe
  generation stay.
\<close>

lemma frozen_step:
  assumes guarantee: "system_guarantee sys" and roots: "link_unresolved_roots sys"
    and member: "member_data \<in> system_unresolved sys" and after: "member_data \<in> system_unresolved sys'"
    and step: "system_step participants sys sys'"
  shows "generation (system_metadata (system_common sys')) = generation (system_metadata (system_common sys))"
proof -
  from member have before: "system_unresolved sys \<noteq> {}" by blast
  from roots before have quiet: "root_resolving_operation (root_operation (system_root sys))"
    by (simp add: link_unresolved_roots_def)
  from system_step_register_cases[OF guarantee step]
  show ?thesis
  proof (elim disjE conjE)
    assume "generation (system_metadata (system_common sys')) = generation (system_metadata (system_common sys))"
    then show ?thesis by simp
  next
    assume "\<exists>new_generation root_after shared_after finalize_after sip_after.
               root_protocol_step
                   (system_root sys)
                   (root_view (system_common sys))
                   (Some (Root_answered (Published new_generation)))
                   root_after
                   shared_after
               \<and> finalizer_step
                     (system_finalize sys)
                     (finalize_view (system_common sys))
                     (Some (Root_published (Published new_generation)))
                     finalize_after
                     (finalize_view (system_common sys))
               \<and> sys' = sys\<lparr>
                 system_root     := root_after,
                 system_finalize := finalize_after,
                 system_sip      := sip_after,
                 system_common   := root_inject shared_after (system_common sys)
               \<rparr>"
    then obtain new_generation root_after shared_after where
      "root_protocol_step
           (system_root sys)
           (root_view (system_common sys))
           (Some (Root_answered (Published new_generation)))
           root_after
           shared_after" by blast
    from root_published_commit[OF this] quiet
    show ?thesis by (auto simp: root_resolving_operation_def root_quiet_operation_def)
  next
    assume "\<exists>new_generation root_after shared_after delete_after sip_after run rewrite_map new_data.
               root_protocol_step
                   (system_root sys)
                   (root_view (system_common sys))
                   (Some (Root_answered (Published new_generation)))
                   root_after
                   shared_after
               \<and> system_delete sys = Some (Delete_Snapshots_Contract.Await_publication
                                               run
                                               rewrite_map
                                               new_data)
               \<and> delete_step
                     (system_delete sys)
                     (delete_view (system_common sys))
                     (Some (Delete_published (Published new_generation) (entry_indices (system_sip sys))))
                     delete_after
                     (delete_view (system_common sys))
               \<and> sip_step
                     (system_sip sys)
                     (Some (Receive_delete_published new_generation (delete_done_shard_generations new_data)))
                     sip_after
               \<and> sys' = sys\<lparr>
                 system_root   := root_after,
                 system_delete := delete_after,
                 system_sip    := sip_after,
                 system_common := root_inject shared_after (system_common sys)
               \<rparr>"
    then obtain new_generation root_after shared_after where
      "root_protocol_step
           (system_root sys)
           (root_view (system_common sys))
           (Some (Root_answered (Published new_generation)))
           root_after
           shared_after" by blast
    from root_published_commit[OF this] quiet
    show ?thesis by (auto simp: root_resolving_operation_def root_quiet_operation_def)
  next
    assume "\<exists>candidate repository_data root_after shared_after sip_after.
               root_fault_step
                   (system_root sys)
                   (root_view (system_common sys))
                   (Some (Root_resolved candidate repository_data))
                   root_after
                   shared_after
               \<and> sip_step (system_sip sys) (Some (Receive_root_resolved candidate)) sip_after
               \<and> sys' = sys\<lparr>
                 system_root       := root_after,
                 system_sip        := sip_after,
                 system_handed     := system_handed sys \<union> adopted_handed (system_sip sys) repository_data,
                 system_unresolved := (if candidate = generation (system_metadata (system_common sys))
                                 then system_unresolved sys else {}),
                 system_common     := root_inject shared_after (system_common sys)
               \<rparr>"
    then obtain candidate repository_data root_after shared_after sip_after where
      fstep: "root_fault_step
                  (system_root sys)
                  (root_view (system_common sys))
                  (Some (Root_resolved candidate repository_data))
                  root_after
                  shared_after"
      and eq: "sys' = sys\<lparr>
        system_root       := root_after,
        system_sip        := sip_after,
        system_handed     := system_handed sys \<union> adopted_handed (system_sip sys) repository_data,
        system_unresolved := (if candidate = generation (system_metadata (system_common sys))
                        then system_unresolved sys else {}),
        system_common     := root_inject shared_after (system_common sys)
      \<rparr>" by blast
    from after eq have cand: "candidate = generation (system_metadata (system_common sys))"
      by (auto split: if_splits)
    from guarantee have rfg: "root_fault_guarantee (system_root sys) (root_view (system_common sys))"
      by (simp add: system_guarantee_def root_fault_guarantee_iff)
    from root_resolve_adopt_data[OF rfg root_fault_step_resolved[OF fstep]] eq cand
    show ?thesis by (simp add: root_inject_def root_view_def)
  qed
qed

lemma register_data_exists:
  assumes "system_guarantee sys"
  shows "\<exists>data. register_data sys = Some data"
proof -
  from assms have "intact (root_store (root_view (system_common sys))) (generation (root_metadata (root_view (system_common sys))))"
    by (simp add: system_guarantee_def root_guarantee_def root_safe_generation_intact_def)
  then show ?thesis by (auto simp: intact_def register_data_def root_view_def)
qed

lemma link_unresolved_shape_step:
  assumes guarantee: "system_guarantee sys" and roots: "link_unresolved_roots sys"
    and shape: "link_unresolved_shape sys" and finalize_data: "link_finalize_data sys"
    and old_data: "link_old_data sys"
    and rg': "root_guarantee (system_root sys') (root_view (system_common sys'))"
    and step: "system_step participants sys sys'"
  shows "link_unresolved_shape sys'"
  unfolding link_unresolved_shape_def
proof (intro allI impI)
  fix repository_data old
  assume member': "repository_data \<in> system_unresolved sys'" and reg': "register_data sys' = Some old"
  show "(\<exists>snapshot_id results metas. repository_data
                                     = finalize_add_snapshot snapshot_id results metas old)
        \<or> (\<exists>(run :: delete_run) rewrite_map. old = run_old run
                                             \<and> repository_data = remove_snapshots
                                                                     (run_targets run)
                                                                     (rewrite_updates rewrite_map)
                                                                     old)"
  proof (cases "repository_data \<notin> system_unresolved sys")
    case False
    then have old_member: "repository_data \<in> system_unresolved sys" by simp
    then have ne: "system_unresolved sys \<noteq> {}" by blast
    from frozen_step[OF guarantee roots old_member member' step]
    have gen: "generation (system_metadata (system_common sys')) = generation (system_metadata (system_common sys))" .
    from register_data_exists[OF guarantee] obtain data0 where reg0: "register_data sys = Some data0" by blast
    from register_data_kept[OF guarantee rg' step gen reg0] reg'
    have "old = data0" by simp
    from shape[unfolded link_unresolved_shape_def, rule_format, of repository_data old] old_member reg0 \<open>old = data0\<close>
    show ?thesis by simp
  next
    case True
    from roots have quiet: "system_unresolved sys \<noteq> {} \<longrightarrow> root_resolving_operation (root_operation (system_root sys))"
      by (simp add: link_unresolved_roots_def)
    from roots have r4: "root_failing_operation (root_operation (system_root sys))
                         \<longrightarrow> generation (system_metadata (system_common sys))
                               < pending_generation (system_metadata (system_common sys))
                         \<longrightarrow> old_data_awaiting sys"
      by (simp add: link_unresolved_roots_def)
    from guarantee have rfg_fin: "finalizer_guarantee (system_finalize sys) (finalize_view (system_common sys))"
      and dg: "delete_guarantee (system_delete sys) (delete_view (system_common sys))"
      by (simp_all add: system_guarantee_def)
    from step member' True show ?thesis
    proof (cases rule: system_step.cases)
      case (root_fail_answer_finalize root_after snapshot_id expected existing new_data finalize_after sip_after)
      from root_fault_step_answer_failed[OF root_fail_answer_finalize(2)]
      have
        op: "root_operation (system_root sys) = Some Fail_publish" by simp
      from root_fail_answer_finalize(6) member' True
      have lt: "generation (system_metadata (system_common sys))
            < pending_generation (system_metadata (system_common sys))" and eq: "repository_data = new_data"
        by (auto split: if_splits)
      from r4 op lt have oda: "old_data_awaiting sys" by (simp add: root_failing_operation_def)
      from oda root_fail_answer_finalize(3) have "register_data sys = Some existing"
        by (auto simp: old_data_awaiting_def)
      with reg' root_fail_answer_finalize(6) have old: "old = existing" by (simp add: register_data_def)
      from finalize_data[unfolded link_finalize_data_def] root_fail_answer_finalize(3) eq old
      show ?thesis by (auto simp: finalize_data_from_entry_def)
    next
      case (root_fail_answer_delete root_after run rewrite_map new_data delete_after sip_after)
      from root_fault_step_answer_failed[OF root_fail_answer_delete(2)]
      have
        op: "root_operation (system_root sys) = Some Fail_publish" by simp
      from root_fail_answer_delete(6) member' True
      have lt: "generation (system_metadata (system_common sys))
            < pending_generation (system_metadata (system_common sys))" and eq: "repository_data = new_data"
        by (auto split: if_splits)
      from r4 op lt have oda: "old_data_awaiting sys" by (simp add: root_failing_operation_def)
      from oda root_fail_answer_delete(3) have "register_data sys = Some (run_old run)"
        by (auto simp: old_data_awaiting_def)
      with reg' root_fail_answer_delete(6) have old: "old = run_old run" by (simp add: register_data_def)
      from dg root_fail_answer_delete(3) have "new_data = remove_snapshots
                                                              (run_targets run)
                                                              (rewrite_updates rewrite_map)
                                                              (run_old run)"
        by (simp add: delete_guarantee_def delete_view_def)
      with eq old show ?thesis by blast
    next
      case master_takeover
      from master_takeover(2) have eq: "system_unresolved sys' = (if generation (system_metadata (system_common sys))
                                   < pending_generation (system_metadata (system_common sys))
                                then system_unresolved sys \<union> takeover_failed_data sys
                                else system_unresolved sys)"
        and register': "register_data sys' = register_data sys"
        by (simp_all add: system_takeover_def register_data_def)
      from member' True eq have lt: "generation (system_metadata (system_common sys))
            < pending_generation (system_metadata (system_common sys))"
        and failed: "repository_data \<in> takeover_failed_data sys" by (auto split: if_splits)
      from failed obtain root_op where op: "root_operation (system_root sys) = Some root_op"
        by (auto simp: takeover_failed_data_def split: option.splits)
      have oda: "old_data_awaiting sys"
      proof (cases "root_failing_operation (root_operation (system_root sys))")
        case True
        with r4 lt show ?thesis by simp
      next
        case False
        from link_old_data_awaiting[OF old_data False]
        show ?thesis .
      qed
      from failed have awaited: "(\<exists>snapshot_id expected existing.
          system_finalize sys = Some (Finalizer_Contract.Await_publication
                                          snapshot_id
                                          expected
                                          existing
                                          repository_data))
                                 \<or> (\<exists>run rewrite_map. system_delete sys = Some (Delete_Snapshots_Contract.Await_publication
                                                                                    run
                                                                                    rewrite_map
                                                                                    repository_data))"
        by (auto simp: takeover_failed_data_def)
      from awaited show ?thesis
      proof
        assume "\<exists>snapshot_id expected existing.
          system_finalize sys = Some (Finalizer_Contract.Await_publication
                                          snapshot_id
                                          expected
                                          existing
                                          repository_data)"
        then obtain snapshot_id expected existing where position: "system_finalize sys
            = Some (Finalizer_Contract.Await_publication
                        snapshot_id
                        expected
                        existing
                        repository_data)" by blast
        from oda position have "register_data sys = Some existing" by (auto simp: old_data_awaiting_def)
        with reg' register' have old: "old = existing" by simp
        from finalize_data[unfolded link_finalize_data_def] position old
        show ?thesis by (auto simp: finalize_data_from_entry_def)
      next
        assume "\<exists>run rewrite_map. system_delete sys
            = Some (Delete_Snapshots_Contract.Await_publication run rewrite_map repository_data)"
        then obtain run rewrite_map where position: "system_delete sys
            = Some (Delete_Snapshots_Contract.Await_publication run rewrite_map repository_data)" by blast
        from oda position have "register_data sys = Some (run_old run)" by (auto simp: old_data_awaiting_def)
        with reg' register' have old: "old = run_old run" by simp
        from dg position have "repository_data = remove_snapshots
                                                     (run_targets run)
                                                     (rewrite_updates rewrite_map)
                                                     (run_old run)"
          by (simp add: delete_guarantee_def delete_view_def)
        with old show ?thesis by blast
      qed
      next
      case full_cluster_restart
      from full_cluster_restart(2) have eq: "system_unresolved sys' = (if generation (system_metadata (system_common sys))
                                   < pending_generation (system_metadata (system_common sys))
                                then system_unresolved sys \<union> takeover_failed_data sys
                                else system_unresolved sys)"
        and register': "register_data sys' = register_data sys"
        by (simp_all add: system_restart_def register_data_def)
      from member' True eq have lt: "generation (system_metadata (system_common sys))
            < pending_generation (system_metadata (system_common sys))"
        and failed: "repository_data \<in> takeover_failed_data sys" by (auto split: if_splits)
      from failed obtain root_op where op: "root_operation (system_root sys) = Some root_op"
        by (auto simp: takeover_failed_data_def split: option.splits)
      have oda: "old_data_awaiting sys"
      proof (cases "root_failing_operation (root_operation (system_root sys))")
        case True
        with r4 lt show ?thesis by simp
      next
        case False
        from link_old_data_awaiting[OF old_data False]
        show ?thesis .
      qed
      from failed have awaited: "(\<exists>snapshot_id expected existing.
          system_finalize sys = Some (Finalizer_Contract.Await_publication
                                          snapshot_id
                                          expected
                                          existing
                                          repository_data))
                                 \<or> (\<exists>run rewrite_map. system_delete sys = Some (Delete_Snapshots_Contract.Await_publication
                                                                                    run
                                                                                    rewrite_map
                                                                                    repository_data))"
        by (auto simp: takeover_failed_data_def)
      from awaited show ?thesis
      proof
        assume "\<exists>snapshot_id expected existing.
          system_finalize sys = Some (Finalizer_Contract.Await_publication
                                          snapshot_id
                                          expected
                                          existing
                                          repository_data)"
        then obtain snapshot_id expected existing where position: "system_finalize sys
            = Some (Finalizer_Contract.Await_publication
                        snapshot_id
                        expected
                        existing
                        repository_data)" by blast
        from oda position have "register_data sys = Some existing" by (auto simp: old_data_awaiting_def)
        with reg' register' have old: "old = existing" by simp
        from finalize_data[unfolded link_finalize_data_def] position old
        show ?thesis by (auto simp: finalize_data_from_entry_def)
      next
        assume "\<exists>run rewrite_map. system_delete sys
            = Some (Delete_Snapshots_Contract.Await_publication run rewrite_map repository_data)"
        then obtain run rewrite_map where position: "system_delete sys
            = Some (Delete_Snapshots_Contract.Await_publication run rewrite_map repository_data)" by blast
        from oda position have "register_data sys = Some (run_old run)" by (auto simp: old_data_awaiting_def)
        with reg' register' have old: "old = run_old run" by simp
        from dg position have "repository_data = remove_snapshots
                                                     (run_targets run)
                                                     (rewrite_updates rewrite_map)
                                                     (run_old run)"
          by (simp add: delete_guarantee_def delete_view_def)
        with old show ?thesis by blast
      qed
    qed (auto split: if_splits)
  qed
qed

text \<open>
  The data of a failed write is new in a step only at one of the two joints that answer a failed
  publication (the set is empty before): it is then the data the position was waiting to publish,
  and the position afterwards is gone. While the set is nonempty the root is quiet, so a position that
  is emitting its cleanup list was emitting it before.
\<close>
lemma new_member_cases:
  assumes new: "member_data \<notin> system_unresolved sys" and member: "member_data \<in> system_unresolved sys'"
    and roots: "link_unresolved_roots sys" and old: "link_old_data sys"
    and step: "system_step participants sys sys'"
  shows "(\<exists>snapshot_id expected existing sip_after.
            system_finalize sys = Some (Finalizer_Contract.Await_publication
                                            snapshot_id
                                            expected
                                            existing
                                            member_data)
            \<and> root_operation (system_root sys) = Some Fail_publish
            \<and> generation (system_metadata (system_common sys)) < pending_generation (system_metadata (system_common sys))
            \<and> sip_step
                  (system_sip sys)
                  (Some (Receive_finalize_response (Finalize_failed snapshot_id)))
                  sip_after
            \<and> system_sip sys' = sip_after
            \<and> system_common sys' = system_common sys
            \<and> system_restore sys' = system_restore sys
            \<and> system_finalize sys' = None
            \<and> system_delete sys' = system_delete sys)
         \<or> (\<exists>run rewrite_map sip_after.
            system_delete sys = Some (Delete_Snapshots_Contract.Await_publication
                                          run
                                          rewrite_map
                                          member_data)
            \<and> root_operation (system_root sys) = Some Fail_publish
            \<and> generation (system_metadata (system_common sys)) < pending_generation (system_metadata (system_common sys))
            \<and> sip_step (system_sip sys) (Some Receive_delete_failed) sip_after
            \<and> system_sip sys' = sip_after
            \<and> system_common sys' = system_common sys
            \<and> system_restore sys' = system_restore sys
            \<and> system_delete sys' = None
            \<and> system_finalize sys' = system_finalize sys)
         \<or> (\<exists>snapshot_id expected existing.
            system_finalize sys = Some (Finalizer_Contract.Await_publication
                                            snapshot_id
                                            expected
                                            existing
                                            member_data)
            \<and> old_data_awaiting sys
            \<and> generation (system_metadata (system_common sys)) < pending_generation (system_metadata (system_common sys))
            \<and> same_except_slot (system_sip sys) (system_sip sys')
            \<and> system_common sys' = system_common sys
            \<and> system_restore sys' = system_restore sys
            \<and> system_finalize sys' = None
            \<and> system_delete sys' = None
            \<and> takeover_allowed sys)
         \<or> (\<exists>run rewrite_map.
            system_delete sys = Some (Delete_Snapshots_Contract.Await_publication
                                          run
                                          rewrite_map
                                          member_data)
            \<and> old_data_awaiting sys
            \<and> generation (system_metadata (system_common sys)) < pending_generation (system_metadata (system_common sys))
            \<and> same_except_slot (system_sip sys) (system_sip sys')
            \<and> system_common sys' = system_common sys
            \<and> system_restore sys' = system_restore sys
            \<and> system_finalize sys' = None
            \<and> system_delete sys' = None)
         \<or> (\<exists>snapshot_id expected existing.
            system_finalize sys = Some (Finalizer_Contract.Await_publication
                                            snapshot_id
                                            expected
                                            existing
                                            member_data)
            \<and> old_data_awaiting sys
            \<and> generation (system_metadata (system_common sys)) < pending_generation (system_metadata (system_common sys))
            \<and> restarted sys sys')
         \<or> (\<exists>run rewrite_map.
            system_delete sys = Some (Delete_Snapshots_Contract.Await_publication
                                          run
                                          rewrite_map
                                          member_data)
            \<and> old_data_awaiting sys
            \<and> generation (system_metadata (system_common sys)) < pending_generation (system_metadata (system_common sys))
            \<and> restarted sys sys')"
  using step member new
proof (cases rule: system_step.cases)
  case (root_fail_answer_finalize root_after snapshot_id expected existing new_data finalize_after sip_after)
  from root_fault_step_answer_failed[OF root_fail_answer_finalize(2)]
  have
    op: "root_operation (system_root sys) = Some Fail_publish" by simp
  from root_fail_answer_finalize(6) member new have lt: "generation (system_metadata (system_common sys))
        < pending_generation (system_metadata (system_common sys))" and eq: "member_data = new_data"
    by (auto split: if_splits)
  from finalizer_fault_step_publish_failed[OF root_fail_answer_finalize(4)]
  have "finalize_after = None" by simp
  with root_fail_answer_finalize(6) show ?thesis
    using op lt eq root_fail_answer_finalize(3,5) by (intro disjI1 exI[of _ snapshot_id] exI[of _ expected]
        exI[of _ existing] exI[of _ sip_after]) simp
next
  case (root_fail_answer_delete root_after run rewrite_map new_data delete_after sip_after)
  from root_fault_step_answer_failed[OF root_fail_answer_delete(2)]
  have
    op: "root_operation (system_root sys) = Some Fail_publish" by simp
  from root_fail_answer_delete(6) member new have lt: "generation (system_metadata (system_common sys))
        < pending_generation (system_metadata (system_common sys))" and eq: "member_data = new_data"
    by (auto split: if_splits)
  from delete_fault_step_publish_failed[OF root_fail_answer_delete(4)]
  have delete_none: "delete_after = None" by simp
  show ?thesis
    apply (rule disjI2)
    apply (rule disjI1)
    apply (rule exI[of _ run])
    apply (rule exI[of _ rewrite_map])
    apply (rule exI[of _ sip_after])
    apply (intro conjI)
    using op lt eq delete_none root_fail_answer_delete(3,5,6) apply simp_all
    done
next
  case master_takeover
  from master_takeover(2) have eq: "system_unresolved sys' = (if generation (system_metadata (system_common sys))
                                   < pending_generation (system_metadata (system_common sys))
                                then system_unresolved sys \<union> takeover_failed_data sys
                                else system_unresolved sys)"
    and tail: "same_except_slot (system_sip sys) (system_sip sys')" "system_common sys' = system_common sys"
      "system_restore sys' = system_restore sys" "system_finalize sys' = None" "system_delete sys' = None"
    by (simp_all add: system_takeover_def same_except_slot_def)
  from member new eq have lt: "generation (system_metadata (system_common sys))
        < pending_generation (system_metadata (system_common sys))"
    and failed: "member_data \<in> takeover_failed_data sys" by (auto split: if_splits)
  have oda: "old_data_awaiting sys"
  proof (cases "root_failing_operation (root_operation (system_root sys))")
    case True
    with roots lt show ?thesis by (simp add: link_unresolved_roots_def)
  next
    case False
    from link_old_data_awaiting[OF old False] show ?thesis .
  qed
  from failed have "(\<exists>snapshot_id expected existing.
          system_finalize sys = Some (Finalizer_Contract.Await_publication
                                          snapshot_id
                                          expected
                                          existing
                                          member_data))
                    \<or> (\<exists>run rewrite_map. system_delete sys = Some (Delete_Snapshots_Contract.Await_publication
                                                                       run
                                                                       rewrite_map
                                                                       member_data))"
    by (auto simp: takeover_failed_data_def)
  with oda lt tail master_takeover(3) show ?thesis by blast
  next
  case full_cluster_restart
  from full_cluster_restart(2) have eq: "system_unresolved sys' = (if generation (system_metadata (system_common sys))
                                   < pending_generation (system_metadata (system_common sys))
                                then system_unresolved sys \<union> takeover_failed_data sys
                                else system_unresolved sys)"
    and rs: "restarted sys sys'"
    by (simp_all add: system_restart_def restarted_def)
  from member new eq have lt: "generation (system_metadata (system_common sys))
        < pending_generation (system_metadata (system_common sys))"
    and failed: "member_data \<in> takeover_failed_data sys" by (auto split: if_splits)
  have oda: "old_data_awaiting sys"
  proof (cases "root_failing_operation (root_operation (system_root sys))")
    case True
    with roots lt show ?thesis by (simp add: link_unresolved_roots_def)
  next
    case False
    from link_old_data_awaiting[OF old False] show ?thesis .
  qed
  from failed have "(\<exists>snapshot_id expected existing.
          system_finalize sys = Some (Finalizer_Contract.Await_publication
                                          snapshot_id
                                          expected
                                          existing
                                          member_data))
                    \<or> (\<exists>run rewrite_map. system_delete sys = Some (Delete_Snapshots_Contract.Await_publication
                                                                       run
                                                                       rewrite_map
                                                                       member_data))"
    by (auto simp: takeover_failed_data_def)
  with oda lt rs show ?thesis by blast
qed (auto split: if_splits)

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
  assumes guarantee: "system_guarantee sys" and roots: "link_unresolved_roots sys" and old: "link_old_data sys"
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
  proof (cases "member_data \<notin> system_unresolved sys")
    case False
    then have old_member: "member_data \<in> system_unresolved sys" by simp
    then have ne: "system_unresolved sys \<noteq> {}" by blast
    from frozen_step[OF guarantee roots old_member member' step]
    have gen: "generation (system_metadata (system_common sys')) = generation (system_metadata (system_common sys))" .
    from register_data_exists[OF guarantee] obtain data0 where reg0: "register_data sys = Some data0" by blast
    from register_data_kept[OF guarantee rg' step gen reg0]
    have reg': "register_data sys' = Some data0" .
    from roots ne have lt: "generation (system_metadata (system_common sys))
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
      from rows[unfolded link_unresolved_rows_def, rule_format, of member_data key run0] old_member run0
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
    from new_member_cases[OF True member' roots old step]
    show ?thesis
    proof (elim disjE)
      assume "\<exists>snapshot_id expected existing sip_after.
                system_finalize sys = Some (Finalizer_Contract.Await_publication
                                                snapshot_id
                                                expected
                                                existing
                                                member_data)
                \<and> root_operation (system_root sys) = Some Fail_publish
                \<and> generation (system_metadata (system_common sys))
                    < pending_generation (system_metadata (system_common sys))
                \<and> sip_step
                      (system_sip sys)
                      (Some (Receive_finalize_response (Finalize_failed snapshot_id)))
                      sip_after
                \<and> system_sip sys' = sip_after
                \<and> system_common sys' = system_common sys
                \<and> system_restore sys' = system_restore sys
                \<and> system_finalize sys' = None
                \<and> system_delete sys' = system_delete sys"
      then obtain snapshot_id expected existing where
        pos: "system_finalize sys = Some (Finalizer_Contract.Await_publication
                                              snapshot_id
                                              expected
                                              existing
                                              member_data)"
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
                system_delete sys = Some (Delete_Snapshots_Contract.Await_publication
                                              run
                                              rewrite_map
                                              member_data)
                \<and> root_operation (system_root sys) = Some Fail_publish
                \<and> generation (system_metadata (system_common sys))
                    < pending_generation (system_metadata (system_common sys))
                \<and> sip_step (system_sip sys) (Some Receive_delete_failed) sip_after
                \<and> system_sip sys' = sip_after
                \<and> system_common sys' = system_common sys
                \<and> system_restore sys' = system_restore sys
                \<and> system_delete sys' = None
                \<and> system_finalize sys' = system_finalize sys"
      then obtain delete_run rewrite_map where
        pos: "system_delete sys = Some (Delete_Snapshots_Contract.Await_publication
                                            delete_run
                                            rewrite_map
                                            member_data)"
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
        and tg: "delete_position_targets (Delete_Snapshots_Contract.Await_publication
                                              delete_run
                                              rewrite_map
                                              member_data)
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
      then have nd: "member_data = remove_snapshots
                                       (run_targets delete_run)
                                       (rewrite_updates rewrite_map)
                                       (run_old delete_run)"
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
    next
      assume "\<exists>snapshot_id expected existing.
                system_finalize sys = Some (Finalizer_Contract.Await_publication
                                                snapshot_id
                                                expected
                                                existing
                                                member_data)
                \<and> old_data_awaiting sys
                \<and> generation (system_metadata (system_common sys))
                    < pending_generation (system_metadata (system_common sys))
                \<and> same_except_slot (system_sip sys) (system_sip sys')
                \<and> system_common sys' = system_common sys
                \<and> system_restore sys' = system_restore sys
                \<and> system_finalize sys' = None
                \<and> system_delete sys' = None
                \<and> takeover_allowed sys"
      then obtain snapshot_id expected existing where
        pos: "system_finalize sys = Some (Finalizer_Contract.Await_publication
                                              snapshot_id
                                              expected
                                              existing
                                              member_data)"
        and oda: "old_data_awaiting sys"
        and common: "system_common sys' = system_common sys"
        and restore: "system_restore sys' = system_restore sys" by blast
      from oda pos have reg: "register_data sys = Some existing"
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
      assume "\<exists>run rewrite_map.
                system_delete sys = Some (Delete_Snapshots_Contract.Await_publication
                                              run
                                              rewrite_map
                                              member_data)
                \<and> old_data_awaiting sys
                \<and> generation (system_metadata (system_common sys))
                    < pending_generation (system_metadata (system_common sys))
                \<and> same_except_slot (system_sip sys) (system_sip sys')
                \<and> system_common sys' = system_common sys
                \<and> system_restore sys' = system_restore sys
                \<and> system_finalize sys' = None
                \<and> system_delete sys' = None"
      then obtain delete_run rewrite_map where
        pos: "system_delete sys = Some (Delete_Snapshots_Contract.Await_publication
                                            delete_run
                                            rewrite_map
                                            member_data)"
        and oda: "old_data_awaiting sys"
        and common: "system_common sys' = system_common sys"
        and restore: "system_restore sys' = system_restore sys" by blast
      from oda pos have reg: "register_data sys = Some (run_old delete_run)"
        by (auto simp: old_data_awaiting_def)
      from common have reg_same: "register_data sys' = register_data sys" by (simp add: register_data_def)
      from run' restore have run0: "restore_runs (system_restore sys) key = Some run" by simp
      from link_restores_marker[OF restores run0] have marked: "restore_run_snapshot run \<in> set (restores (system_sip sys))" .
      from targets[unfolded link_delete_targets_def, rule_format, OF pos]
      obtain deletion where "deletion \<in> set (deletions (system_sip sys))"
        and tg: "delete_position_targets (Delete_Snapshots_Contract.Await_publication
                                              delete_run
                                              rewrite_map
                                              member_data)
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
      then have nd: "member_data = remove_snapshots
                                       (run_targets delete_run)
                                       (rewrite_updates rewrite_map)
                                       (run_old delete_run)"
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
    next
      assume "\<exists>snapshot_id expected existing.
                system_finalize sys = Some (Finalizer_Contract.Await_publication
                                                snapshot_id
                                                expected
                                                existing
                                                member_data)
                \<and> old_data_awaiting sys
                \<and> generation (system_metadata (system_common sys))
                    < pending_generation (system_metadata (system_common sys))
                \<and> restarted sys sys'"
      with run' show ?thesis by (auto simp: restarted_def)
    next
      assume "\<exists>run rewrite_map.
                system_delete sys = Some (Delete_Snapshots_Contract.Await_publication
                                              run
                                              rewrite_map
                                              member_data)
                \<and> old_data_awaiting sys
                \<and> generation (system_metadata (system_common sys))
                    < pending_generation (system_metadata (system_common sys))
                \<and> restarted sys sys'"
      with run' show ?thesis by (auto simp: restarted_def)
    qed
  qed
qed

lemma emit_stays_quiet:
  assumes step: "system_step participants sys sys'" and quiet: "root_resolving_operation (root_operation (system_root sys))"
    and new: "system_finalize sys' = Some (Emit_cleanup_list
                                               snapshot_id
                                               expected
                                               existing
                                               new_data
                                               published
                                               cleanup_list)"
  shows "system_finalize sys = Some (Emit_cleanup_list
                                         snapshot_id
                                         expected
                                         existing
                                         new_data
                                         published
                                         cleanup_list)"
  using step new
proof (cases rule: system_step.cases)
  case (root_publish_finalize new_generation root_after shared_after snapshot_id' expected' existing' new_data' finalize_after sip_after)
  from root_published_commit[OF root_publish_finalize(2)] quiet
  show ?thesis by (auto simp: root_quiet_operation_def root_resolving_operation_def)
next
  case (finalize_alone finalize_after shared_after)
  from finalizer_step_shape[OF finalize_alone(2)] new finalize_alone
  show ?thesis by auto
next
  case (finalize_request request sip_after finalize_after)
  from finalizer_step_shape[OF finalize_request(3)] new finalize_request
  show ?thesis by auto
next
  case (finalize_list request finalize_after removal_after)
  from finalizer_step_shape[OF finalize_list(2)] new finalize_list
  show ?thesis by auto
next
  case (finalize_write_failed failed_id finalize_after shared_after sip_after)
  from finalizer_fault_step_failure_ends[OF finalize_write_failed(2)] new finalize_write_failed
  show ?thesis by auto
next
  case (root_fail_answer_finalize root_after snapshot_id' expected' existing' new_data' finalize_after sip_after)
  from finalizer_fault_step_publish_failed[OF root_fail_answer_finalize(4)] new root_fail_answer_finalize
  show ?thesis by auto
next
  case (root_request_finalize request finalize_after root_after)
  from finalizer_step_shape[OF root_request_finalize(2)] new root_request_finalize
  show ?thesis by auto
qed (auto split: if_splits)

lemma link_unresolved_cleanup_step:
  assumes guarantee: "system_guarantee sys" and roots: "link_unresolved_roots sys"
    and old: "link_old_data sys" and cleanup: "link_unresolved_cleanup sys"
    and fresh: "link_rewrites_fresh sys" and unused: "link_cleanup_unused sys"
    and register: "link_register_safe sys"
    and rg': "root_guarantee (system_root sys') (root_view (system_common sys'))"
    and step: "system_step participants sys sys'"
  shows "link_unresolved_cleanup sys'"
  unfolding link_unresolved_cleanup_def
proof (intro allI impI)
  fix member_data snapshot_id expected existing new_data published cleanup_list index shard uuid
  assume member': "member_data \<in> system_unresolved sys'"
    and new: "system_finalize sys' = Some (Emit_cleanup_list
                                               snapshot_id
                                               expected
                                               existing
                                               new_data
                                               published
                                               cleanup_list)"
    and listed: "Shard_generation_blob index shard uuid \<in> cleanup_list"
  show "shard_generations member_data index shard \<noteq> Some (Shard_generation uuid)"
  proof (cases "member_data \<notin> system_unresolved sys")
    case False
    then have old_member: "member_data \<in> system_unresolved sys" by simp
    then have ne: "system_unresolved sys \<noteq> {}" by blast
    from roots ne have quiet: "root_resolving_operation (root_operation (system_root sys))"
      by (simp add: link_unresolved_roots_def)
    from emit_stays_quiet[OF step quiet new] have old: "system_finalize sys = Some (Emit_cleanup_list
                                                                                        snapshot_id
                                                                                        expected
                                                                                        existing
                                                                                        new_data
                                                                                        published
                                                                                        cleanup_list)" .
    from cleanup[unfolded link_unresolved_cleanup_def, rule_format, of member_data] old_member old listed
    show ?thesis by simp
  next
    case True
    from new_member_cases[OF True member' roots old step]
    show ?thesis
    proof (elim disjE)
      assume "\<exists>snapshot_id expected existing sip_after.
                system_finalize sys = Some (Finalizer_Contract.Await_publication
                                                snapshot_id
                                                expected
                                                existing
                                                member_data)
                \<and> root_operation (system_root sys) = Some Fail_publish
                \<and> generation (system_metadata (system_common sys))
                    < pending_generation (system_metadata (system_common sys))
                \<and> sip_step
                      (system_sip sys)
                      (Some (Receive_finalize_response (Finalize_failed snapshot_id)))
                      sip_after
                \<and> system_sip sys' = sip_after
                \<and> system_common sys' = system_common sys
                \<and> system_restore sys' = system_restore sys
                \<and> system_finalize sys' = None
                \<and> system_delete sys' = system_delete sys"
      with new show ?thesis by auto
    next
      assume "\<exists>run rewrite_map sip_after.
                system_delete sys = Some (Delete_Snapshots_Contract.Await_publication
                                              run
                                              rewrite_map
                                              member_data)
                \<and> root_operation (system_root sys) = Some Fail_publish
                \<and> generation (system_metadata (system_common sys))
                    < pending_generation (system_metadata (system_common sys))
                \<and> sip_step (system_sip sys) (Some Receive_delete_failed) sip_after
                \<and> system_sip sys' = sip_after
                \<and> system_common sys' = system_common sys
                \<and> system_restore sys' = system_restore sys
                \<and> system_delete sys' = None
                \<and> system_finalize sys' = system_finalize sys"
      then obtain delete_run rewrite_map where
        pos: "system_delete sys = Some (Delete_Snapshots_Contract.Await_publication
                                            delete_run
                                            rewrite_map
                                            member_data)"
        and op: "root_operation (system_root sys) = Some Fail_publish"
        and lt: "generation (system_metadata (system_common sys))
                    < pending_generation (system_metadata (system_common sys))"
        and fin: "system_finalize sys' = system_finalize sys" by blast
      from establish_old_data[OF roots op lt] pos have reg: "register_data sys = Some (run_old delete_run)"
        by (auto simp: old_data_awaiting_def)
      then have at: "repository_data_at (system_store (system_common sys)) (safe_generation (system_sip sys))
                       = Some (run_old delete_run)"
        using register by (simp add: register_data_def link_register_safe_def)
      from new fin have old: "system_finalize sys = Some (Emit_cleanup_list
                                                              snapshot_id
                                                              expected
                                                              existing
                                                              new_data
                                                              published
                                                              cleanup_list)"
        by simp
      from delete_data_not_cleanup_generation[OF guarantee fresh unused old listed pos at]
      show ?thesis .
    qed (use new in \<open>auto simp: restarted_def\<close>)
  qed
qed

end
