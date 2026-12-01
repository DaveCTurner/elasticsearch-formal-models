theory System_Register_Restore_Data
  imports "System_Restore_Links"
begin

section \<open>The step that changes the generation of the register\<close>

text \<open>
  The step that changes the register's generation and the old data of the operation that awaits its publication (`link_old_data`).
\<close>

lemma system_step_register_cases:
  assumes "system_guarantee sys" and "system_step participants sys sys'"
  shows "generation (system_metadata (system_common sys')) = generation (system_metadata (system_common sys))
         \<or> (generation (system_metadata (system_common sys')) \<noteq> generation (system_metadata (system_common sys))
            \<and> (\<exists>new_generation root_after shared_after finalize_after sip_after.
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
                 \<rparr>))
         \<or> (generation (system_metadata (system_common sys')) \<noteq> generation (system_metadata (system_common sys))
            \<and> (\<exists>new_generation root_after shared_after delete_after sip_after run rewrite_map new_data.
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
                 \<rparr>))
         \<or> (generation (system_metadata (system_common sys')) \<noteq> generation (system_metadata (system_common sys))
            \<and> (\<exists>candidate repository_data root_after shared_after sip_after.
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
                 \<rparr>))"
proof (cases "generation (system_metadata (system_common sys')) = generation (system_metadata (system_common sys))")
  case True
  then show ?thesis by simp
next
  case changed: False
  have root_moves: "Root_component \<in> participants"
  proof (rule ccontr)
    assume "Root_component \<notin> participants"
    from system_step_frame_metadata[OF assms(2) this] changed
    show False by simp
  qed
  from assms(1) have root_g: "root_guarantee (system_root sys) (root_view (system_common sys))"
    by (simp add: system_guarantee_def)
  from assms(2) show ?thesis
  proof (cases rule: system_step.cases)
    case (root_alone root_after shared_after)
    from root_alone have rstep: "root_protocol_step
                                     (system_root sys)
                                     (root_view (system_common sys))
                                     None
                                     root_after
                                     shared_after"
      and eq: "sys' = sys\<lparr>
        system_root   := root_after,
        system_common := root_inject shared_after (system_common sys)
      \<rparr>"
      by blast+
    from changed eq have "generation (root_metadata shared_after)
                            \<noteq> generation (root_metadata (root_view (system_common sys)))"
      by (simp add: root_inject_def root_view_def)
    from root_step_generation_change[OF root_g rstep this]
    show ?thesis by simp
  next
    case (root_fault_alone root_after shared_after)
    from root_fault_alone_step_metadata[OF root_fault_alone(2)] root_fault_alone(3) changed
    show ?thesis by (auto simp: root_inject_def root_view_def)
  next
    case (root_publish_finalize new_generation root_after shared_after snapshot_id expected existing new_data finalize_after sip_after)
    from root_publish_finalize have rstep: "root_protocol_step
                                                (system_root sys)
                                                (root_view (system_common sys))
                                                (Some (Root_answered (Published new_generation)))
                                                root_after
                                                shared_after"
      and fstep: "finalizer_step
                      (system_finalize sys)
                      (finalize_view (system_common sys))
                      (Some (Root_published (Published new_generation)))
                      finalize_after
                      (finalize_view (system_common sys))"
      and eq: "sys' = sys\<lparr>
        system_root     := root_after,
        system_finalize := finalize_after,
        system_sip      := sip_after,
        system_common   := root_inject shared_after (system_common sys)
      \<rparr>"
      by blast+
    show ?thesis using changed rstep fstep eq by blast
  next
    case (root_publish_delete publish_generation root_after shared_after publish_run publish_rewrite publish_data delete_after publish_sip)
    show ?thesis using changed root_publish_delete by blast
  next
    case (root_resolve_adopt candidate repository_data root_after shared_after sip_after)
    show ?thesis using changed root_resolve_adopt by blast
  qed (use changed root_moves in auto)
qed

lemma commit_register_data:
  assumes "system_guarantee sys"
    and "root_protocol_step
             (system_root sys)
             (root_view (system_common sys))
             (Some (Root_answered result))
             root_after
             shared_after"
    and "generation (system_metadata (root_inject shared_after (system_common sys)))
           \<noteq> generation (system_metadata (system_common sys))"
  shows "\<exists>new. result = Published new
               \<and> new \<noteq> empty_repo_gen
               \<and> generation (system_metadata (root_inject shared_after (system_common sys))) = new
               \<and> system_store (root_inject shared_after (system_common sys)) = system_store (system_common sys)"
proof -
  from assms(1) have root_g: "root_guarantee (system_root sys) (root_view (system_common sys))"
    by (simp add: system_guarantee_def)
  from assms(3) have "generation (root_metadata shared_after)
                        \<noteq> generation (root_metadata (root_view (system_common sys)))"
    by (simp add: root_inject_def root_view_def)
  from root_step_generation_change[OF root_g assms(2) this]
  show ?thesis by (auto simp: root_inject_def root_view_def)
qed

subsection \<open>The old data of the operation that awaits its publication\<close>

lemma finalize_register_data:
  assumes "system_guarantee sys" and "link_finalize_slot sys" and "link_delete_slot sys"
    and "link_register_safe sys" and "link_expected_safe sys"
    and "system_finalize sys = Some (Write_snapshot_metadata
                                         snapshot_id
                                         results
                                         expected
                                         existing
                                         metas
                                         outstanding)"
  shows "register_data sys = Some existing"
proof -
  have "finalize_position_expected (Write_snapshot_metadata
                                        snapshot_id
                                        results
                                        expected
                                        existing
                                        metas
                                        outstanding)
        =
         Some expected" by simp
  from expected_is_register_generation(1)[OF assms(4,5) assms(6) this]
  have gen: "expected = generation (system_metadata (system_common sys))" .
  from assms(1,6) have "finalize_position_ok (finalize_view (system_common sys))
      (Write_snapshot_metadata snapshot_id results expected existing metas outstanding)"
    by (simp add: system_guarantee_def finalizer_guarantee_def)
  then have "repository_data_at (system_store (system_common sys)) expected = Some existing"
    by (auto simp: finalize_view_def)
  with gen show ?thesis by (simp add: register_data_def)
qed

lemma delete_register_data:
  assumes "system_guarantee sys" and "link_finalize_slot sys" and "link_delete_slot sys"
    and "link_register_safe sys" and "link_expected_safe sys"
    and "system_delete sys = Some (Rewrite_shards run rewrite_map)"
  shows "register_data sys = Some (run_old run)"
proof -
  have "delete_position_expected (Rewrite_shards run rewrite_map) = Some (run_expected run)" by simp
  from expected_is_register_generation(2)[OF assms(4,5) assms(6) this]
  have gen: "run_expected run = generation (system_metadata (system_common sys))" .
  from assms(1,6) have "delete_position_ok (delete_view (system_common sys)) (Rewrite_shards run rewrite_map)"
    by (simp add: system_guarantee_def delete_guarantee_def)
  then have "repository_data_at (system_store (system_common sys)) (run_expected run) = Some (run_old run)"
    by (auto simp: delete_view_def)
  with gen show ?thesis by (simp add: register_data_def)
qed

text \<open>
  The register holds the old data of the operation that awaits its publication, as long as the root
  operation is not a failure: after an indeterminate failure the register may hold the data of a
  write that did land (adopted), while the operation still carries the data it read.
\<close>

definition old_data_awaiting :: "system \<Rightarrow> bool"
  where "old_data_awaiting sys =
    ((\<forall>snapshot_id expected existing new_data.
        system_finalize sys = Some (Finalizer_Contract.Await_publication
                                        snapshot_id
                                        expected
                                        existing
                                        new_data)
        \<longrightarrow> register_data sys = Some existing)
     \<and> (\<forall>run rewrite_map new_data.
        system_delete sys = Some (Delete_Snapshots_Contract.Await_publication
                                      run
                                      rewrite_map
                                      new_data)
        \<longrightarrow> register_data sys = Some (run_old run)))"

definition link_old_data :: "system \<Rightarrow> bool"
  where "link_old_data sys =
    (root_failing_operation (root_operation (system_root sys)) \<or> old_data_awaiting sys)"

lemma link_old_data_awaiting:
  assumes "link_old_data sys" and "\<not> root_failing_operation (root_operation (system_root sys))"
  shows "old_data_awaiting sys"
  using assms by (simp add: link_old_data_def)

lemma link_old_data_initial:
  assumes "system_initial sys"
  shows "link_old_data sys"
  using assms
  by (simp add: link_old_data_def old_data_awaiting_def system_initial_def finalizer_initial_def delete_initial_def)

lemma adoption_leaves_failing:
  assumes "root_fault_step
               local
               shared
               (Some (Root_resolved candidate repository_data))
               local'
               shared'"
  shows "root_failing_operation (root_operation local')"
proof -
  from root_adopt_step_unfold[OF root_fault_step_adopt[OF assms]]
  show ?thesis by (auto simp: root_failing_operation_def split: if_splits)
qed

text \<open>
  A failing root operation ends only with the answer of the failure, which ends the position of the
  operation's requester.
\<close>

lemma failing_end_no_awaiting_position:
  assumes step: "system_step participants sys sys'"
    and slot_finalize: "link_finalize_slot sys" and slot_delete: "link_delete_slot sys"
    and failing: "root_failing_operation (root_operation (system_root sys))"
    and ended: "\<not> root_failing_operation (root_operation (system_root sys'))"
  shows "\<not> finalize_awaits (system_finalize sys')" and "\<not> delete_awaits (system_delete sys')"
proof -
  have root_moves: "Root_component \<in> participants"
  proof (rule ccontr)
    assume "Root_component \<notin> participants"
    from system_step_frame_locals[OF step] this failing ended
    show False by simp
  qed
  have "\<not> finalize_awaits (system_finalize sys') \<and> \<not> delete_awaits (system_delete sys')"
    using step
  proof (cases rule: system_step.cases)
    case (root_alone root_after shared_after)
    have rf: "root_fault_step
                  (system_root sys)
                  (root_view (system_common sys))
                  None
                  root_after
                  shared_after"
      unfolding root_fault_step_def using root_alone(2) by blast
    have ended_after: "\<not> root_failing_operation (root_operation root_after)"
      using ended root_alone by simp
    from root_fault_step_failing_ends[OF rf failing ended_after]
    show ?thesis by simp
  next
    case (root_fault_alone root_after shared_after)
    have rf: "root_fault_step
                  (system_root sys)
                  (root_view (system_common sys))
                  None
                  root_after
                  shared_after"
      unfolding root_fault_step_def using root_fault_alone(2) by (auto simp: root_fault_alone_step_def)
    have ended_after: "\<not> root_failing_operation (root_operation root_after)"
      using ended root_fault_alone by simp
    from root_fault_step_failing_ends[OF rf failing ended_after]
    show ?thesis by simp
  next
    case (root_fail_answer_finalize root_after snapshot_id expected existing new_data finalize_after sip_after)
    from finalizer_fault_step_publish_failed[OF root_fail_answer_finalize(4)]
    have "finalize_after = None" by simp
    moreover have "\<not> delete_awaits (system_delete sys)"
    proof
      assume "delete_awaits (system_delete sys)"
      then obtain run rewrite_map new_data' where
        dpos: "system_delete sys = Some (Delete_Snapshots_Contract.Await_publication
                                             run
                                             rewrite_map
                                             new_data')"
        by (auto simp: delete_awaits_def)
      show False by (rule slots_exclusive[OF slot_finalize slot_delete root_fail_answer_finalize(3) _ dpos]) simp_all
    qed
    ultimately show ?thesis using root_fail_answer_finalize
      by (simp add: finalize_awaits_def delete_awaits_def)
  next
    case (root_fail_answer_delete root_after run rewrite_map new_data delete_after sip_after)
    from delete_fault_step_publish_failed[OF root_fail_answer_delete(4)]
    have "delete_after = None" by simp
    moreover have "\<not> finalize_awaits (system_finalize sys)"
    proof
      assume "finalize_awaits (system_finalize sys)"
      then obtain snapshot_id expected existing new_data' where
        fpos: "system_finalize sys = Some (Finalizer_Contract.Await_publication
                                               snapshot_id
                                               expected
                                               existing
                                               new_data')"
        by (auto simp: finalize_awaits_def)
      show False by (rule slots_exclusive[OF slot_finalize slot_delete fpos _ root_fail_answer_delete(3)]) simp_all
    qed
    ultimately show ?thesis using root_fail_answer_delete
      by (simp add: finalize_awaits_def delete_awaits_def)
  next
    case (root_resolve_adopt candidate repository_data root_after shared_after sip_after)
    have ended_after: "\<not> root_failing_operation (root_operation root_after)"
      using ended root_resolve_adopt by simp
    from root_fault_step_failing_ends[OF root_resolve_adopt(2) failing ended_after]
    show ?thesis by simp
  next
    case (root_request_finalize request finalize_after root_after)
    have rf: "root_fault_step
                  (system_root sys)
                  (root_view (system_common sys))
                  (Some (Root_requested request))
                  root_after
                  (root_view (system_common sys))"
      unfolding root_fault_step_def using root_request_finalize(3) by blast
    have ended_after: "\<not> root_failing_operation (root_operation root_after)"
      using ended root_request_finalize by simp
    from root_fault_step_failing_ends[OF rf failing ended_after]
    show ?thesis by simp
  next
    case (root_publish_finalize new_generation root_after shared_after snapshot_id expected existing new_data
        finalize_after sip_after)
    from root_published_not_failing[OF root_publish_finalize(2)] failing
    show ?thesis by simp
  next
    case (root_request_delete request delete_after root_after)
    have rf: "root_fault_step
                  (system_root sys)
                  (root_view (system_common sys))
                  (Some (Root_requested request))
                  root_after
                  (root_view (system_common sys))"
      unfolding root_fault_step_def using root_request_delete(3) by blast
    have ended_after: "\<not> root_failing_operation (root_operation root_after)"
      using ended root_request_delete by simp
    from root_fault_step_failing_ends[OF rf failing ended_after]
    show ?thesis by simp
  next
    case (root_publish_delete new_generation root_after shared_after run rewrite_map new_data delete_after sip_after)
    from root_published_not_failing[OF root_publish_delete(2)] failing
    show ?thesis by simp
  qed (use root_moves in \<open>auto simp: finalize_awaits_def delete_awaits_def\<close>)
  then show "\<not> finalize_awaits (system_finalize sys')" and "\<not> delete_awaits (system_delete sys')" by simp_all
qed

lemma link_old_data_step:
  assumes "system_guarantee sys" and "root_guarantee (system_root sys') (root_view (system_common sys'))"
    and "link_finalize_slot sys"
    and "link_delete_slot sys" and "link_register_safe sys" and "link_expected_safe sys"
    and "link_old_data sys" and step: "system_step participants sys sys'"
  shows "link_old_data sys'"
proof (cases "root_failing_operation (root_operation (system_root sys'))")
  case True
  then show ?thesis by (simp add: link_old_data_def)
next
  case ended: False
  show ?thesis
  proof (cases "root_failing_operation (root_operation (system_root sys))")
    case failing: True
    from failing_end_no_awaiting_position[OF step assms(3,4) failing ended]
    have "old_data_awaiting sys'"
      by (auto simp: old_data_awaiting_def finalize_awaits_def delete_awaits_def)
    then show ?thesis by (simp add: link_old_data_def)
  next
    case settled: False
    from link_old_data_awaiting[OF assms(7) settled]
    have ccore: "old_data_awaiting sys" .
    note cases3 = system_step_register_cases[OF assms(1) step]
    have "old_data_awaiting sys'"
    unfolding old_data_awaiting_def
  proof (intro conjI allI impI)
    fix snapshot_id expected existing new_data
    assume pos': "system_finalize sys' = Some (Finalizer_Contract.Await_publication
                                                   snapshot_id
                                                   expected
                                                   existing
                                                   new_data)"
    from cases3 show "register_data sys' = Some existing"
    proof (elim disjE conjE)
      assume same: "generation (system_metadata (system_common sys'))
                      = generation (system_metadata (system_common sys))"
      have prev: "register_data sys = Some existing"
      proof (cases "system_finalize sys' = system_finalize sys")
        case True
        with pos' ccore show ?thesis by (simp add: old_data_awaiting_def)
      next
        case False
        from system_step_finalize_move[OF step False]
        obtain event shared' where
          fstep: "finalizer_step
                      (system_finalize sys)
                      (finalize_view (system_common sys))
                      event
                      (system_finalize sys')
                      shared'" using pos' by auto
        from finalizer_step_shape[OF fstep] pos'
        obtain results metas where pos: "system_finalize sys = Some (Write_snapshot_metadata
                                                                         snapshot_id
                                                                         results
                                                                         expected
                                                                         existing
                                                                         metas
                                                                         {})"
          by (elim disjE exE conjE) auto
        from finalize_register_data[OF assms(1,3,4,5,6) pos]
        show ?thesis .
      qed
      from register_data_kept[OF assms(1,2) step same prev]
      show ?thesis .
    next
      assume "generation (system_metadata (system_common sys')) \<noteq> generation (system_metadata (system_common sys))"
        and "\<exists>new_generation root_after shared_after finalize_after sip_after.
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
      then obtain new_generation root_after shared_after finalize_after sip_after where
        fstep: "finalizer_step
                    (system_finalize sys)
                    (finalize_view (system_common sys))
                    (Some (Root_published (Published new_generation)))
                    finalize_after
                    (finalize_view (system_common sys))"
        and eq: "sys' = sys\<lparr>
          system_root     := root_after,
          system_finalize := finalize_after,
          system_sip      := sip_after,
          system_common   := root_inject shared_after (system_common sys)
        \<rparr>" by blast
      from eq pos' have "finalize_after = Some (Finalizer_Contract.Await_publication
                                                    snapshot_id
                                                    expected
                                                    existing
                                                    new_data)" by simp
      from finalizer_step_shape[OF fstep] this show ?thesis by auto
    next
      assume "generation (system_metadata (system_common sys')) \<noteq> generation (system_metadata (system_common sys))"
        and "\<exists>new_generation root_after shared_after delete_after sip_after run rewrite_map new_data.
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
      then obtain new_generation root_after shared_after delete_after sip_after publish_run publish_rewrite publish_data where
        dstep: "delete_step
                    (system_delete sys)
                    (delete_view (system_common sys))
                    (Some (Delete_published (Published new_generation) (entry_indices (system_sip sys))))
                    delete_after
                    (delete_view (system_common sys))"
        and pos: "system_delete sys = Some (Delete_Snapshots_Contract.Await_publication
                                                publish_run
                                                publish_rewrite
                                                publish_data)"
        and sip: "sip_step
                      (system_sip sys)
                      (Some (Receive_delete_published new_generation (delete_done_shard_generations publish_data)))
                      sip_after"
        and eq: "sys' = sys\<lparr>
          system_root   := root_after,
          system_delete := delete_after,
          system_sip    := sip_after,
          system_common := root_inject shared_after (system_common sys)
        \<rparr>" by blast
      from eq pos' have fin: "system_finalize sys = Some (Finalizer_Contract.Await_publication
                                                              snapshot_id
                                                              expected
                                                              existing
                                                              new_data)" by simp
      from delete_step_shape[OF dstep] obtain run rewrite_map new_data' where
        dpos: "system_delete sys = Some (Delete_Snapshots_Contract.Await_publication
                                             run
                                             rewrite_map
                                             new_data')"
        by auto
      have False by (rule slots_exclusive[OF assms(3,4) fin _ dpos]) simp_all
      then show ?thesis ..
    next
      assume "generation (system_metadata (system_common sys')) \<noteq> generation (system_metadata (system_common sys))"
        and "\<exists>candidate repository_data root_after shared_after sip_after.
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
        rstep: "root_fault_step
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
      from adoption_leaves_failing[OF rstep] eq ended
      show ?thesis by simp
    qed
  next
    fix run rewrite_map new_data
    assume pos': "system_delete sys' = Some (Delete_Snapshots_Contract.Await_publication
                                                 run
                                                 rewrite_map
                                                 new_data)"
    from cases3 show "register_data sys' = Some (run_old run)"
    proof (elim disjE conjE)
      assume same: "generation (system_metadata (system_common sys'))
                      = generation (system_metadata (system_common sys))"
      have prev: "register_data sys = Some (run_old run)"
      proof (cases "system_delete sys' = system_delete sys")
        case True
        with pos' ccore show ?thesis by (simp add: old_data_awaiting_def)
      next
        case False
        have present: "system_delete sys' \<noteq> None" using pos' by simp
        from system_step_delete_move[OF step False present]
        obtain event shared' where
          dstep: "delete_step
                      (system_delete sys)
                      (delete_view (system_common sys))
                      event
                      (system_delete sys')
                      shared'" by blast
        from delete_step_to_await[OF dstep pos'] obtain rewrite_map' where
          pos: "system_delete sys = Some (Rewrite_shards run rewrite_map')" by blast
        from delete_register_data[OF assms(1,3,4,5,6) pos]
        show ?thesis .
      qed
      from register_data_kept[OF assms(1,2) step same prev]
      show ?thesis .
    next
      assume "generation (system_metadata (system_common sys')) \<noteq> generation (system_metadata (system_common sys))"
        and "\<exists>new_generation root_after shared_after finalize_after sip_after.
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
      then obtain new_generation root_after shared_after finalize_after sip_after where
        fstep: "finalizer_step
                    (system_finalize sys)
                    (finalize_view (system_common sys))
                    (Some (Root_published (Published new_generation)))
                    finalize_after
                    (finalize_view (system_common sys))"
        and eq: "sys' = sys\<lparr>
          system_root     := root_after,
          system_finalize := finalize_after,
          system_sip      := sip_after,
          system_common   := root_inject shared_after (system_common sys)
        \<rparr>" by blast
      from eq pos' have dpos: "system_delete sys = Some (Delete_Snapshots_Contract.Await_publication
                                                             run
                                                             rewrite_map
                                                             new_data)" by simp
      from finalizer_step_shape[OF fstep] obtain snapshot_id expected existing new_data' where
        fin: "system_finalize sys = Some (Finalizer_Contract.Await_publication
                                              snapshot_id
                                              expected
                                              existing
                                              new_data')"
        by auto
      have False by (rule slots_exclusive[OF assms(3,4) fin _ dpos]) simp_all
      then show ?thesis ..
    next
      assume "generation (system_metadata (system_common sys')) \<noteq> generation (system_metadata (system_common sys))"
        and "\<exists>new_generation root_after shared_after delete_after sip_after run rewrite_map new_data.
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
      then obtain new_generation root_after shared_after delete_after sip_after publish_run publish_rewrite publish_data where
        dstep: "delete_step
                    (system_delete sys)
                    (delete_view (system_common sys))
                    (Some (Delete_published (Published new_generation) (entry_indices (system_sip sys))))
                    delete_after
                    (delete_view (system_common sys))"
        and pos: "system_delete sys = Some (Delete_Snapshots_Contract.Await_publication
                                                publish_run
                                                publish_rewrite
                                                publish_data)"
        and sip: "sip_step
                      (system_sip sys)
                      (Some (Receive_delete_published new_generation (delete_done_shard_generations publish_data)))
                      sip_after"
        and eq: "sys' = sys\<lparr>
          system_root   := root_after,
          system_delete := delete_after,
          system_sip    := sip_after,
          system_common := root_inject shared_after (system_common sys)
        \<rparr>" by blast
      from eq pos' have "delete_after = Some (Delete_Snapshots_Contract.Await_publication
                                                  run
                                                  rewrite_map
                                                  new_data)" by simp
      from delete_step_shape[OF dstep] this show ?thesis by auto
    next
      assume "generation (system_metadata (system_common sys')) \<noteq> generation (system_metadata (system_common sys))"
        and "\<exists>candidate repository_data root_after shared_after sip_after.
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
        rstep: "root_fault_step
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
      from adoption_leaves_failing[OF rstep] eq ended
      show ?thesis by simp
    qed
  qed
    then show ?thesis by (simp add: link_old_data_def)
  qed
qed

end
