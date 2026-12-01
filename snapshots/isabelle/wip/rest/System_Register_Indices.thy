theory System_Register_Indices
  imports Snapshots_Base.System_Root_Data_Link
begin

section \<open>The data of the register grows only by the data an operation awaits\<close>

text \<open>
  The indices of the register grow only by the data an operation awaits (register_indices_step).
\<close>

lemma root_step_generation_change:
  assumes "root_guarantee local shared"
    and "root_protocol_step local shared event local' shared'"
    and "generation (root_metadata shared') \<noteq> generation (root_metadata shared)"
  shows "\<exists>data expected new.
           event = Some (Root_answered (Published new))
           \<and> root_operation local = Some (Commit_root data expected new)
           \<and> root_store shared' = root_store shared
           \<and> generation (root_metadata shared') = new
           \<and> root_store shared (Index_generation_blob new) = Some (Repository_data_blob data)
           \<and> new \<noteq> empty_repo_gen"
proof -
  from assms(1) have ordered: "empty_repo_gen \<le> generation (root_metadata shared)"
    by (simp add: root_guarantee_def generations_ordered_def)
  from assms(2,3) show ?thesis
    unfolding root_protocol_step_def
  proof (elim disjE conjE exE)
    assume "root_set_pending_generation local shared local' shared'"
    with assms(3) show ?thesis
      by (auto simp: root_set_pending_generation_def set_pending_generation_task_def)
  next
    assume "root_ensure_safe_generation_exists local shared local' shared'"
    with assms(3) show ?thesis
      by (auto simp: root_ensure_safe_generation_exists_def blob_exists_def split: if_splits)
  next
    assume "root_mark_repo_corrupted local shared local' shared'"
    then obtain expected where "root_operation local = Some (Mark_root_corrupted expected)"
      by (auto simp: root_mark_repo_corrupted_def)
    from root_guarantee_operation[OF assms(1) this]
    show ?thesis by simp
  next
    assume "root_write_index_blob local shared local' shared'"
    with assms(3) show ?thesis
      by (auto simp: root_write_index_blob_def split: write_response.splits)
         (metis write_response.exhaust)
  next
    fix repository_data expected
    assume "root_start_write_index_gen repository_data expected local shared local' shared'"
    with assms(3) show ?thesis by (auto simp: root_start_write_index_gen_def)
  next
    fix new
    assume event: "event = Some (Root_answered (Published new))"
      and "root_set_safe_generation new local shared local' shared'"
    then obtain data expected metadata' where
      operation: "root_operation local = Some (Commit_root data expected new)"
      and task: "(True, metadata') = set_safe_generation_task expected new (root_metadata shared)"
      and "local' = local\<lparr>root_operation := None\<rparr>"
      and shared': "shared' = shared\<lparr>root_metadata := metadata'\<rparr>"
      by (auto simp: root_set_safe_generation_def)
    have ok: "expected = generation (root_metadata shared)" "expected < new"
      "root_store shared (Index_generation_blob new) = Some (Repository_data_blob data)"
      using root_guarantee_operation[OF assms(1) operation] by auto
    from task ok(1) have "generation metadata' = new"
      by (auto simp: set_safe_generation_task_def split: if_splits)
    with event operation shared' ok ordered show ?thesis by auto
  qed
qed

lemma register_indices_step:
  assumes "system_guarantee sys" and "link_root_data sys" and "system_step participants sys sys'"
  shows "register_indices sys' \<subseteq> register_indices sys
           \<union> finalize_indices (system_finalize sys) \<union> delete_indices (system_delete sys)
           \<union> unresolved_data_indices (system_store (system_common sys)) (system_metadata (system_common sys))"
proof (cases "generation (system_metadata (system_common sys')) = generation (system_metadata (system_common sys))")
  case same: True
  from assms(1) have intact: "intact (system_store (system_common sys))
                                 (generation (system_metadata (system_common sys)))"
    by (simp add: system_guarantee_def root_guarantee_def root_safe_generation_intact_def root_view_def)
  show ?thesis
  proof (cases "generation (system_metadata (system_common sys)) = empty_repo_gen")
    case True
    with same show ?thesis
      by (auto simp: register_indices_def safe_data_indices_def repository_data_at_def)
  next
    case False
    from intact obtain data where
      "repository_data_at (system_store (system_common sys))
         (generation (system_metadata (system_common sys))) = Some data"
      by (auto simp: intact_def)
    with False have blob: "system_store (system_common sys)
        (Index_generation_blob (generation (system_metadata (system_common sys))))
        = Some (Repository_data_blob data)"
      by (auto simp: repository_data_at_def split: option.splits blob_content.splits)
    from system_step_store(1)[OF assms(1,3)] blob
    have "system_store (system_common sys')
            (Index_generation_blob (generation (system_metadata (system_common sys))))
          = Some (Repository_data_blob data)
          \<or> system_store (system_common sys')
            (Index_generation_blob (generation (system_metadata (system_common sys)))) = None"
      by (metis option.distinct(1))
    with same False blob show ?thesis
      by (auto simp: register_indices_def safe_data_indices_def repository_data_at_def)
  qed
next
  case changed: False
  have root_moves: "Root_component \<in> participants"
  proof (rule ccontr)
    assume "Root_component \<notin> participants"
    from system_step_frame_metadata[OF assms(3) this] changed
    show False by simp
  qed
  from assms(1) have root_g: "root_guarantee (system_root sys) (root_view (system_common sys))"
    by (simp add: system_guarantee_def)
  from assms(3) root_moves changed show ?thesis
  proof (cases rule: system_step.cases)
    case (root_alone root_after shared_after)
    from root_step_generation_change[OF root_g root_alone(2)] changed root_alone(3)
    show ?thesis by (auto simp: root_inject_def root_view_def)
  next
    case (root_publish_finalize new_generation root_after shared_after snapshot_id expected existing new_data finalize_after sip_after)
    from root_step_generation_change[OF root_g root_publish_finalize(2)] changed root_publish_finalize(6)
    obtain data expected new where "root_operation (system_root sys) = Some (Commit_root
                                                                                 data
                                                                                 expected
                                                                                 new)"
      and "root_store shared_after = system_store (system_common sys)"
      and "generation (root_metadata shared_after) = new"
      and "system_store (system_common sys) (Index_generation_blob new) = Some (Repository_data_blob data)"
      and "new \<noteq> empty_repo_gen"
      by (auto simp: root_inject_def root_view_def)
    with assms(2) show ?thesis
      using root_publish_finalize(6)
      by (auto simp: link_root_data_def register_indices_def safe_data_indices_def
          repository_data_at_def root_inject_def finalize_indices_def delete_indices_def)
  next
    case (root_publish_delete publish_generation root_after shared_after publish_run publish_rewrite publish_data delete_after publish_sip)
    from root_step_generation_change[OF root_g root_publish_delete(2)] changed root_publish_delete(6)
    obtain data expected new where "root_operation (system_root sys) = Some (Commit_root
                                                                                 data
                                                                                 expected
                                                                                 new)"
      and "root_store shared_after = system_store (system_common sys)"
      and "generation (root_metadata shared_after) = new"
      and "system_store (system_common sys) (Index_generation_blob new) = Some (Repository_data_blob data)"
      and "new \<noteq> empty_repo_gen"
      by (auto simp: root_inject_def root_view_def)
    with assms(2) show ?thesis
      using root_publish_delete(6)
      by (auto simp: link_root_data_def register_indices_def safe_data_indices_def
          repository_data_at_def root_inject_def finalize_indices_def delete_indices_def)
  next
    case (root_fault_alone root_after shared_after)
    from root_fault_alone_step_metadata[OF root_fault_alone(2)] root_fault_alone(3) changed
    show ?thesis by (auto simp: root_inject_def root_view_def)
  next
    case (root_resolve_adopt candidate repository_data root_after shared_after sip_after)
    from assms(1) have fault_g: "root_fault_guarantee (system_root sys) (root_view (system_common sys))"
      by (simp add: system_guarantee_def root_fault_guarantee_iff)
    from root_resolve_adopt_data[OF fault_g root_fault_step_resolved[OF root_resolve_adopt(2)]]
    have facts: "generation (system_metadata (system_common sys)) \<le> candidate"
      "candidate \<le> pending_generation (system_metadata (system_common sys))"
      "generation (root_metadata shared_after) = candidate"
      "repository_data_at (system_store (system_common sys)) candidate = Some repository_data"
      "root_store shared_after = system_store (system_common sys)"
      by (simp_all add: root_view_def)
    from facts(3) changed root_resolve_adopt(4)
    have lt: "generation (system_metadata (system_common sys)) < candidate"
      using facts(1) by (auto simp: root_inject_def)
    have regs: "register_indices sys' = data_indices repository_data"
      using root_resolve_adopt(4) facts(3,4,5)
      by (simp add: register_indices_def safe_data_indices_def root_inject_def repository_data_at_def)
    have "data_indices repository_data
          \<subseteq> unresolved_data_indices (system_store (system_common sys)) (system_metadata (system_common sys))"
    proof
      fix index_id assume "index_id \<in> data_indices repository_data"
      with lt facts(2,4) show "index_id \<in> unresolved_data_indices (system_store (system_common sys))
                                               (system_metadata (system_common sys))"
        unfolding unresolved_data_indices_def safe_data_indices_def by auto
    qed
    with regs show ?thesis by blast
  qed (auto simp: system_step_frame_metadata)
qed

subsection \<open>The root blobs of the store\<close>

lemma root_step_blob_data:
  assumes "root_protocol_step local shared event local' shared'"
    and "root_store shared (Index_generation_blob root_generation) = None"
    and "root_store shared' (Index_generation_blob root_generation) = Some content"
  shows "\<exists>operation data. root_operation local = Some operation
                          \<and> root_write_data operation = Some data
                          \<and> content = Repository_data_blob data"
  using assms unfolding root_protocol_step_def
proof (elim disjE conjE exE)
  assume "root_set_pending_generation local shared local' shared'"
  with assms(2,3) show ?thesis by (auto simp: root_set_pending_generation_def)
next
  assume "root_ensure_safe_generation_exists local shared local' shared'"
  then have "root_store shared' = root_store shared"
    by (auto simp: root_ensure_safe_generation_exists_def dest: blob_exists_store split: if_splits)
  with assms(2,3) show ?thesis by simp
next
  assume "root_mark_repo_corrupted local shared local' shared'"
  with assms(2,3) show ?thesis by (auto simp: root_mark_repo_corrupted_def)
next
  assume "root_write_index_blob local shared local' shared'"
  then obtain repository_data expected new response repository_store' where
    operation: "root_operation local = Some (Write_root_blob repository_data expected new)"
    and written: "(response, repository_store') \<in>
        write_blob_atomic
            True
            (Index_generation_blob new)
            (Repository_data_blob repository_data)
            (root_store shared)"
    and shared': "shared' = shared\<lparr>root_store := repository_store'\<rparr>"
    and not_failed: "response \<noteq> Write_failed"
    by (auto simp: root_write_index_blob_def)
  show ?thesis
  proof (cases "root_generation = new")
    case True
    from write_blob_atomic_create_if_absent_absent[OF written _ not_failed] assms(2) True
    have "repository_store' = (root_store shared)(Index_generation_blob new \<mapsto> Repository_data_blob repository_data)"
      by simp
    with assms(3) shared' True operation show ?thesis by auto
  next
    case False
    from write_blob_atomic_frame[OF written] False
    have "repository_store' (Index_generation_blob root_generation)
        = root_store shared (Index_generation_blob root_generation)" by simp
    with assms(2,3) shared' show ?thesis by simp
  qed
next
  fix repository_data expected
  assume "root_start_write_index_gen repository_data expected local shared local' shared'"
  with assms(2,3) show ?thesis by (auto simp: root_start_write_index_gen_def)
next
  fix new
  assume "root_set_safe_generation new local shared local' shared'"
  with assms(2,3) show ?thesis by (auto simp: root_set_safe_generation_def)
qed

lemma system_step_root_blob_cases:
  assumes "system_step participants sys sys'" and "Root_component \<in> participants"
  shows "(\<exists>event root_after shared_after.
            (root_protocol_step
                 (system_root sys)
                 (root_view (system_common sys))
                 event
                 root_after
                 shared_after
             \<or> root_fault_alone_step
                   (system_root sys)
                   (root_view (system_common sys))
                   root_after
                   shared_after
             \<or> root_adopt_step
                   (system_root sys)
                   (root_view (system_common sys))
                   root_after
                   shared_after)
            \<and> system_store (system_common sys') = root_store shared_after)
         \<or> system_store (system_common sys') = system_store (system_common sys)"
  using assms
proof (cases rule: system_step.cases)
  case (root_resolve_adopt candidate repository_data root_after shared_after sip_after)
  from root_adopt_step_store[OF root_fault_step_adopt[OF root_resolve_adopt(2)]] root_resolve_adopt(4)
  show ?thesis by (auto simp: root_inject_def root_view_def)
qed (auto simp: root_inject_def)

text \<open>
  A root blob that appears holds the data of the write in flight, or (the copy of the resolution)
  data that the safe generation holds, or the data of a write that was reported failed and lands
  late.
\<close>

lemma system_step_root_blob_written:
  assumes "system_guarantee sys" and "system_step participants sys sys'"
    and "system_store (system_common sys) (Index_generation_blob root_generation) = None"
    and "system_store (system_common sys') (Index_generation_blob root_generation) = Some content"
  shows "(\<exists>operation data. root_operation (system_root sys) = Some operation
                           \<and> root_write_data operation = Some data
                           \<and> content = Repository_data_blob data)
         \<or> (\<exists>data. content = Repository_data_blob data
                   \<and> repository_data_at (system_store (system_common sys))
                        (generation (system_metadata (system_common sys))) = Some data)
         \<or> (\<exists>data. content = Repository_data_blob data
                   \<and> (root_generation, data) \<in> root_inflight (system_root sys))"
proof -
  have "system_store (system_common sys') (Index_generation_blob root_generation) \<noteq> None"
    using assms(4) by simp
  from system_step_store(2)[OF assms(1,2), rule_format, OF assms(3) this]
  have "Root_component \<in> participants" by (auto simp: new_blob_written_def)
  from system_step_root_blob_cases[OF assms(2) this]
  show ?thesis
  proof
    assume "\<exists>event root_after shared_after.
              (root_protocol_step
                   (system_root sys)
                   (root_view (system_common sys))
                   event
                   root_after
                   shared_after
               \<or> root_fault_alone_step
                     (system_root sys)
                     (root_view (system_common sys))
                     root_after
                     shared_after
               \<or> root_adopt_step
                     (system_root sys)
                     (root_view (system_common sys))
                     root_after
                     shared_after)
              \<and> system_store (system_common sys') = root_store shared_after"
    then obtain event root_after shared_after where
      step: "root_protocol_step
                 (system_root sys)
                 (root_view (system_common sys))
                 event
                 root_after
                 shared_after
             \<or> root_fault_alone_step
                   (system_root sys)
                   (root_view (system_common sys))
                   root_after
                   shared_after
             \<or> root_adopt_step
                   (system_root sys)
                   (root_view (system_common sys))
                   root_after
                   shared_after"
      and store: "system_store (system_common sys') = root_store shared_after" by blast
    from step show ?thesis
    proof (elim disjE)
      assume step: "root_protocol_step
                        (system_root sys)
                        (root_view (system_common sys))
                        event
                        root_after
                        shared_after"
      from root_step_blob_data[OF step _ assms(4)[unfolded store]] assms(3)
      show ?thesis by simp
    next
      assume step: "root_fault_alone_step
                        (system_root sys)
                        (root_view (system_common sys))
                        root_after
                        shared_after"
      from assms(1) have "root_fault_guarantee (system_root sys) (root_view (system_common sys))"
        by (simp add: system_guarantee_def root_fault_guarantee_iff)
      from root_fault_alone_step_blob_data[OF this step _ assms(4)[unfolded store]] assms(3)
      show ?thesis by (simp add: root_view_def)
    next
      assume step: "root_adopt_step
                        (system_root sys)
                        (root_view (system_common sys))
                        root_after
                        shared_after"
      from root_adopt_step_store[OF step] store
      have "system_store (system_common sys') = system_store (system_common sys)" by (simp add: root_view_def)
      with assms(3,4) show ?thesis by simp
    qed
  next
    assume "system_store (system_common sys') = system_store (system_common sys)"
    with assms(3,4) show ?thesis by simp
  qed
qed

text \<open>
  A write in flight after a step is one that was in flight, the write that failed in this step (its
  data is the data of the operation), or the copy that failed (the data at the safe generation).
\<close>

lemma system_step_inflight:
  assumes "system_guarantee sys" and "system_step participants sys sys'"
    and "(root_generation, data) \<in> root_inflight (system_root sys')"
  shows "(root_generation, data) \<in> root_inflight (system_root sys)
         \<or> (\<exists>operation. root_operation (system_root sys) = Some operation
                        \<and> root_write_data operation = Some data)
         \<or> repository_data_at (system_store (system_common sys))
              (generation (system_metadata (system_common sys))) = Some data"
proof (cases "Root_component \<in> participants")
  case False
  from system_step_frame_locals[OF assms(2)] False assms(3)
  show ?thesis by simp
next
  case True
  from assms(1) have fault: "root_fault_guarantee (system_root sys) (root_view (system_common sys))"
    by (simp add: system_guarantee_def root_fault_guarantee_iff)
  from system_step_root_cases[OF assms(2) True] show ?thesis
  proof (elim disjE)
    assume "\<exists>shared'. (root_protocol_step
                           (system_root sys)
                           (root_view (system_common sys))
                           None
                           (system_root sys')
                           shared'
                       \<or> root_fault_alone_step
                             (system_root sys)
                             (root_view (system_common sys))
                             (system_root sys')
                             shared'
                       \<or> root_adopt_step
                             (system_root sys)
                             (root_view (system_common sys))
                             (system_root sys')
                             shared')
                      \<and> system_common sys' = root_inject shared' (system_common sys)"
    then obtain shared' where step: "root_protocol_step
                                         (system_root sys)
                                         (root_view (system_common sys))
                                         None
                                         (system_root sys')
                                         shared'
                                     \<or> root_fault_alone_step
                                           (system_root sys)
                                           (root_view (system_common sys))
                                           (system_root sys')
                                           shared'
                                     \<or> root_adopt_step
                                           (system_root sys)
                                           (root_view (system_common sys))
                                           (system_root sys')
                                           shared'" by blast
    from step show ?thesis
    proof (elim disjE)
      assume "root_protocol_step
                  (system_root sys)
                  (root_view (system_common sys))
                  None
                  (system_root sys')
                  shared'"
      from root_protocol_step_inflight[OF this] assms(3)
      show ?thesis by simp
    next
      assume alone: "root_fault_alone_step
                         (system_root sys)
                         (root_view (system_common sys))
                         (system_root sys')
                         shared'"
      from root_fault_alone_step_inflight[OF fault alone] assms(3)
      show ?thesis
        by (auto simp: root_view_def)
    next
      assume "root_adopt_step
                  (system_root sys)
                  (root_view (system_common sys))
                  (system_root sys')
                  shared'"
      from root_adopt_step_inflight[OF this] assms(3)
      show ?thesis by simp
    qed
  next
    assume "\<exists>request. root_protocol_step
                          (system_root sys)
                          (root_view (system_common sys))
                          (Some (Root_requested request))
                          (system_root sys')
                          (root_view (system_common sys))
                      \<and> system_common sys' = system_common sys
                      \<and> either (finalizer_step
                                    (system_finalize sys)
                                    (finalize_view (system_common sys))
                                    (Some (Root_write_sent request))
                                    (system_finalize sys')
                                    (finalize_view (system_common sys)))
                         (delete_step
                              (system_delete sys)
                              (delete_view (system_common sys))
                              (Some (Delete_write_sent request))
                              (system_delete sys')
                              (delete_view (system_common sys)))"
    then obtain request where "root_protocol_step
                                   (system_root sys)
                                   (root_view (system_common sys))
                                   (Some (Root_requested request))
                                   (system_root sys')
                                   (root_view (system_common sys))" by blast
    from root_protocol_step_inflight[OF this] assms(3)
    show ?thesis by simp
  next
    assume "\<exists>result shared'. root_protocol_step
                                 (system_root sys)
                                 (root_view (system_common sys))
                                 (Some (Root_answered result))
                                 (system_root sys')
                                 shared'
                             \<and> system_common sys' = root_inject shared' (system_common sys)"
    then obtain result shared' where "root_protocol_step
                                          (system_root sys)
                                          (root_view (system_common sys))
                                          (Some (Root_answered result))
                                          (system_root sys')
                                          shared'" by blast
    from root_protocol_step_inflight[OF this] assms(3)
    show ?thesis by simp
  next
    assume "root_fault_step
                (system_root sys)
                (root_view (system_common sys))
                (Some (Root_answered Publish_failed))
                (system_root sys')
                (root_view (system_common sys))
            \<and> system_common sys' = system_common sys"
    then have "root_fault_step
                   (system_root sys)
                   (root_view (system_common sys))
                   (Some (Root_answered Publish_failed))
                   (system_root sys')
                   (root_view (system_common sys))" by blast
    with assms(3) show ?thesis
      by (auto simp: root_fault_step_def root_answer_publish_failed_def
          dest: root_protocol_step_inflight)
  next
    assume "system_takeover sys sys'"
    with assms(3) show ?thesis
      by (auto simp: takeover_inflight_def root_write_data_def
          split: option.splits root_write.splits)
  next
    assume "system_restart sys sys'"
    with assms(3) show ?thesis
      by (auto simp: takeover_inflight_def root_write_data_def
          split: option.splits root_write.splits)
  qed
qed

text \<open>A write in flight after a step is not above the pending generation after the step.\<close>

lemma system_step_inflight_below:
  assumes "system_guarantee sys" and "system_step participants sys sys'"
    and "(root_generation, data) \<in> root_inflight (system_root sys')"
  shows "root_generation \<le> pending_generation (system_metadata (system_common sys'))"
proof (cases "Root_component \<in> participants")
  case True
  from assms(1) have "root_fault_guarantee (system_root sys) (root_view (system_common sys))"
    by (simp add: system_guarantee_def root_fault_guarantee_iff)
  from root_fault_moved[OF assms(2) True this]
  have "inflight_roots_below (system_root sys') (root_view (system_common sys'))"
    by (simp add: root_fault_guarantee_def root_inflight_ok_def)
  with assms(3) show ?thesis by (auto simp: inflight_roots_below_def root_view_def)
next
  case False
  from system_step_frame_locals[OF assms(2)] False
  have root: "system_root sys' = system_root sys" by simp
  from system_step_frame_metadata[OF assms(2) False]
  have meta: "system_metadata (system_common sys') = system_metadata (system_common sys)" by simp
  from assms(1) have "inflight_roots_below (system_root sys) (root_view (system_common sys))"
    by (simp add: system_guarantee_def root_fault_clauses_def root_inflight_ok_def)
  with assms(3) root meta show ?thesis by (auto simp: inflight_roots_below_def root_view_def)
qed

lemma root_step_generation_mono:
  assumes "root_guarantee local shared" and "root_protocol_step local shared event local' shared'"
  shows "generation (root_metadata shared) \<le> generation (root_metadata shared')"
proof (cases "generation (root_metadata shared') = generation (root_metadata shared)")
  case True
  then show ?thesis by simp
next
  case False
  from root_step_generation_change[OF assms False]
  obtain data expected new where
    op: "root_operation local = Some (Commit_root data expected new)"
    and "generation (root_metadata shared') = new" by blast
  from root_guarantee_operation[OF assms(1) op] have "expected = generation (root_metadata shared)"
    "expected < new" by simp_all
  with \<open>generation (root_metadata shared') = new\<close> show ?thesis by simp
qed

lemma system_step_generation_mono:
  assumes "system_guarantee sys" and "system_step participants sys sys'"
  shows "generation (system_metadata (system_common sys))
           \<le> generation (system_metadata (system_common sys'))"
proof (cases "Root_component \<in> participants")
  case False
  from system_step_frame_metadata[OF assms(2) False]
  show ?thesis by simp
next
  case True
  from assms(1) have root_g: "root_guarantee (system_root sys) (root_view (system_common sys))"
    by (simp add: system_guarantee_def)
  from assms(2) True show ?thesis
  proof (cases rule: system_step.cases)
    case (root_alone root_after shared_after)
    from root_step_generation_mono[OF root_g root_alone(2)] root_alone(3)
    show ?thesis by (auto simp: root_inject_def root_view_def)
  next
    case (root_publish_finalize new_generation root_after shared_after snapshot_id expected existing new_data finalize_after sip_after)
    from root_step_generation_mono[OF root_g root_publish_finalize(2)] root_publish_finalize(6)
    show ?thesis by (auto simp: root_inject_def root_view_def)
  next
    case (root_publish_delete publish_generation root_after shared_after publish_run publish_rewrite publish_data delete_after publish_sip)
    from root_step_generation_mono[OF root_g root_publish_delete(2)] root_publish_delete(6)
    show ?thesis by (auto simp: root_inject_def root_view_def)
  next
    case (root_fault_alone root_after shared_after)
    from root_fault_alone_step_metadata[OF root_fault_alone(2)] root_fault_alone(3)
    show ?thesis by (auto simp: root_inject_def root_view_def)
  next
    case (root_resolve_adopt candidate repository_data root_after shared_after sip_after)
    from root_adopt_step_metadata[OF root_fault_step_adopt[OF root_resolve_adopt(2)]] root_resolve_adopt(4)
    show ?thesis by (auto simp: root_inject_def root_view_def)
  qed auto
qed

text \<open>
  The indices of the data of the unresolved roots grow only by the data an operation awaits: a root
  blob that appears holds the data of the write in flight, and one that was there holds the same
  data.
\<close>

lemma unresolved_data_indices_step:
  assumes "system_guarantee sys" and "link_root_data sys" and "system_step participants sys sys'"
  shows "unresolved_data_indices (system_store (system_common sys')) (system_metadata (system_common sys'))
           \<subseteq> unresolved_data_indices (system_store (system_common sys)) (system_metadata (system_common sys))
             \<union> register_indices sys
             \<union> finalize_indices (system_finalize sys) \<union> delete_indices (system_delete sys)
             \<union> inflight_data_indices (system_root sys) (system_metadata (system_common sys))"
proof
  fix index
  assume "index \<in> unresolved_data_indices (system_store (system_common sys')) (system_metadata (system_common sys'))"
  then obtain root_generation data where
    range: "generation (system_metadata (system_common sys')) < root_generation
            \<and> root_generation \<le> pending_generation (system_metadata (system_common sys'))"
    and at': "repository_data_at (system_store (system_common sys')) root_generation = Some data"
    and member: "index \<in> data_indices data"
    by (auto simp: unresolved_data_indices_def safe_data_indices_def split: option.splits)
  from assms(1) have root_g: "root_guarantee (system_root sys) (root_view (system_common sys))"
    and ordered: "empty_repo_gen \<le> generation (system_metadata (system_common sys))"
    by (simp_all add: system_guarantee_def root_guarantee_def generations_ordered_def root_view_def)
  from system_step_generation_mono[OF assms(1,3)] range
  have above: "generation (system_metadata (system_common sys)) < root_generation" by simp
  with ordered have not_empty: "root_generation \<noteq> empty_repo_gen" by simp
  from at' not_empty have blob': "system_store (system_common sys') (Index_generation_blob root_generation)
                                  = Some (Repository_data_blob data)"
    by (auto simp: repository_data_at_def split: option.splits blob_content.splits)
  show "index \<in> unresolved_data_indices (system_store (system_common sys)) (system_metadata (system_common sys))
            \<union> register_indices sys
            \<union> finalize_indices (system_finalize sys) \<union> delete_indices (system_delete sys)
            \<union> inflight_data_indices (system_root sys) (system_metadata (system_common sys))"
  proof (cases "system_store (system_common sys) (Index_generation_blob root_generation)")
    case None
    from system_step_root_blob_written[OF assms(1,3) None blob']
    have W: "(\<exists>operation data'. root_operation (system_root sys) = Some operation
                                \<and> root_write_data operation = Some data'
                                \<and> Repository_data_blob data = Repository_data_blob data')
             \<or> (\<exists>data'. Repository_data_blob data = Repository_data_blob data'
                        \<and> repository_data_at (system_store (system_common sys))
                            (generation (system_metadata (system_common sys))) = Some data')
             \<or> (\<exists>data'. Repository_data_blob data = Repository_data_blob data'
                        \<and> (root_generation, data') \<in> root_inflight (system_root sys))" .
    from W show ?thesis
    proof (elim disjE)
      assume "\<exists>operation data'. root_operation (system_root sys) = Some operation
                                \<and> root_write_data operation = Some data'
                                \<and> Repository_data_blob data = Repository_data_blob data'"
      then obtain operation data' where operation: "root_operation (system_root sys) = Some operation"
        and written: "root_write_data operation = Some data'" and same: "data = data'" by auto
      from assms(2)[unfolded link_root_data_def, rule_format, OF operation written] member same
      show ?thesis
        by (auto simp: finalize_indices_def delete_indices_def)
    next
      assume "\<exists>data'. Repository_data_blob data = Repository_data_blob data'
                      \<and> repository_data_at (system_store (system_common sys))
                          (generation (system_metadata (system_common sys))) = Some data'"
      then have at: "repository_data_at (system_store (system_common sys))
                            (generation (system_metadata (system_common sys))) = Some data" by simp
      with member show ?thesis
        by (auto simp: register_indices_def safe_data_indices_def)
    next
      assume "\<exists>data'. Repository_data_blob data = Repository_data_blob data'
                      \<and> (root_generation, data') \<in> root_inflight (system_root sys)"
      then have flight: "(root_generation, data) \<in> root_inflight (system_root sys)" by simp
      from assms(1) have "inflight_roots_below (system_root sys) (root_view (system_common sys))"
        by (simp add: system_guarantee_def root_fault_clauses_def root_inflight_ok_def)
      then have "root_generation \<le> pending_generation (system_metadata (system_common sys))"
        using flight unfolding inflight_roots_below_def root_view_def by auto
      with flight above member show ?thesis
        by (auto simp: inflight_data_indices_def)
    qed
  next
    case (Some old)
    from system_step_store(1)[OF assms(1,3), rule_format, of "Index_generation_blob root_generation"] Some blob'
    have blob: "system_store (system_common sys) (Index_generation_blob root_generation)
                = Some (Repository_data_blob data)" by auto
    from assms(1) have "roots_not_above_pending (system_root sys) (root_view (system_common sys))"
      by (simp add: system_guarantee_def root_guarantee_def)
    with Some have below: "root_generation \<le> pending_generation (system_metadata (system_common sys))"
      by (auto simp: roots_not_above_pending_def root_view_def)
    from blob not_empty have "repository_data_at (system_store (system_common sys)) root_generation = Some data"
      by (simp add: repository_data_at_def)
    with above below member show ?thesis
      by (auto simp: unresolved_data_indices_def safe_data_indices_def)
  qed
qed

text \<open>Two entries of the list with the same snapshot are the same entry.\<close>

lemma distinct_snapshots_same:
  assumes "distinct_snapshots state" and "entry \<in> set (entries state)" and "other \<in> set (entries state)"
    and "snapshot entry = snapshot other"
  shows "entry = other"
  using assms by (auto simp: distinct_snapshots_def distinct_map inj_on_def)

end
