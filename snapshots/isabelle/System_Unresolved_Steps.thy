theory System_Unresolved_Steps
  imports System_Handed_Copy System_Obligations
begin

section \<open>The clauses about the data of a failed write keep holding\<close>

text \<open>
  Every step keeps the clauses of @{const link_unresolved}. While a failed write is unresolved no write
  is in flight, so the copy, the handed set and the safe generation move only by the failure of a
  finalize (which hands its generations over) and by the adoption of a root blob (which empties the set).
\<close>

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
    root_answer_publish_failed_def root_resolve_adopt_def root_late_landing_def
  by (elim disjE exE conjE)
     (auto simp: set_pending_generation_task_def set_safe_generation_task_def
        resolve_generation_task_def mark_repo_corrupted_task_def root_guarantee_def
        split: if_splits write_response.splits)

lemma root_fault_step_quiet:
  assumes "root_fault_step local shared event local' shared'"
    and "root_resolving_operation (root_operation local)"
    and "generation (root_metadata shared) < pending_generation (root_metadata shared)"
    and "\<forall>candidate repository_data. event \<noteq> Some (Root_resolved candidate repository_data)"
  shows "root_resolving_operation (root_operation local')
         \<and> root_metadata shared' = root_metadata shared"
proof -
  note op = assms(2)
  from assms(1) have "root_protocol_step local shared event local' shared'
                      \<or> (event = None \<and> root_write_index_blob_failed local shared local' shared')
                      \<or> (event = None \<and> root_start_resolution local shared local' shared')
                      \<or> (event = None \<and> root_resolve_list local shared local' shared')
                      \<or> (event = None \<and> root_resolve_read local shared local' shared')
                      \<or> (event = None \<and> root_resolve_copy local shared local' shared')
                      \<or> (event = None \<and> root_late_landing local shared local' shared')
                      \<or> (event = Some (Root_answered Publish_failed)
                         \<and> root_answer_publish_failed local shared local' shared')"
    using assms(4) unfolding root_fault_step_def by blast
  then show ?thesis
  proof (elim disjE)
    assume "root_protocol_step local shared event local' shared'"
    with op assms(3) show ?thesis
      unfolding root_protocol_step_def root_set_pending_generation_def
        root_ensure_safe_generation_exists_def root_mark_repo_corrupted_def root_write_index_blob_def
        root_start_write_index_gen_def root_set_safe_generation_def root_quiet_operation_def
        root_resolving_operation_def
      by (elim disjE exE conjE) (auto split: option.splits)
  next
    assume "event = None \<and> root_write_index_blob_failed local shared local' shared'"
    with op show ?thesis
      by (auto simp: root_write_index_blob_failed_def root_quiet_operation_def root_resolving_operation_def
          split: option.splits)
  next
    assume "event = None \<and> root_start_resolution local shared local' shared'"
    then show ?thesis
      by (auto simp: root_start_resolution_def root_quiet_operation_def root_resolving_operation_def)
  next
    assume "event = None \<and> root_resolve_list local shared local' shared'"
    then show ?thesis
      by (auto simp: root_resolve_list_def root_quiet_operation_def root_resolving_operation_def)
  next
    assume "event = None \<and> root_resolve_read local shared local' shared'"
    then show ?thesis
      by (auto simp: root_resolve_read_def root_quiet_operation_def root_resolving_operation_def)
  next
    assume "event = None \<and> root_resolve_copy local shared local' shared'"
    then obtain latest repository_data response where
      "root_operation local' = (case response of
                                  Write_succeeded \<Rightarrow> Some (Resolve_adopt
                                                              latest
                                                              (generation (root_metadata shared) + 1)
                                                              repository_data)
                                | Already_exists \<Rightarrow> Some Resolve_list
                                | Write_failed \<Rightarrow> Some Fail_publish)"
      and "root_metadata shared' = root_metadata shared"
      unfolding root_resolve_copy_def by auto
    then show ?thesis
      by (cases response) (auto simp: root_quiet_operation_def root_resolving_operation_def)
  next
    assume "event = None \<and> root_late_landing local shared local' shared'"
    with op show ?thesis by (auto simp: root_late_landing_def)
  next
    assume "event = Some (Root_answered Publish_failed)
            \<and> root_answer_publish_failed local shared local' shared'"
    then show ?thesis
      by (auto simp: root_answer_publish_failed_def root_quiet_operation_def root_resolving_operation_def)
  qed
qed

lemma root_published_commit:
  assumes "root_protocol_step local shared (Some (Root_answered (Published new))) local' shared'"
  shows "\<exists>repository_data expected. root_operation local = Some (Commit_root
                                                                     repository_data
                                                                     expected
                                                                     new)"
  using assms
  by (auto simp: root_protocol_step_def root_set_safe_generation_def)


lemma root_protocol_fault_step: "root_protocol_step local shared event local' shared' \<Longrightarrow> root_fault_step
                                                                                            local
                                                                                            shared
                                                                                            event
                                                                                            local'
                                                                                            shared'"
  by (simp add: root_fault_step_def)

lemma root_fault_step_unresolved:
  assumes "root_fault_step local shared event local' shared'"
    and "pending_generation (root_metadata shared) \<le> generation (root_metadata shared) + 1"
    and "root_guarantee local shared"
    and "\<forall>candidate repository_data. event \<noteq> Some (Root_resolved candidate repository_data)"
  shows "pending_generation (root_metadata shared') \<le> generation (root_metadata shared') + 1
         \<and> (generation (root_metadata shared) < pending_generation (root_metadata shared)
            \<and> root_resolving_operation (root_operation local)
            \<longrightarrow> generation (root_metadata shared') < pending_generation (root_metadata shared')
              \<and> root_resolving_operation (root_operation local'))"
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
              \<and> root_resolving_operation (root_operation (system_root sys')))"
proof -
  from guarantee have rg: "root_guarantee (system_root sys) (root_view (system_common sys))"
    by (simp add: system_guarantee_def)
  from roots have b1: "pending_generation (system_metadata (system_common sys))
                         \<le> generation (system_metadata (system_common sys)) + 1"
    and b2: "system_unresolved sys \<noteq> {} \<longrightarrow> generation (system_metadata (system_common sys))
               < pending_generation (system_metadata (system_common sys))
                                          \<and> root_resolving_operation (root_operation (system_root sys))"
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
      have fs: "root_fault_step
                    (system_root sys)
                    (root_view (system_common sys))
                    None
                    root_after
                    shared_after"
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
      show ?thesis by (auto simp: root_quiet_operation_def root_resolving_operation_def root_inject_def root_view_def)
    next
      case (root_publish_delete new_generation root_after shared_after run rewrite_map new_data delete_after sip_after)
      from root_published_commit[OF root_publish_delete(2)] b2 root_publish_delete
        root_fault_step_pending_bound[OF root_protocol_fault_step[OF root_publish_delete(2)] b1' rg]
      show ?thesis by (auto simp: root_quiet_operation_def root_resolving_operation_def root_inject_def root_view_def)
    next
      case (root_fail_answer_finalize root_after snapshot_id expected existing new_data finalize_after sip_after)
      from root_fault_step_answer_failed[OF root_fail_answer_finalize(2)] root_fail_answer_finalize b1 b2
      show ?thesis by (auto simp: root_view_def root_quiet_operation_def root_resolving_operation_def split: if_splits)
    next
      case (root_fail_answer_delete root_after run rewrite_map new_data delete_after sip_after)
      from root_fault_step_answer_failed[OF root_fail_answer_delete(2)] root_fail_answer_delete b1 b2
      show ?thesis by (auto simp: root_view_def root_quiet_operation_def root_resolving_operation_def split: if_splits)
    next
      case (root_resolve_adopt candidate repository_data root_after shared_after sip_after)
      from guarantee have rfg: "root_fault_guarantee (system_root sys) (root_view (system_common sys))"
        by (simp add: system_guarantee_def root_fault_guarantee_iff)
      from root_fault_step_resolved[OF root_resolve_adopt(2)]
      have ra: "root_resolve_adopt
                    candidate
                    repository_data
                    (system_root sys)
                    (root_view (system_common sys))
                    root_after
                    shared_after" .
      from root_resolve_adopt_data[OF rfg ra] root_adopt_step_metadata[OF root_fault_step_adopt[OF root_resolve_adopt(2)]]
        root_fault_step_pending_bound[OF root_resolve_adopt(2) b1' rg] b1 b2 root_resolve_adopt(4)
      show ?thesis
        using ra
        by (auto simp: root_inject_def root_view_def root_resolve_adopt_def root_resolving_operation_def
            split: if_splits)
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
    root_answer_publish_failed_def root_resolve_adopt_def root_late_landing_def root_writing_operation_def
  by (elim disjE exE conjE) (auto simp: root_guarantee_def split: option.splits if_splits write_response.splits)

lemma land_blob_new:
  assumes "land_blob fail_if_already_exists blob_name content repository_store other = Some stored"
    and "repository_store other = None"
  shows "other = blob_name \<and> stored = content"
proof -
  from land_blob_cases[of fail_if_already_exists blob_name content repository_store]
  show ?thesis
  proof
    assume "land_blob fail_if_already_exists blob_name content repository_store = repository_store"
    with assms show ?thesis by simp
  next
    assume "land_blob fail_if_already_exists blob_name content repository_store
            = repository_store(blob_name \<mapsto> content)"
    with assms show ?thesis by (auto split: if_splits)
  qed
qed

lemma root_fault_step_new_flight:
  assumes "root_fault_step local shared None local' shared'" and "root_guarantee local shared"
    and "(root_generation, data) \<in> root_inflight local'"
    and "(root_generation, data) \<notin> root_inflight local"
    and "root_operation local = Some operation" and "root_write_data operation = Some data"
  shows "root_writing_operation (root_operation local')"
proof -
  from assms(1) have "root_protocol_step local shared None local' shared'
                      \<or> root_fault_alone_step local shared local' shared'"
    by (auto simp: root_fault_step_def root_fault_alone_step_def)
  then show ?thesis
  proof
    assume "root_protocol_step local shared None local' shared'"
    from root_protocol_step_inflight[OF this] assms(3,4)
    show ?thesis by simp
  next
    assume alone: "root_fault_alone_step local shared local' shared'"
    from alone show ?thesis unfolding root_fault_alone_step_def
    proof (elim disjE)
      assume "root_write_index_blob_failed local shared local' shared'"
      then show ?thesis by (auto simp: root_write_index_blob_failed_def root_writing_operation_def)
    next
      assume "root_start_resolution local shared local' shared'"
      with assms(3,4) show ?thesis by (auto simp: root_start_resolution_def)
    next
      assume "root_resolve_list local shared local' shared'"
      with assms(3,4) show ?thesis by (auto simp: root_resolve_list_def)
    next
      assume "root_resolve_read local shared local' shared'"
      with assms(3,4) show ?thesis by (auto simp: root_resolve_read_def)
    next
      assume "root_resolve_copy local shared local' shared'"
      with assms(5,6) show ?thesis by (auto simp: root_resolve_copy_def)
    next
      assume "root_late_landing local shared local' shared'"
      with assms(3,4) show ?thesis by (auto simp: root_late_landing_def)
    qed
  qed
qed

lemma root_fault_step_new_blob_writing:
  assumes "root_fault_step local shared event local' shared'"
    and "root_store shared (Index_generation_blob root_generation) = None"
    and "root_operation local = Some operation" and "root_write_data operation = Some data"
    and "root_store shared' (Index_generation_blob root_generation) = Some (Repository_data_blob data)"
    and "root_guarantee local' shared'"
  shows "root_writing_operation (root_operation local')
         \<or> (root_generation, data) \<in> root_inflight local"
  using assms
  unfolding root_fault_step_def root_protocol_step_def root_set_pending_generation_def
    root_ensure_safe_generation_exists_def root_mark_repo_corrupted_def root_write_index_blob_def
    root_start_write_index_gen_def root_set_safe_generation_def root_write_index_blob_failed_def
    root_start_resolution_def root_resolve_list_def root_resolve_read_def root_resolve_copy_def
    root_answer_publish_failed_def root_resolve_adopt_def root_writing_operation_def
    root_late_landing_def
  by (elim disjE exE conjE)
     (auto simp: root_guarantee_def split: option.splits if_splits write_response.splits
        dest: blob_exists_store land_blob_new)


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
    from finalizer_await_leaves[OF plain assms(2)]
    show ?thesis by blast
  next
    case writing
    from finalizer_fault_step_failure_writing[OF assms(1)[unfolded writing]] assms(2)
    show ?thesis by auto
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
            system_finalize sys = Some (Finalizer_Contract.Await_publication
                                            snapshot_id
                                            expected
                                            existing
                                            new_data)
            \<longrightarrow> system_finalize sys' = system_finalize sys)
         \<and> (\<forall>run rewrite_map new_data.
              system_delete sys = Some (Delete_Snapshots_Contract.Await_publication
                                            run
                                            rewrite_map
                                            new_data)
              \<longrightarrow> system_delete sys' = system_delete sys)"
  using assms
  by (cases rule: system_step.cases)
     (auto dest: finalizer_await_leaves finalizer_fault_step_await_event delete_await_leaves
        delete_fault_step_await_event simp: delete_write_shard_generation_failed_def)


definition unresolved_blobs_adoptable :: "system \<Rightarrow> bool"
  where "unresolved_blobs_adoptable sys =
    (\<forall>root_generation repository_data.
       generation (system_metadata (system_common sys)) < root_generation
       \<longrightarrow> repository_data_at (system_store (system_common sys)) root_generation = Some repository_data
         \<or> (root_generation, repository_data) \<in> root_inflight (system_root sys)
       \<longrightarrow> adoptable_data sys repository_data
         \<or> (root_writing_operation (root_operation (system_root sys))
            \<and> awaiting_data sys repository_data))"

lemma r3_generic:
  assumes guarantee: "system_guarantee sys" and blobs: "unresolved_blobs_adoptable sys"
    and root_data: "link_root_data sys"
    and step: "system_step participants sys sys'"
    and rg': "root_guarantee (system_root sys') (root_view (system_common sys'))"
    and gen_same: "generation (system_metadata (system_common sys')) = generation (system_metadata (system_common sys))"
    and set_sub: "system_unresolved sys \<subseteq> system_unresolved sys'"
    and writing_stays: "root_writing_operation (root_operation (system_root sys))
                        \<longrightarrow> root_writing_operation (root_operation (system_root sys'))"
    and await_stays: "\<And>repository_data. awaiting_data sys repository_data \<Longrightarrow> awaiting_data sys' repository_data"
    and new_blob: "\<And>root_generation operation data.
                     system_store (system_common sys) (Index_generation_blob root_generation) = None
                     \<Longrightarrow> system_store (system_common sys') (Index_generation_blob root_generation) \<noteq> None
                     \<Longrightarrow> root_operation (system_root sys) = Some operation
                     \<Longrightarrow> root_write_data operation = Some data
                     \<Longrightarrow> system_store (system_common sys') (Index_generation_blob root_generation)
                           = Some (Repository_data_blob data)
                     \<Longrightarrow> root_writing_operation (root_operation (system_root sys'))
                       \<or> (root_generation, data) \<in> root_inflight (system_root sys)"
    and new_flight: "\<And>root_generation operation data.
                       (root_generation, data) \<in> root_inflight (system_root sys')
                       \<Longrightarrow> (root_generation, data) \<notin> root_inflight (system_root sys)
                       \<Longrightarrow> root_operation (system_root sys) = Some operation
                       \<Longrightarrow> root_write_data operation = Some data
                       \<Longrightarrow> root_writing_operation (root_operation (system_root sys'))"
  shows "unresolved_blobs_adoptable sys'"
  unfolding unresolved_blobs_adoptable_def
proof (intro allI impI)
  fix root_generation repository_data
  assume gt: "generation (system_metadata (system_common sys')) < root_generation"
    and at'': "repository_data_at (system_store (system_common sys')) root_generation = Some repository_data
               \<or> (root_generation, repository_data) \<in> root_inflight (system_root sys')"
  have kept: "\<And>data. register_data sys = Some data \<Longrightarrow> register_data sys' = Some data"
    using register_data_kept[OF guarantee rg' step gen_same] .
  have transfer: "adoptable_data sys repository_data
                  \<or> (root_writing_operation (root_operation (system_root sys))
                     \<and> awaiting_data sys repository_data)
                  \<Longrightarrow> adoptable_data sys' repository_data
                    \<or> (root_writing_operation (root_operation (system_root sys'))
                       \<and> awaiting_data sys' repository_data)"
  proof -
    assume "adoptable_data sys repository_data
            \<or> (root_writing_operation (root_operation (system_root sys))
               \<and> awaiting_data sys repository_data)"
    then show ?thesis
    proof
      assume "adoptable_data sys repository_data"
      then have "register_data sys = Some repository_data \<or> repository_data \<in> system_unresolved sys"
        by (simp add: adoptable_data_def)
      then show ?thesis
      proof (elim disjE)
        assume "register_data sys = Some repository_data"
        from kept[OF this] show ?thesis by (simp add: adoptable_data_def)
      next
        assume "repository_data \<in> system_unresolved sys"
        with set_sub show ?thesis by (auto simp: adoptable_data_def)
      qed
    next
      assume "root_writing_operation (root_operation (system_root sys))
              \<and> awaiting_data sys repository_data"
      then have w: "root_writing_operation (root_operation (system_root sys))"
        and a: "awaiting_data sys repository_data" by simp_all
      from writing_stays w await_stays[OF a] show ?thesis by simp
    qed
  qed
  from gt gen_same have gt0: "generation (system_metadata (system_common sys)) < root_generation" by simp
  from at'' show "adoptable_data sys' repository_data
                  \<or> (root_writing_operation (root_operation (system_root sys'))
                     \<and> awaiting_data sys' repository_data)"
  proof
    assume flight': "(root_generation, repository_data) \<in> root_inflight (system_root sys')"
    from system_step_inflight[OF guarantee step flight']
    show ?thesis
    proof (elim disjE)
      assume flight: "(root_generation, repository_data) \<in> root_inflight (system_root sys)"
      from blobs[unfolded unresolved_blobs_adoptable_def, rule_format, OF gt0] flight
      show ?thesis using transfer by blast
    next
      assume "\<exists>operation. root_operation (system_root sys) = Some operation
                          \<and> root_write_data operation = Some repository_data"
      then obtain operation where op: "root_operation (system_root sys) = Some operation"
        and written: "root_write_data operation = Some repository_data" by blast
      from root_data[unfolded link_root_data_def, rule_format, OF op written]
      have "awaiting_data sys repository_data" by (auto simp: awaiting_data_def)
      from await_stays[OF this] show ?thesis
      proof (cases "(root_generation, repository_data) \<in> root_inflight (system_root sys)")
        case True
        from blobs[unfolded unresolved_blobs_adoptable_def, rule_format, OF gt0] True
        show ?thesis using transfer by blast
      next
        case False
        from new_flight[OF flight' False op written] \<open>awaiting_data sys' repository_data\<close>
        show ?thesis by simp
      qed
    next
      assume "repository_data_at (system_store (system_common sys))
                (generation (system_metadata (system_common sys))) = Some repository_data"
      then have "register_data sys = Some repository_data" by (simp add: register_data_def)
      from kept[OF this] show ?thesis by (simp add: adoptable_data_def)
    qed
  next
    assume at': "repository_data_at (system_store (system_common sys')) root_generation = Some repository_data"
    show ?thesis
    proof -
  from rg' have ordered: "empty_repo_gen \<le> generation (system_metadata (system_common sys'))"
    by (auto simp: root_guarantee_def generations_ordered_def root_view_def)
  with gt have not_empty: "root_generation \<noteq> empty_repo_gen" by simp
  from at' not_empty have blob': "system_store (system_common sys') (Index_generation_blob root_generation)
                                    = Some (Repository_data_blob repository_data)"
    by (auto simp: repository_data_at_def split: option.splits blob_content.splits)
  show "adoptable_data sys' repository_data
        \<or> (root_writing_operation (root_operation (system_root sys'))
           \<and> awaiting_data sys' repository_data)"
  proof (cases "system_store (system_common sys) (Index_generation_blob root_generation)")
    case None
    from system_step_store(2)[OF guarantee step, rule_format, OF None] blob'
    have "Root_component \<in> participants" by (auto simp: new_blob_written_def)
    from system_step_root_blob_written[OF guarantee step None blob']
    show ?thesis
    proof (elim disjE)
      assume "\<exists>operation data. root_operation (system_root sys) = Some operation
                               \<and> root_write_data operation = Some data
                               \<and> Repository_data_blob repository_data = Repository_data_blob data"
      then obtain operation data where op: "root_operation (system_root sys) = Some operation"
        and written: "root_write_data operation = Some data" and eq: "repository_data = data" by auto
      from root_data[unfolded link_root_data_def, rule_format, OF op written]
      have "awaiting_data sys repository_data" using eq by (auto simp: awaiting_data_def)
      from blob' eq have bd: "system_store (system_common sys') (Index_generation_blob root_generation)
                                = Some (Repository_data_blob data)" by simp
      from new_blob[OF None _ op written bd] bd eq
      have "root_writing_operation (root_operation (system_root sys'))
            \<or> (root_generation, repository_data) \<in> root_inflight (system_root sys)" by simp
      then show ?thesis
      proof
        assume "root_writing_operation (root_operation (system_root sys'))"
        with await_stays[OF \<open>awaiting_data sys repository_data\<close>]
        show ?thesis by simp
      next
        assume flight: "(root_generation, repository_data) \<in> root_inflight (system_root sys)"
        from blobs[unfolded unresolved_blobs_adoptable_def, rule_format, OF gt0 disjI2[OF flight]]
        show ?thesis using transfer by blast
      qed
    next
      assume "\<exists>data. Repository_data_blob repository_data = Repository_data_blob data
                     \<and> repository_data_at (system_store (system_common sys))
                          (generation (system_metadata (system_common sys))) = Some data"
      then have "register_data sys = Some repository_data" by (auto simp: register_data_def)
      from kept[OF this] show ?thesis by (simp add: adoptable_data_def)
    next
      assume "\<exists>data. Repository_data_blob repository_data = Repository_data_blob data
                     \<and> (root_generation, data) \<in> root_inflight (system_root sys)"
      then have flight: "(root_generation, repository_data) \<in> root_inflight (system_root sys)" by auto
      from blobs[unfolded unresolved_blobs_adoptable_def, rule_format, OF gt0 disjI2[OF flight]]
      show ?thesis using transfer by blast
    qed
  next
    case (Some content)
    have ne: "system_store (system_common sys) (Index_generation_blob root_generation) \<noteq> None"
      using Some by simp
    from system_step_store(1)[OF guarantee step, rule_format, OF ne] blob'
    have same: "system_store (system_common sys) (Index_generation_blob root_generation)
                  = Some (Repository_data_blob repository_data)" by auto
    from same not_empty have at0: "repository_data_at (system_store (system_common sys)) root_generation
                                     = Some repository_data" by (simp add: repository_data_at_def)
    from blobs[unfolded unresolved_blobs_adoptable_def, rule_format, OF gt0 disjI1[OF at0]]
    show ?thesis
    proof
      assume "adoptable_data sys repository_data"
      then have "register_data sys = Some repository_data \<or> repository_data \<in> system_unresolved sys"
        by (simp add: adoptable_data_def)
      then show ?thesis
      proof (elim disjE)
        assume "register_data sys = Some repository_data"
        from kept[OF this] show ?thesis by (simp add: adoptable_data_def)
      next
        assume "repository_data \<in> system_unresolved sys"
        with set_sub show ?thesis by (auto simp: adoptable_data_def)
      qed
    next
      assume "root_writing_operation (root_operation (system_root sys))
              \<and> awaiting_data sys repository_data"
      then have w: "root_writing_operation (root_operation (system_root sys))"
        and a: "awaiting_data sys repository_data" by simp_all
      from writing_stays w await_stays[OF a] show ?thesis by simp
    qed
  qed
    qed
  qed
qed


lemma root_fault_step_generation_same:
  assumes "root_fault_step local shared event local' shared'" and "root_guarantee local shared"
    and "\<forall>new. event \<noteq> Some (Root_answered (Published new))"
    and "\<forall>candidate repository_data. event \<noteq> Some (Root_resolved candidate repository_data)"
  shows "generation (root_metadata shared') = generation (root_metadata shared)"
  using assms
  unfolding root_fault_step_def root_protocol_step_def root_set_pending_generation_def
    root_ensure_safe_generation_exists_def root_mark_repo_corrupted_def root_write_index_blob_def
    root_start_write_index_gen_def root_set_safe_generation_def root_write_index_blob_failed_def
    root_start_resolution_def root_resolve_list_def root_resolve_read_def root_resolve_copy_def
    root_answer_publish_failed_def root_resolve_adopt_def root_late_landing_def
  by (elim disjE exE conjE)
     (auto simp: set_pending_generation_task_def mark_repo_corrupted_task_def root_guarantee_def
        split: if_splits write_response.splits)

lemma root_request_operation_none:
  assumes "root_protocol_step local shared (Some (Root_requested request)) local' shared'"
  shows "root_operation local = None"
  using assms
  by (auto simp: root_protocol_step_def root_start_write_index_gen_def)

lemma root_published_pending:
  assumes "root_protocol_step local shared (Some (Root_answered (Published new))) local' shared'"
    and "root_guarantee local shared"
  shows "generation (root_metadata shared') = pending_generation (root_metadata shared')"
proof -
  from root_published_commit[OF assms(1)] obtain repository_data expected where
    op: "root_operation local = Some (Commit_root repository_data expected new)" by blast
  from root_guarantee_operation[OF assms(2) op] have "new = pending_generation (root_metadata shared)" by simp
  with assms(1) show ?thesis
    by (auto simp: root_protocol_step_def root_set_safe_generation_def set_safe_generation_task_def
        split: if_splits)
qed

lemma awaiting_exclusive:
  assumes "link_finalize_slot sys" and "link_delete_slot sys"
    and "awaiting_data sys repository_data"
  shows "(system_finalize sys = Some (Finalizer_Contract.Await_publication
                                          snapshot_id
                                          expected
                                          existing
                                          new_data)
          \<longrightarrow> repository_data = new_data)
         \<and> (system_delete sys = Some (Delete_Snapshots_Contract.Await_publication
                                          run
                                          rewrite_map
                                          new_data)
            \<longrightarrow> repository_data = new_data)"
  using assms
  by (auto simp: awaiting_data_def link_finalize_slot_def link_delete_slot_def)


lemma awaiting_data_same:
  assumes "system_finalize sys' = system_finalize sys" and "system_delete sys' = system_delete sys"
  shows "awaiting_data sys' repository_data = awaiting_data sys repository_data"
  using assms by (simp add: awaiting_data_def)

lemma r3_alone:
  assumes guarantee: "system_guarantee sys" and blobs: "unresolved_blobs_adoptable sys"
    and root_data: "link_root_data sys"
    and step: "system_step participants sys sys'"
    and rg: "root_guarantee (system_root sys) (root_view (system_common sys))"
    and rg': "root_guarantee (system_root sys') (root_view (system_common sys'))"
    and fstep: "root_fault_step
                    (system_root sys)
                    (root_view (system_common sys))
                    None
                    root_after
                    shared_after"
    and eq: "sys' = sys\<lparr>
      system_root   := root_after,
      system_common := root_inject shared_after (system_common sys)
    \<rparr>"
  shows "unresolved_blobs_adoptable sys'"
proof (rule r3_generic[OF guarantee blobs root_data step rg'])
  from root_fault_step_generation_same[OF fstep rg, simplified] eq
  show "generation (system_metadata (system_common sys')) = generation (system_metadata (system_common sys))"
    by (simp add: root_inject_def root_view_def)
  from eq show "system_unresolved sys \<subseteq> system_unresolved sys'" by simp
  have rg2: "root_guarantee root_after shared_after"
    using rg' eq by (cases shared_after) (simp add: root_inject_def root_view_def)
  show "root_writing_operation (root_operation (system_root sys))
        \<longrightarrow> root_writing_operation (root_operation (system_root sys'))"
    using root_fault_step_writing_stays[OF fstep _ rg rg2, simplified] eq by simp
  show "\<And>repository_data. awaiting_data sys repository_data \<Longrightarrow> awaiting_data sys' repository_data"
    using eq by (simp add: awaiting_data_def)
  show "\<And>root_generation operation data.
           system_store (system_common sys) (Index_generation_blob root_generation) = None
           \<Longrightarrow> system_store (system_common sys') (Index_generation_blob root_generation) \<noteq> None
           \<Longrightarrow> root_operation (system_root sys) = Some operation
           \<Longrightarrow> root_write_data operation = Some data
           \<Longrightarrow> system_store (system_common sys') (Index_generation_blob root_generation)
                 = Some (Repository_data_blob data)
           \<Longrightarrow> root_writing_operation (root_operation (system_root sys'))
             \<or> (root_generation, data) \<in> root_inflight (system_root sys)"
  proof -
    fix root_generation operation data
    assume h1: "system_store (system_common sys) (Index_generation_blob root_generation) = None"
      and h2: "system_store (system_common sys') (Index_generation_blob root_generation) \<noteq> None"
      and h3: "root_operation (system_root sys) = Some operation" and h4: "root_write_data operation = Some data"
      and h5: "system_store (system_common sys') (Index_generation_blob root_generation)
                 = Some (Repository_data_blob data)"
    from root_fault_step_new_blob_writing[OF fstep _ h3 h4 _ rg2] h1 h5 eq
    show "root_writing_operation (root_operation (system_root sys'))
          \<or> (root_generation, data) \<in> root_inflight (system_root sys)"
      by (simp add: root_inject_def root_view_def)
  qed
  show "\<And>root_generation operation data.
           (root_generation, data) \<in> root_inflight (system_root sys')
           \<Longrightarrow> (root_generation, data) \<notin> root_inflight (system_root sys)
           \<Longrightarrow> root_operation (system_root sys) = Some operation
           \<Longrightarrow> root_write_data operation = Some data
           \<Longrightarrow> root_writing_operation (root_operation (system_root sys'))"
  proof -
    fix root_generation operation data
    assume a1: "(root_generation, data) \<in> root_inflight (system_root sys')"
      and a2: "(root_generation, data) \<notin> root_inflight (system_root sys)"
      and a3: "root_operation (system_root sys) = Some operation" and a4: "root_write_data operation = Some data"
    have f1: "(root_generation, data) \<in> root_inflight root_after" using a1 eq by simp
    from root_fault_step_new_flight[OF fstep rg f1 a2 a3 a4] eq
    show "root_writing_operation (root_operation (system_root sys'))" by (simp add: eq)
  qed
qed


lemma r3_vacuous:
  assumes rg': "root_guarantee (system_root sys') (root_view (system_common sys'))"
    and "pending_generation (system_metadata (system_common sys'))
         \<le> generation (system_metadata (system_common sys'))"
    and below': "\<And>root_generation repository_data. (root_generation, repository_data) \<in> root_inflight (system_root sys')
                   \<Longrightarrow> root_generation \<le> pending_generation (system_metadata (system_common sys'))"
  shows "unresolved_blobs_adoptable sys'"
  unfolding unresolved_blobs_adoptable_def
proof (intro allI impI)
  fix root_generation repository_data
  assume gt: "generation (system_metadata (system_common sys')) < root_generation"
    and at'': "repository_data_at (system_store (system_common sys')) root_generation = Some repository_data
               \<or> (root_generation, repository_data) \<in> root_inflight (system_root sys')"
  from at'' show "adoptable_data sys' repository_data
                  \<or> (root_writing_operation (root_operation (system_root sys'))
                     \<and> awaiting_data sys' repository_data)"
  proof
    assume "(root_generation, repository_data) \<in> root_inflight (system_root sys')"
    from below'[OF this] assms(2) gt show ?thesis by simp
  next
  assume at': "repository_data_at (system_store (system_common sys')) root_generation = Some repository_data"
  from rg' have ordered: "empty_repo_gen \<le> generation (system_metadata (system_common sys'))"
    and above: "\<forall>root_generation. system_store (system_common sys') (Index_generation_blob root_generation) \<noteq> None
                  \<longrightarrow> root_generation \<le> pending_generation (system_metadata (system_common sys'))"
    by (auto simp: root_guarantee_def generations_ordered_def roots_not_above_pending_def root_view_def)
  with gt have not_empty: "root_generation \<noteq> empty_repo_gen" by simp
  from at' not_empty have "system_store (system_common sys') (Index_generation_blob root_generation) \<noteq> None"
    by (auto simp: repository_data_at_def split: option.splits blob_content.splits)
  from above[rule_format, OF this] assms(2) gt show "adoptable_data sys' repository_data
                                                     \<or> (root_writing_operation (root_operation (system_root sys'))
                                                        \<and> awaiting_data sys' repository_data)"
    by simp
  qed
qed

lemma r3_answer:
  assumes blobs: "unresolved_blobs_adoptable sys"
    and slots: "link_finalize_slot sys" "link_delete_slot sys"
    and rg': "root_guarantee (system_root sys') (root_view (system_common sys'))"
    and common: "system_common sys' = system_common sys"
    and only: "\<And>repository_data. awaiting_data sys repository_data \<Longrightarrow> repository_data = new_data"
    and flight_same: "root_inflight (system_root sys') = root_inflight (system_root sys)"
    and below': "\<And>root_generation repository_data. (root_generation, repository_data) \<in> root_inflight (system_root sys')
                   \<Longrightarrow> root_generation \<le> pending_generation (system_metadata (system_common sys'))"
    and set': "system_unresolved sys' = (if generation (system_metadata (system_common sys))
                                          < pending_generation (system_metadata (system_common sys))
                                       then insert new_data (system_unresolved sys)
                                       else system_unresolved sys)"
  shows "unresolved_blobs_adoptable sys'"
proof (cases "generation (system_metadata (system_common sys))
              < pending_generation (system_metadata (system_common sys))")
  case False
  with common show ?thesis by (intro r3_vacuous[OF rg' _ below']) simp
next
  case True
  show ?thesis unfolding unresolved_blobs_adoptable_def
  proof (intro allI impI)
    fix root_generation repository_data
    assume gt: "generation (system_metadata (system_common sys')) < root_generation"
      and at'': "repository_data_at (system_store (system_common sys')) root_generation = Some repository_data
                 \<or> (root_generation, repository_data) \<in> root_inflight (system_root sys')"
    from gt common have gt0: "generation (system_metadata (system_common sys)) < root_generation" by simp
    from at'' common flight_same have at0: "repository_data_at (system_store (system_common sys)) root_generation
                                  = Some repository_data
                                            \<or> (root_generation, repository_data) \<in> root_inflight (system_root sys)" by simp
    from blobs[unfolded unresolved_blobs_adoptable_def, rule_format, OF gt0 at0]
    show "adoptable_data sys' repository_data
          \<or> (root_writing_operation (root_operation (system_root sys'))
             \<and> awaiting_data sys' repository_data)"
    proof
      assume "adoptable_data sys repository_data"
      with common set' True show ?thesis by (auto simp: adoptable_data_def register_data_def)
    next
      assume "root_writing_operation (root_operation (system_root sys))
              \<and> awaiting_data sys repository_data"
      then have "repository_data = new_data" using only by simp
      with set' True show ?thesis by (simp add: adoptable_data_def)
    qed
  qed
qed

lemma r3_adopt:
  assumes rfg: "root_fault_guarantee (system_root sys) (root_view (system_common sys))"
    and blobs: "unresolved_blobs_adoptable sys"
    and fstep: "root_fault_step
                    (system_root sys)
                    (root_view (system_common sys))
                    (Some (Root_resolved candidate repository_data))
                    root_after
                    shared_after"
    and eq: "system_common sys' = root_inject shared_after (system_common sys)"
    and flight_same: "root_inflight (system_root sys') = root_inflight (system_root sys)"
    and set': "system_unresolved sys' = (if candidate = generation (system_metadata (system_common sys))
                                         then system_unresolved sys else {})"
  shows "unresolved_blobs_adoptable sys'"
  unfolding unresolved_blobs_adoptable_def
proof (intro allI impI)
  fix root_generation data
  assume gt: "generation (system_metadata (system_common sys')) < root_generation"
    and at'': "repository_data_at (system_store (system_common sys')) root_generation = Some data
               \<or> (root_generation, data) \<in> root_inflight (system_root sys')"
  from root_resolve_adopt_data[OF rfg root_fault_step_resolved[OF fstep]] eq
  have gen': "generation (system_metadata (system_common sys')) = candidate"
    and store: "system_store (system_common sys') = system_store (system_common sys)"
    by (simp_all add: root_inject_def root_view_def)
  from root_fault_step_resolved[OF fstep] obtain latest metadata' where
    op: "root_operation (system_root sys) = Some (Resolve_adopt latest candidate repository_data)"
    unfolding root_resolve_adopt_def by blast
  from rfg have ordered: "empty_repo_gen \<le> generation (system_metadata (system_common sys))"
    by (auto simp: root_fault_guarantee_def root_guarantee_def generations_ordered_def root_view_def)
  from root_resolve_adopt_data[OF rfg root_fault_step_resolved[OF fstep]]
  have cand_ge: "generation (system_metadata (system_common sys)) \<le> candidate"
    by (simp add: root_view_def)
  from gt gen' have gt': "candidate < root_generation" by simp
  from rfg have below: "inflight_roots_below (system_root sys) (root_view (system_common sys))"
    and bound: "pending_generation (root_metadata (root_view (system_common sys)))
                \<le> generation (root_metadata (root_view (system_common sys))) + 1"
    and not_above: "roots_not_above_pending (system_root sys) (root_view (system_common sys))"
    by (simp_all add: root_fault_guarantee_def root_inflight_ok_def root_guarantee_def)
  from at'' have old_at: "repository_data_at (system_store (system_common sys)) root_generation = Some data
                          \<or> (root_generation, data) \<in> root_inflight (system_root sys)"
    using store flight_same by simp
  have le: "root_generation \<le> generation (system_metadata (system_common sys)) + 1"
  proof -
    from old_at have "root_generation \<le> pending_generation (system_metadata (system_common sys))"
    proof
      assume at0: "repository_data_at (system_store (system_common sys)) root_generation = Some data"
      from ordered cand_ge gt' have "root_generation \<noteq> empty_repo_gen" by simp
      with at0 have "system_store (system_common sys) (Index_generation_blob root_generation) \<noteq> None"
        by (auto simp: repository_data_at_def split: option.splits blob_content.splits)
      with not_above show ?thesis by (auto simp: roots_not_above_pending_def root_view_def)
    next
      assume "(root_generation, data) \<in> root_inflight (system_root sys)"
      with below show ?thesis unfolding inflight_roots_below_def root_view_def by auto
    qed
    with bound show ?thesis by (simp add: root_view_def)
  qed
  show "adoptable_data sys' data
        \<or> (root_writing_operation (root_operation (system_root sys'))
           \<and> awaiting_data sys' data)"
  proof (cases "candidate = generation (system_metadata (system_common sys))")
    case True
    with gt' have gt0: "generation (system_metadata (system_common sys)) < root_generation" by simp
    from blobs[unfolded unresolved_blobs_adoptable_def, rule_format, OF gt0 old_at]
    show ?thesis
    proof
      assume "adoptable_data sys data"
      then have "register_data sys = Some data \<or> data \<in> system_unresolved sys"
        by (simp add: adoptable_data_def)
      then show ?thesis
      proof
        assume "register_data sys = Some data"
        then show ?thesis using store gen' True
          by (simp add: adoptable_data_def register_data_def)
      next
        assume "data \<in> system_unresolved sys"
        then show ?thesis using set' True by (simp add: adoptable_data_def)
      qed
    next
      assume "root_writing_operation (root_operation (system_root sys))
              \<and> awaiting_data sys data"
      with op show ?thesis by (simp add: root_writing_operation_def)
    qed
  next
    case False
    with cand_ge have "generation (system_metadata (system_common sys)) < candidate" by simp
    with le gt' show ?thesis by simp
  qed
qed


lemma r3_step:
  assumes guarantee: "system_guarantee sys" and blobs: "unresolved_blobs_adoptable sys"
    and root_data: "link_root_data sys"
    and slots: "link_finalize_slot sys" "link_delete_slot sys"
    and step: "system_step participants sys sys'"
    and rg': "root_guarantee (system_root sys') (root_view (system_common sys'))"
  shows "unresolved_blobs_adoptable sys'"
proof -
  from guarantee have rfg: "root_fault_guarantee (system_root sys) (root_view (system_common sys))"
    by (simp add: system_guarantee_def root_fault_guarantee_iff)
  then have rg: "root_guarantee (system_root sys) (root_view (system_common sys))"
    by (simp add: root_fault_guarantee_def)
  show ?thesis
  proof (cases "Root_component \<in> participants")
    case False
    note frame = system_step_frame_locals[OF step]
    show ?thesis
    proof (rule r3_generic[OF guarantee blobs root_data step rg'])
      show "generation (system_metadata (system_common sys')) = generation (system_metadata (system_common sys))"
        using system_step_frame_metadata[OF step False] by simp
      show "system_unresolved sys \<subseteq> system_unresolved sys'"
        using system_step_unresolved_frame[OF step False] by simp
      show "root_writing_operation (root_operation (system_root sys))
            \<longrightarrow> root_writing_operation (root_operation (system_root sys'))"
        using frame False by simp
      show "\<And>repository_data. awaiting_data sys repository_data \<Longrightarrow> awaiting_data sys' repository_data"
        using system_step_await_stays[OF step False] by (auto simp: awaiting_data_def)
      show "\<And>root_generation operation data.
               system_store (system_common sys) (Index_generation_blob root_generation) = None
               \<Longrightarrow> system_store (system_common sys') (Index_generation_blob root_generation) \<noteq> None
               \<Longrightarrow> root_operation (system_root sys) = Some operation
               \<Longrightarrow> root_write_data operation = Some data
               \<Longrightarrow> system_store (system_common sys') (Index_generation_blob root_generation)
                     = Some (Repository_data_blob data)
               \<Longrightarrow> root_writing_operation (root_operation (system_root sys'))
                 \<or> (root_generation, data) \<in> root_inflight (system_root sys)"
      proof -
        fix root_generation operation data
        assume "system_store (system_common sys) (Index_generation_blob root_generation) = None"
          and "system_store (system_common sys') (Index_generation_blob root_generation) \<noteq> None"
        from system_step_store(2)[OF guarantee step, rule_format, OF this] False
        show "root_writing_operation (root_operation (system_root sys'))
              \<or> (root_generation, data) \<in> root_inflight (system_root sys)"
          by (simp add: new_blob_written_def)
      qed
      show "\<And>root_generation operation data.
               (root_generation, data) \<in> root_inflight (system_root sys')
               \<Longrightarrow> (root_generation, data) \<notin> root_inflight (system_root sys)
               \<Longrightarrow> root_operation (system_root sys) = Some operation
               \<Longrightarrow> root_write_data operation = Some data
               \<Longrightarrow> root_writing_operation (root_operation (system_root sys'))"
        using frame False by simp
    qed
  next
    case True
    from step show ?thesis
    proof (cases rule: system_step.cases)
      case (root_alone root_after shared_after)
      show ?thesis
        by (rule r3_alone[OF guarantee blobs root_data step rg rg' root_protocol_fault_step[OF root_alone(2)]
            root_alone(3)])
    next
      case (root_fault_alone root_after shared_after)
      have fs: "root_fault_step
                    (system_root sys)
                    (root_view (system_common sys))
                    None
                    root_after
                    shared_after"
        using root_fault_alone(2) by (simp add: root_fault_step_def root_fault_alone_step_def)
      show ?thesis
        by (rule r3_alone[OF guarantee blobs root_data step rg rg' fs root_fault_alone(3)])
    next
      case (root_request_finalize request finalize_after root_after)
      from root_request_operation_none[OF root_request_finalize(3)]
      have none: "root_operation (system_root sys) = None" by (simp add: root_view_def)
      show ?thesis
      proof (rule r3_generic[OF guarantee blobs root_data step rg'])
        show "generation (system_metadata (system_common sys')) = generation (system_metadata (system_common sys))"
          using root_request_finalize(4) by simp
        show "system_unresolved sys \<subseteq> system_unresolved sys'" using root_request_finalize(4) by simp
        show "root_writing_operation (root_operation (system_root sys))
              \<longrightarrow> root_writing_operation (root_operation (system_root sys'))"
          using none by (simp add: root_writing_operation_def)
        show "\<And>repository_data. awaiting_data sys repository_data \<Longrightarrow> awaiting_data sys' repository_data"
        proof -
          fix repository_data
          assume "awaiting_data sys repository_data"
          then show "awaiting_data sys' repository_data"
            using finalizer_await_leaves[OF root_request_finalize(2)]
            by (auto simp: awaiting_data_def root_request_finalize(4))
        qed
        show "\<And>root_generation operation data.
               system_store (system_common sys) (Index_generation_blob root_generation) = None
               \<Longrightarrow> system_store (system_common sys') (Index_generation_blob root_generation) \<noteq> None
               \<Longrightarrow> root_operation (system_root sys) = Some operation
               \<Longrightarrow> root_write_data operation = Some data
               \<Longrightarrow> system_store (system_common sys') (Index_generation_blob root_generation)
                     = Some (Repository_data_blob data)
               \<Longrightarrow> root_writing_operation (root_operation (system_root sys'))
                 \<or> (root_generation, data) \<in> root_inflight (system_root sys)"
          using root_request_finalize(4) by simp
        show "\<And>root_generation operation data.
                 (root_generation, data) \<in> root_inflight (system_root sys')
                 \<Longrightarrow> (root_generation, data) \<notin> root_inflight (system_root sys)
                 \<Longrightarrow> root_operation (system_root sys) = Some operation
                 \<Longrightarrow> root_write_data operation = Some data
                 \<Longrightarrow> root_writing_operation (root_operation (system_root sys'))"
          using root_protocol_step_inflight[OF root_request_finalize(3)] root_request_finalize(4) by simp
      qed
    next
      case (root_request_delete request delete_after root_after)
      from root_request_operation_none[OF root_request_delete(3)]
      have none: "root_operation (system_root sys) = None" by (simp add: root_view_def)
      show ?thesis
      proof (rule r3_generic[OF guarantee blobs root_data step rg'])
        show "generation (system_metadata (system_common sys')) = generation (system_metadata (system_common sys))"
          using root_request_delete(4) by simp
        show "system_unresolved sys \<subseteq> system_unresolved sys'" using root_request_delete(4) by simp
        show "root_writing_operation (root_operation (system_root sys))
              \<longrightarrow> root_writing_operation (root_operation (system_root sys'))"
          using none by (simp add: root_writing_operation_def)
        show "\<And>repository_data. awaiting_data sys repository_data \<Longrightarrow> awaiting_data sys' repository_data"
        proof -
          fix repository_data
          assume "awaiting_data sys repository_data"
          then show "awaiting_data sys' repository_data"
            using delete_await_leaves[OF root_request_delete(2)]
            by (auto simp: awaiting_data_def root_request_delete(4))
        qed
        show "\<And>root_generation operation data.
               system_store (system_common sys) (Index_generation_blob root_generation) = None
               \<Longrightarrow> system_store (system_common sys') (Index_generation_blob root_generation) \<noteq> None
               \<Longrightarrow> root_operation (system_root sys) = Some operation
               \<Longrightarrow> root_write_data operation = Some data
               \<Longrightarrow> system_store (system_common sys') (Index_generation_blob root_generation)
                     = Some (Repository_data_blob data)
               \<Longrightarrow> root_writing_operation (root_operation (system_root sys'))
                 \<or> (root_generation, data) \<in> root_inflight (system_root sys)"
          using root_request_delete(4) by simp
        show "\<And>root_generation operation data.
                 (root_generation, data) \<in> root_inflight (system_root sys')
                 \<Longrightarrow> (root_generation, data) \<notin> root_inflight (system_root sys)
                 \<Longrightarrow> root_operation (system_root sys) = Some operation
                 \<Longrightarrow> root_write_data operation = Some data
                 \<Longrightarrow> root_writing_operation (root_operation (system_root sys'))"
          using root_protocol_step_inflight[OF root_request_delete(3)] root_request_delete(4) by simp
      qed
    next
      case (root_publish_finalize new_generation root_after shared_after snapshot_id expected existing new_data
          finalize_after sip_after)
      from root_published_pending[OF root_publish_finalize(2) rg] root_publish_finalize(6)
      show ?thesis
        by (intro r3_vacuous[OF rg' _ system_step_inflight_below[OF guarantee step]]) (simp add: root_inject_def root_view_def)
    next
      case (root_publish_delete new_generation root_after shared_after run rewrite_map new_data delete_after sip_after)
      from root_published_pending[OF root_publish_delete(2) rg] root_publish_delete(6)
      show ?thesis
        by (intro r3_vacuous[OF rg' _ system_step_inflight_below[OF guarantee step]]) (simp add: root_inject_def root_view_def)
    next
      case (root_fail_answer_finalize root_after snapshot_id expected existing new_data finalize_after sip_after)
      have common: "system_common sys' = system_common sys" using root_fail_answer_finalize(6) by simp
      have only: "\<And>repository_data. awaiting_data sys repository_data \<Longrightarrow> repository_data = new_data"
        using awaiting_exclusive[OF slots] root_fail_answer_finalize(3) by blast
      have set': "system_unresolved sys' = (if generation (system_metadata (system_common sys))
                                              < pending_generation (system_metadata (system_common sys))
                                           then insert new_data (system_unresolved sys)
                                           else system_unresolved sys)"
        using root_fail_answer_finalize(6) by simp
      have flight_same: "root_inflight (system_root sys') = root_inflight (system_root sys)"
        using root_fault_step_answer_failed[OF root_fail_answer_finalize(2)] root_fail_answer_finalize(6) by simp
      show ?thesis
        by (rule r3_answer[OF blobs slots rg' common only flight_same system_step_inflight_below[OF guarantee step]
            set'])
    next
      case (root_fail_answer_delete root_after run rewrite_map new_data delete_after sip_after)
      have common: "system_common sys' = system_common sys" using root_fail_answer_delete(6) by simp
      have only: "\<And>repository_data. awaiting_data sys repository_data \<Longrightarrow> repository_data = new_data"
        using awaiting_exclusive[OF slots] root_fail_answer_delete(3) by blast
      have set': "system_unresolved sys' = (if generation (system_metadata (system_common sys))
                                              < pending_generation (system_metadata (system_common sys))
                                           then insert new_data (system_unresolved sys)
                                           else system_unresolved sys)"
        using root_fail_answer_delete(6) by simp
      have flight_same: "root_inflight (system_root sys') = root_inflight (system_root sys)"
        using root_fault_step_answer_failed[OF root_fail_answer_delete(2)] root_fail_answer_delete(6) by simp
      show ?thesis
        by (rule r3_answer[OF blobs slots rg' common only flight_same system_step_inflight_below[OF guarantee step]
            set'])
    next
      case (root_resolve_adopt candidate repository_data root_after shared_after sip_after)
      have flight_same: "root_inflight (system_root sys') = root_inflight (system_root sys)"
        using root_adopt_step_inflight[OF root_fault_step_adopt[OF root_resolve_adopt(2)]] root_resolve_adopt(4)
        by simp
      show ?thesis
        by (rule r3_adopt[OF rfg blobs root_resolve_adopt(2)])
           (use root_resolve_adopt flight_same in simp_all)
    qed (use True in auto)
  qed
qed


lemma root_fault_step_failing_metadata:
  assumes "root_fault_step local shared event local' shared'"
    and "root_failing_operation (root_operation local)"
    and "\<forall>candidate repository_data. event \<noteq> Some (Root_resolved candidate repository_data)"
  shows "generation (root_metadata shared') = generation (root_metadata shared)
         \<and> pending_generation (root_metadata shared') = pending_generation (root_metadata shared)"
  using assms
  unfolding root_fault_step_def root_protocol_step_def root_set_pending_generation_def
    root_ensure_safe_generation_exists_def root_mark_repo_corrupted_def root_write_index_blob_def
    root_start_write_index_gen_def root_set_safe_generation_def root_write_index_blob_failed_def
    root_start_resolution_def root_resolve_list_def root_resolve_read_def root_resolve_copy_def
    root_answer_publish_failed_def root_resolve_adopt_def root_late_landing_def root_failing_operation_def
  by (elim disjE exE conjE) (auto split: option.splits)

lemma root_request_not_failing:
  assumes "root_protocol_step local shared (Some (Root_requested request)) local' shared'"
  shows "\<not> root_failing_operation (root_operation local')"
  using assms
  by (auto simp: root_protocol_step_def root_start_write_index_gen_def root_failing_operation_def)

lemma root_answered_not_failing:
  assumes "root_fault_step local shared (Some (Root_answered result)) local' shared'"
  shows "\<not> root_failing_operation (root_operation local')"
  using root_fault_step_answered[OF assms] by (simp add: root_failing_operation_def)

lemma awaits_none [simp]: "\<not> finalize_awaits None" "\<not> delete_awaits None"
  by (simp_all add: finalize_awaits_def delete_awaits_def)

lemma finalizer_step_fault: "finalizer_step l s e l' s' \<Longrightarrow> finalizer_fault_step l s e l' s'"
  by (simp add: finalizer_fault_step_def)

lemma delete_step_fault: "delete_step l s e l' s' \<Longrightarrow> delete_fault_step l s e l' s'"
  by (simp add: delete_fault_step_def)

lemma system_step_awaiting_origin:
  assumes "system_step participants sys sys'" and "Root_component \<notin> participants"
  shows "(finalize_awaits (system_finalize sys') \<longrightarrow> finalize_awaits (system_finalize sys))
         \<and> (delete_awaits (system_delete sys') \<longrightarrow> delete_awaits (system_delete sys))"
  using assms
  by (cases rule: system_step.cases)
     (auto dest: finalizer_step_fault delete_step_fault finalizer_fault_step_awaiting delete_fault_step_awaiting
        finalizer_fault_step_await_event delete_fault_step_await_event
        simp: delete_write_shard_generation_failed_def)


lemma oda_persist:
  assumes guarantee: "system_guarantee sys"
    and rg': "root_guarantee (system_root sys') (root_view (system_common sys'))"
    and step: "system_step participants sys sys'"
    and gen_same: "generation (system_metadata (system_common sys')) = generation (system_metadata (system_common sys))"
    and oda: "old_data_awaiting sys"
    and finalize_pos: "\<And>snapshot_id expected existing new_data.
        system_finalize sys' = Some (Finalizer_Contract.Await_publication
                                         snapshot_id
                                         expected
                                         existing
                                         new_data)
        \<Longrightarrow> system_finalize sys = Some (Finalizer_Contract.Await_publication
                                          snapshot_id
                                          expected
                                          existing
                                          new_data)"
    and delete_pos: "\<And>run rewrite_map new_data.
        system_delete sys' = Some (Delete_Snapshots_Contract.Await_publication
                                       run
                                       rewrite_map
                                       new_data)
        \<Longrightarrow> system_delete sys = Some (Delete_Snapshots_Contract.Await_publication
                                        run
                                        rewrite_map
                                        new_data)"
  shows "old_data_awaiting sys'"
  unfolding old_data_awaiting_def
proof (intro conjI allI impI)
  fix snapshot_id expected existing new_data
  assume "system_finalize sys' = Some (Finalizer_Contract.Await_publication
                                           snapshot_id
                                           expected
                                           existing
                                           new_data)"
  from oda[unfolded old_data_awaiting_def] finalize_pos[OF this]
  have "register_data sys = Some existing" by blast
  from register_data_kept[OF guarantee rg' step gen_same this]
  show "register_data sys' = Some existing" .
next
  fix run rewrite_map new_data
  assume "system_delete sys' = Some (Delete_Snapshots_Contract.Await_publication
                                         run
                                         rewrite_map
                                         new_data)"
  from oda[unfolded old_data_awaiting_def] delete_pos[OF this]
  have "register_data sys = Some (run_old run)" by blast
  from register_data_kept[OF guarantee rg' step gen_same this]
  show "register_data sys' = Some (run_old run)" .
qed

lemma r4_step:
  assumes guarantee: "system_guarantee sys"
    and rg': "root_guarantee (system_root sys') (root_view (system_common sys'))"
    and old: "link_old_data sys"
    and bound: "pending_generation (system_metadata (system_common sys))
                \<le> generation (system_metadata (system_common sys)) + 1"
    and r4: "root_failing_operation (root_operation (system_root sys))
             \<longrightarrow> generation (system_metadata (system_common sys))
                   < pending_generation (system_metadata (system_common sys))
             \<longrightarrow> old_data_awaiting sys"
    and step: "system_step participants sys sys'"
  shows "root_failing_operation (root_operation (system_root sys'))
         \<longrightarrow> generation (system_metadata (system_common sys'))
               < pending_generation (system_metadata (system_common sys'))
         \<longrightarrow> old_data_awaiting sys'"
proof (intro impI)
  assume failing': "root_failing_operation (root_operation (system_root sys'))"
    and lt': "generation (system_metadata (system_common sys'))
              < pending_generation (system_metadata (system_common sys'))"
  from guarantee have rfg: "root_fault_guarantee (system_root sys) (root_view (system_common sys))"
    by (simp add: system_guarantee_def root_fault_guarantee_iff)
  then have rg: "root_guarantee (system_root sys) (root_view (system_common sys))"
    by (simp add: root_fault_guarantee_def)
  show "old_data_awaiting sys'"
  proof (cases "Root_component \<in> participants")
    case False
    note frame = system_step_frame_locals[OF step]
    from system_step_frame_metadata[OF step False]
    have meta: "system_metadata (system_common sys') = system_metadata (system_common sys)"
      by simp
    from frame False have op: "system_root sys' = system_root sys" by simp
    from failing' lt' op meta r4 have oda: "old_data_awaiting sys" by simp
    from system_step_awaiting_origin[OF step False] system_step_await_stays[OF step False]
    show ?thesis
      by (intro oda_persist[OF guarantee rg' step _ oda]) (auto simp: meta finalize_awaits_def delete_awaits_def)
  next
    case True
    from step show ?thesis
    proof (cases rule: system_step.cases)
      case (root_alone root_after shared_after)
      have fs: "root_fault_step
                    (system_root sys)
                    (root_view (system_common sys))
                    None
                    root_after
                    shared_after"
        by (rule root_protocol_fault_step[OF root_alone(2)])
      from root_fault_step_generation_same[OF fs rg, simplified] root_alone(3)
      have gen: "generation (system_metadata (system_common sys')) = generation (system_metadata (system_common sys))"
        by (simp add: root_inject_def root_view_def)
      have oda: "old_data_awaiting sys"
      proof (cases "root_failing_operation (root_operation (system_root sys))")
        case True
        from root_fault_step_failing_metadata[OF fs True, simplified] root_alone(3) lt' r4 True
        show ?thesis by (simp add: root_inject_def root_view_def)
      next
        case False
        from link_old_data_awaiting[OF old False] show ?thesis .
      qed
      show ?thesis
        by (rule oda_persist[OF guarantee rg' step gen oda]) (use root_alone(3) in simp_all)
    next
      case (root_fault_alone root_after shared_after)
      have fs: "root_fault_step
                    (system_root sys)
                    (root_view (system_common sys))
                    None
                    root_after
                    shared_after"
        using root_fault_alone(2) by (simp add: root_fault_step_def root_fault_alone_step_def)
      from root_fault_step_generation_same[OF fs rg, simplified] root_fault_alone(3)
      have gen: "generation (system_metadata (system_common sys')) = generation (system_metadata (system_common sys))"
        by (simp add: root_inject_def root_view_def)
      have oda: "old_data_awaiting sys"
      proof (cases "root_failing_operation (root_operation (system_root sys))")
        case True
        from root_fault_step_failing_metadata[OF fs True, simplified] root_fault_alone(3) lt' r4 True
        show ?thesis by (simp add: root_inject_def root_view_def)
      next
        case False
        from link_old_data_awaiting[OF old False] show ?thesis .
      qed
      show ?thesis
        by (rule oda_persist[OF guarantee rg' step gen oda]) (use root_fault_alone(3) in simp_all)
    next
      case (root_request_finalize request finalize_after root_after)
      from root_request_not_failing[OF root_request_finalize(3)] failing' root_request_finalize(4)
      show ?thesis by simp
    next
      case (root_request_delete request delete_after root_after)
      from root_request_not_failing[OF root_request_delete(3)] failing' root_request_delete(4)
      show ?thesis by simp
    next
      case (root_publish_finalize new_generation root_after shared_after snapshot_id expected existing new_data
          finalize_after sip_after)
      from root_answered_not_failing[OF root_protocol_fault_step[OF root_publish_finalize(2)]] failing' root_publish_finalize(6)
      show ?thesis by simp
    next
      case (root_publish_delete new_generation root_after shared_after run rewrite_map new_data delete_after sip_after)
      from root_answered_not_failing[OF root_protocol_fault_step[OF root_publish_delete(2)]] failing' root_publish_delete(6)
      show ?thesis by simp
    next
      case (root_fail_answer_finalize root_after snapshot_id expected existing new_data finalize_after sip_after)
      from root_answered_not_failing[OF root_fail_answer_finalize(2)] failing' root_fail_answer_finalize(6)
      show ?thesis by simp
    next
      case (root_fail_answer_delete root_after run rewrite_map new_data delete_after sip_after)
      from root_answered_not_failing[OF root_fail_answer_delete(2)] failing' root_fail_answer_delete(6)
      show ?thesis by simp
    next
      case (root_resolve_adopt candidate repository_data root_after shared_after sip_after)
      from root_resolve_adopt_data[OF rfg root_fault_step_resolved[OF root_resolve_adopt(2)]] root_resolve_adopt(4) lt'
      have bounds: "generation (system_metadata (system_common sys)) \<le> candidate"
        "candidate < pending_generation (system_metadata (system_common sys))"
        "generation (system_metadata (system_common sys')) = candidate"
        by (simp_all add: root_inject_def root_view_def)
      with bound have cand: "candidate = generation (system_metadata (system_common sys))" by simp
      from root_fault_step_resolved[OF root_resolve_adopt(2)]
      obtain latest metadata' where
        op: "root_operation (system_root sys) = Some (Resolve_adopt latest candidate repository_data)"
        unfolding root_resolve_adopt_def by blast
      from r4 op bounds cand have oda: "old_data_awaiting sys"
        by (simp add: root_failing_operation_def)
      show ?thesis
        by (rule oda_persist[OF guarantee rg' step _ oda]) (use root_resolve_adopt(4) bounds cand in simp_all)
    qed (use True in auto)
  qed
qed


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
    and rg': "root_guarantee (system_root sys') (root_view (system_common sys'))"
    and step: "system_step participants sys sys'"
  shows "link_unresolved_shape sys'"
  unfolding link_unresolved_shape_def
proof (intro allI impI)
  fix repository_data old
  assume member': "repository_data \<in> system_unresolved sys'" and reg': "register_data sys' = Some old"
  show "(\<exists>snapshot_id results metas. snapshot_id \<notin> snapshots old
                                     \<and> repository_data = add_snapshot snapshot_id results metas old)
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
            \<and> system_finalize sys' = system_finalize sys)"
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
  have "delete_after = None" by simp
  with root_fail_answer_delete(6) show ?thesis
    using op lt eq root_fail_answer_delete(3,5) by (intro disjI2 exI[of _ run] exI[of _ rewrite_map]
        exI[of _ sip_after]) simp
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
    from new_member_cases[OF True member' step] show ?thesis
    proof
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
    from new_member_cases[OF True member' step] show ?thesis
    proof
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
    qed
  qed
qed

lemma copy_relation_step:
  assumes guarantee: "system_guarantee sys" and chain: "link_shard_chain sys" and held_ok: "link_held_ok sys"
    and chosen: "link_generations_chosen sys"
    and step: "system_step participants sys sys'"
    and used_old: "old_gen \<in> used_generations sys"
    and hand: "repository_shard_generations (system_sip sys) key \<noteq> old_gen
               \<longrightarrow> generation_extends
                     (system_store (system_common sys))
                     key
                     old_gen
                     (repository_shard_generations (system_sip sys) key)
                 \<and> unheld_generation (system_sip sys) key old_gen"
    and cases: "repository_shard_generations (system_sip sys') key = repository_shard_generations (system_sip sys) key
                \<or> (\<exists>snapshot_id sip_after.
                      sip_step
                          (system_sip sys)
                          (Some (Receive_finalize_response (Finalize_failed snapshot_id)))
                          sip_after
                      \<and> system_sip sys' = sip_after)"
    and differs': "repository_shard_generations (system_sip sys') key \<noteq> old_gen"
  shows "generation_extends
             (system_store (system_common sys'))
             key
             old_gen
             (repository_shard_generations (system_sip sys') key)
         \<and> unheld_generation (system_sip sys') key old_gen"
proof -
  note used_copy = used_copy_generation[OF chosen, of key]
  note stays_old = used_generation_stays[OF guarantee step used_old, of key]
  note stays_copy = used_generation_stays[OF guarantee step used_copy, of key]
  from guarantee have queueing: "queueing (system_sip sys)" and distinct: "distinct_snapshots (system_sip sys)"
    by (simp_all add: system_guarantee_def sip_guarantee_def)
  from chosen have ordered: "success_chain_ordered (system_sip sys)"
    by (simp add: link_generations_chosen_def generations_fresh_def)
  have kept: "repository_shard_generations (system_sip sys') key = repository_shard_generations (system_sip sys) key
              \<Longrightarrow> ?thesis"
  proof -
    assume k1: "repository_shard_generations (system_sip sys') key = repository_shard_generations (system_sip sys) key"
    from differs' k1 hand have e: "generation_extends
                                       (system_store (system_common sys))
                                       key
                                       old_gen
                                       (repository_shard_generations (system_sip sys) key)"
      and u: "unheld_generation (system_sip sys) key old_gen" by simp_all
    from extends_transfer[OF e stays_old stays_copy] k1
    have "generation_extends
              (system_store (system_common sys'))
              key
              old_gen
              (repository_shard_generations (system_sip sys') key)" by simp
    moreover from unheld_generation_step[OF guarantee step u disjI2[OF used_old] differs']
    have "unheld_generation (system_sip sys') key old_gen" .
    ultimately show ?thesis by blast
  qed
  from cases show ?thesis
  proof
    assume "repository_shard_generations (system_sip sys') key = repository_shard_generations (system_sip sys) key"
    then show ?thesis by (rule kept)
  next
    assume "\<exists>snapshot_id sip_after.
               sip_step
                   (system_sip sys)
                   (Some (Receive_finalize_response (Finalize_failed snapshot_id)))
                   sip_after
               \<and> system_sip sys' = sip_after"
    then obtain snapshot_id sip_after where
      sip: "sip_step
                (system_sip sys)
                (Some (Receive_finalize_response (Finalize_failed snapshot_id)))
                sip_after"
      and sipeq: "system_sip sys' = sip_after" by blast
    from sip_step_finalize_failed_copy[OF sip] obtain before entry after where
      entries: "entries (system_sip sys) = before @ entry # after" "snapshot entry = snapshot_id"
      and copy': "repository_shard_generations sip_after =
         (\<lambda>key. case shards entry key of
                  Some (Shard_Snapshot_Status.Shard_success success) \<Rightarrow> success
                | _ \<Rightarrow> repository_shard_generations (system_sip sys) key)" by blast
    from copy' sipeq have c3: "repository_shard_generations (system_sip sys') key =
        (case shards entry key of
           Some (Shard_Snapshot_Status.Shard_success success) \<Rightarrow> success
         | _ \<Rightarrow> repository_shard_generations (system_sip sys) key)" by simp
    have member: "entry \<in> set (entries (system_sip sys))" using entries(1) by simp
    show ?thesis
    proof (cases "\<exists>success. shards entry key = Some (Shard_Snapshot_Status.Shard_success success)")
      case True
      then obtain success where success: "shards entry key = Some (Shard_Snapshot_Status.Shard_success success)" by blast
      with c3 have k1: "repository_shard_generations (system_sip sys') key = success" by simp
      with differs' have differs_success: "success \<noteq> old_gen" by simp
      from chain_entry_extends[OF chain held_ok member success]
      have e_copy: "generation_extends
                        (system_store (system_common sys))
                        key
                        (repository_shard_generations (system_sip sys) key)
                        success"
        and present_copy: "generation_entries
                               (system_store (system_common sys))
                               key
                               (repository_shard_generations (system_sip sys) key) \<noteq> None" by simp_all
      have success_held: "shard_held (system_sip sys) key success"
        unfolding shard_held_def using member success by (intro disjI2 bexI[of _ entry]) simp_all
      from shard_held_present[OF held_ok success_held]
      have present_success: "generation_entries (system_store (system_common sys)) key success \<noteq> None" .
      note stays_success = generation_stays_present[OF guarantee step present_success]
      have e_old: "generation_extends (system_store (system_common sys)) key old_gen success"
      proof (cases "repository_shard_generations (system_sip sys) key = old_gen")
        case True
        with e_copy show ?thesis by simp
      next
        case False
        from hand False have "generation_extends
                                  (system_store (system_common sys))
                                  key
                                  old_gen
                                  (repository_shard_generations (system_sip sys) key)" by simp
        from generation_extends_trans[OF this e_copy present_copy]
        show ?thesis .
      qed
      from extends_transfer[OF e_old stays_old stays_success] k1
      have extends': "generation_extends
                          (system_store (system_common sys'))
                          key
                          old_gen
                          (repository_shard_generations (system_sip sys') key)" by simp
      have unheld': "unheld_generation (system_sip sys') key old_gen"
      proof (cases "repository_shard_generations (system_sip sys) key = old_gen")
        case True
        from sip_failed_finalize_no_old_generation[OF queueing ordered distinct sip member entries(2) success]
          differs_success True
        show ?thesis using sipeq by (simp add: unheld_generation_def)
      next
        case False
        from hand False have u: "unheld_generation (system_sip sys) key old_gen" by simp
        from unheld_generation_step[OF guarantee step u disjI2[OF used_old] differs']
        show ?thesis .
      qed
      from extends' unheld' show ?thesis by blast
    next
      case False
      have notsucc: "\<And>x. (case shards entry key of
           Some (Shard_Snapshot_Status.Shard_success success) \<Rightarrow> success | _ \<Rightarrow> (x :: shard_generation)) = x"
        using False by (auto split: option.splits Shard_Snapshot_Status.shard_snapshot_status.splits)
      from c3 notsucc have "repository_shard_generations (system_sip sys') key
          = repository_shard_generations (system_sip sys) key" by metis
      then show ?thesis by (rule kept)
    qed
  qed
qed

lemma progress_retained:
  assumes "shard_progress_ok shared run key (Shard_rewritten update retained blobs)"
  shows "(\<forall>listing. generation_entries
                        (delete_store shared)
                        key
                        (delete_done_shard_generations (run_old run) key)
                    =
                     Some listing
                   \<longrightarrow> retained \<subseteq>\<^sub>m listing)
         \<and> (\<forall>uuid. update = Updated_shard_generation uuid
                \<longrightarrow> (\<forall>listing. generation_entries (delete_store shared) key (Shard_generation uuid) = Some listing
                          \<longrightarrow> listing = retained))"
proof -
  from assms obtain names where matches: "rewrite_matches
                                              (delete_store shared)
                                              (run_old run)
                                              (run_targets run)
                                              (fst key)
                                              (snd key)
                                              update
                                              retained"
    by auto
  from matches obtain entries where old: "old_shard_entries
                                              (delete_store shared)
                                              (run_old run)
                                              (fst key)
                                              (snd key)
                                              entries"
    and retained: "retained = retain_entries (surviving_names
                                                  (run_old run)
                                                  (run_targets run)
                                                  (fst key)) entries"
    and result: "case update of
            Updated_shard_generation uuid \<Rightarrow> \<not> entries_empty retained
            \<and> delete_store shared (Shard_generation_blob (fst key) (snd key) uuid)
                = Some (Shard_generation_content retained)
          | Deleted_shard_generation \<Rightarrow> entries_empty retained"
    by (auto simp: rewrite_matches_def)
  have subset: "retained \<subseteq>\<^sub>m entries"
    using retained by (auto simp: map_le_def retain_entries_def)
  have first: "\<forall>listing. generation_entries
                             (delete_store shared)
                             key
                             (delete_done_shard_generations (run_old run) key)
                         =
                          Some listing
                   \<longrightarrow> retained \<subseteq>\<^sub>m listing"
  proof (intro allI impI)
    fix listing
    assume listed: "generation_entries
                        (delete_store shared)
                        key
                        (delete_done_shard_generations (run_old run) key)
                    =
                     Some listing"
    from old show "retained \<subseteq>\<^sub>m listing"
    proof (unfold old_shard_entries_def, elim disjE conjE exE)
      assume gen: "shard_generations (run_old run) (fst key) (snd key) = Some New_shard_generation"
        and empty: "entries_empty entries"
      from listed gen have "listing = Map.empty"
        by (simp add: delete_done_shard_generations_def generation_entries_def)
      with empty retained show ?thesis by (auto simp: map_le_def retain_entries_def entries_empty_def)
    next
      fix uuid
      assume gen: "shard_generations (run_old run) (fst key) (snd key) = Some (Shard_generation uuid)"
        and blob: "delete_store shared (Shard_generation_blob (fst key) (snd key) uuid)
                     = Some (Shard_generation_content entries)"
      from listed gen blob have "listing = entries"
        by (simp add: delete_done_shard_generations_def generation_entries_def)
      with subset show ?thesis by simp
    qed
  qed
  have second: "\<forall>uuid. update = Updated_shard_generation uuid
              \<longrightarrow> (\<forall>listing. generation_entries (delete_store shared) key (Shard_generation uuid) = Some listing
                        \<longrightarrow> listing = retained)"
  proof (intro allI impI)
    fix uuid listing
    assume update: "update = Updated_shard_generation uuid"
      and listed: "generation_entries (delete_store shared) key (Shard_generation uuid) = Some listing"
    from result update have "delete_store shared (Shard_generation_blob (fst key) (snd key) uuid)
                               = Some (Shard_generation_content retained)" by simp
    with listed show "listing = retained" by (simp add: generation_entries_def)
  qed
  from first second show ?thesis by blast
qed


lemma link_delete_retained_step:
  assumes guarantee: "system_guarantee sys" and chosen: "link_generations_chosen sys"
    and retained: "link_delete_retained sys" and step: "system_step participants sys sys'"
  shows "link_delete_retained sys'"
  unfolding link_delete_retained_def
proof (intro allI impI)
  fix run rewrite_map new_data key update retained_files blobs
  assume pos': "system_delete sys' = Some (Delete_Snapshots_Contract.Await_publication
                                               run
                                               rewrite_map
                                               new_data)"
    and entry: "rewrite_map key = Some (Shard_rewritten update retained_files blobs)"
  from chosen have distinct: "news_distinct sys" by (simp add: link_generations_chosen_def)
  note grow = used_generations_grow[OF guarantee distinct step]
  show "delete_done_shard_generations (run_old run) key \<in> used_generations sys'
        \<and> (\<forall>listing. generation_entries
                         (system_store (system_common sys'))
                         key
                         (delete_done_shard_generations (run_old run) key)
                     =
                      Some listing
                       \<longrightarrow> retained_files \<subseteq>\<^sub>m listing)
        \<and> (\<forall>uuid. update = Updated_shard_generation uuid
               \<longrightarrow> Shard_generation uuid \<in> used_generations sys'
                 \<and> (\<forall>listing. generation_entries
                                  (system_store (system_common sys'))
                                  key
                                  (Shard_generation uuid)
                              =
                               Some listing
                                \<longrightarrow> listing = retained_files))"
  proof -
    have facts: "delete_done_shard_generations (run_old run) key \<in> used_generations sys
                 \<and> (\<forall>listing. generation_entries
                                  (system_store (system_common sys))
                                  key
                                  (delete_done_shard_generations (run_old run) key)
                              =
                               Some listing
                                \<longrightarrow> retained_files \<subseteq>\<^sub>m listing)
                 \<and> (\<forall>uuid. update = Updated_shard_generation uuid
                        \<longrightarrow> Shard_generation uuid \<in> used_generations sys
                          \<and> (\<forall>listing. generation_entries
                                           (system_store (system_common sys))
                                           key
                                           (Shard_generation uuid)
                                       =
                                        Some listing
                                         \<longrightarrow> listing = retained_files))"
    proof (cases "system_delete sys' = system_delete sys")
      case True
      from retained[unfolded link_delete_retained_def, rule_format, of run rewrite_map new_data key update retained_files blobs]
        True pos' entry
      show ?thesis by simp
    next
      case False
      from system_step_delete_move[OF step False] pos'
      obtain event shared' where dstep: "delete_step
                                             (system_delete sys)
                                             (delete_view (system_common sys))
                                             event
                                             (system_delete sys')
                                             shared'" by auto
      from delete_step_to_await_map[OF dstep pos']
      have position: "system_delete sys = Some (Rewrite_shards run rewrite_map)" .
      from guarantee have "delete_guarantee (system_delete sys) (delete_view (system_common sys))"
        by (simp add: system_guarantee_def)
      from delete_guarantee_position[OF this position] entry
      have progress: "shard_progress_ok
                          (delete_view (system_common sys))
                          run
                          key
                          (Shard_rewritten update retained_files blobs)"
        by (simp only: delete_position_ok.simps)
      from progress_retained[OF progress]
      have p1: "\<forall>listing. generation_entries
                              (system_store (system_common sys))
                              key
                              (delete_done_shard_generations (run_old run) key)
                          =
                           Some listing
                   \<longrightarrow> retained_files \<subseteq>\<^sub>m listing"
        and p2: "\<forall>uuid. update = Updated_shard_generation uuid
              \<longrightarrow> (\<forall>listing. generation_entries
                               (system_store (system_common sys))
                               key
                               (Shard_generation uuid)
                           =
                            Some listing
                        \<longrightarrow> listing = retained_files)"
        by (simp_all add: delete_view_def)
      from chosen position have "data_generations_used (used_generations sys) (run_old run)"
        and rw: "rewrites_used (used_generations sys) rewrite_map"
        by (simp_all add: link_generations_chosen_def delete_generations_used_def)
      then have old_used: "delete_done_shard_generations (run_old run) key \<in> used_generations sys"
        by (cases key) (auto simp: data_generations_used_def delete_done_shard_generations_def
            used_generations_def split: option.splits)
      from rw entry have new_used: "\<forall>uuid. update = Updated_shard_generation uuid
                                      \<longrightarrow> Shard_generation uuid \<in> used_generations sys"
        unfolding rewrites_used_def by blast
      from old_used p1 p2 new_used show ?thesis by blast
    qed
    from facts have old_used: "delete_done_shard_generations (run_old run) key \<in> used_generations sys"
      and p1: "\<forall>listing. generation_entries
                             (system_store (system_common sys))
                             key
                             (delete_done_shard_generations (run_old run) key)
                         =
                          Some listing
                       \<longrightarrow> retained_files \<subseteq>\<^sub>m listing"
      and p2: "\<forall>uuid. update = Updated_shard_generation uuid
               \<longrightarrow> Shard_generation uuid \<in> used_generations sys
                 \<and> (\<forall>listing. generation_entries
                                  (system_store (system_common sys))
                                  key
                                  (Shard_generation uuid)
                              =
                               Some listing
                                \<longrightarrow> listing = retained_files)" by blast+
    note stays_old = used_generation_stays[OF guarantee step old_used, of key]
    show ?thesis
    proof (intro conjI allI impI)
      from old_used grow show "delete_done_shard_generations (run_old run) key \<in> used_generations sys'" by blast
    next
      fix listing
      assume "generation_entries
                  (system_store (system_common sys'))
                  key
                  (delete_done_shard_generations (run_old run) key)
              =
               Some listing"
      with stays_old have "generation_entries
                               (system_store (system_common sys))
                               key
                               (delete_done_shard_generations (run_old run) key)
                           =
                            Some listing"
        by (simp add: generation_stays_def)
      with p1 show "retained_files \<subseteq>\<^sub>m listing" by blast
    next
      fix uuid
      assume update: "update = Updated_shard_generation uuid"
      from p2 update have new_used: "Shard_generation uuid \<in> used_generations sys" by blast
      with grow show "Shard_generation uuid \<in> used_generations sys'" by blast
    next
      fix uuid listing
      assume update: "update = Updated_shard_generation uuid"
        and listed: "generation_entries
                         (system_store (system_common sys'))
                         key
                         (Shard_generation uuid)
                     =
                      Some listing"
      from p2 update have new_used: "Shard_generation uuid \<in> used_generations sys"
        and content: "\<forall>listing. generation_entries
                                    (system_store (system_common sys))
                                    key
                                    (Shard_generation uuid)
                                =
                                 Some listing \<longrightarrow> listing = retained_files" by blast+
      note stays_new = used_generation_stays[OF guarantee step new_used, of key]
      from listed stays_new have "generation_entries
                                      (system_store (system_common sys))
                                      key
                                      (Shard_generation uuid)
                                  =
                                   Some listing" by (simp add: generation_stays_def)
      with content show "listing = retained_files" by blast
    qed
  qed
qed

lemma copy_moves_only_by_failed_finalize:
  assumes step: "system_step participants sys sys'"
    and quiet: "root_resolving_operation (root_operation (system_root sys))"
  shows "repository_shard_generations (system_sip sys') = repository_shard_generations (system_sip sys)
         \<or> (\<exists>snapshot_id sip_after.
               sip_step
                   (system_sip sys)
                   (Some (Receive_finalize_response (Finalize_failed snapshot_id)))
                   sip_after
               \<and> system_sip sys' = sip_after)"
  using step
proof (cases rule: system_step.cases)
  case (sip_alone event sip_after)
  from sip_local_event_cases[OF sip_alone(3)] have nf: "\<forall>snapshot_id reported.
              event \<noteq> Some (Receive_finalize_response (Finalize_done snapshot_id reported))"
    and nd: "\<forall>reported shards. event \<noteq> Some (Receive_delete_published reported shards)"
    and nc: "\<forall>reported. event = Some (Cleanup_done reported) \<longrightarrow> reported = safe_generation (system_sip sys)"
    by simp_all
  from sip_step_copy_stays[OF sip_alone(2) nf nd conjunct1[OF sip_local_event_no_failure[OF sip_alone(3)]]] sip_step_safe_stays[OF sip_alone(2) nf nd nc sip_local_event_no_resolution[OF sip_alone(3)]] sip_alone(7)
  show ?thesis by simp
next
  case (shard_result result shard_after shared_after sip_after)
  from sip_step_copy_stays[OF shard_result(3)] sip_step_safe_stays[OF shard_result(3)] shard_result(4)
  show ?thesis by simp
next
  case (root_publish_finalize new_generation root_after shared_after snapshot_id expected existing new_data
      finalize_after sip_after)
  from root_published_commit[OF root_publish_finalize(2)] quiet
  show ?thesis by (auto simp: root_quiet_operation_def root_resolving_operation_def)
next
  case (finalize_request request sip_after finalize_after)
  obtain snapshot_id expected request_results where
    request: "request = Finalize_start snapshot_id expected request_results" by (cases request)
  from sip_step_copy_stays[OF finalize_request(2)[unfolded request]]
    sip_step_safe_stays[OF finalize_request(2)[unfolded request]] finalize_request(4)
  show ?thesis by simp
next
  case (delete_request request sip_after delete_after)
  obtain targets expected where request: "request = Delete_start targets expected" by (cases request)
  from sip_step_copy_stays[OF delete_request(2)[unfolded request]]
    sip_step_safe_stays[OF delete_request(2)[unfolded request]] delete_request(4)
  show ?thesis by simp
next
  case (root_publish_delete publish_generation root_after shared_after publish_run publish_rewrite publish_data
      delete_after publish_sip)
  from root_published_commit[OF root_publish_delete(2)] quiet
  show ?thesis by (auto simp: root_quiet_operation_def root_resolving_operation_def)
next
  case (delete_report reported_generation reported_shards delete_after sip_after)
  from sip_step_copy_stays[OF delete_report(3)] sip_step_safe_stays[OF delete_report(3)] delete_report(4)
  show ?thesis by simp
next
  case (restore_marker marker restore_after sip_after)
  from sip_step_copy_stays[OF restore_marker(3)] sip_step_safe_stays[OF restore_marker(3)]
    restore_marker(5)
  show ?thesis by simp
next
  case (finalize_write_failed snapshot_id finalize_after shared_after sip_after)
  with finalize_write_failed show ?thesis by (intro disjI2 exI[of _ snapshot_id] exI[of _ sip_after]) auto
next
  case (root_fail_answer_finalize root_after snapshot_j expected_j existing_j new_j finalize_after sip_after)
  from root_fail_answer_finalize show ?thesis
    by (intro disjI2 exI[of _ snapshot_j] exI[of _ sip_after]) auto
next
  case (delete_write_failed key delete_after shared_after sip_after)
  from sip_step_copy_stays[OF delete_write_failed(3)] sip_step_safe_stays[OF delete_write_failed(3)] delete_write_failed(4)
  show ?thesis by simp
next
  case (root_fail_answer_delete root_after run rewrite_map new_data delete_after sip_after)
  from sip_step_copy_stays[OF root_fail_answer_delete(5)] sip_step_safe_stays[OF root_fail_answer_delete(5)] root_fail_answer_delete(6)
  show ?thesis by simp
next
  case (root_resolve_adopt candidate repository_data root_after shared_after sip_after)
  from sip_step_root_resolved[OF root_resolve_adopt(3)] root_resolve_adopt(4)
  show ?thesis by simp
qed (auto split: if_splits)

lemma shard_held_chosen:
  assumes guarantee: "system_guarantee sys" and held_ok: "link_held_ok sys"
    and held: "shard_held (system_sip sys) key shard_gen" and gen: "shard_gen = Shard_generation uuid"
  shows "uuid \<in> chosen_uuids (system_common sys)"
proof -
  from shard_held_present[OF held_ok held] gen
  have "system_store (system_common sys) (Shard_generation_blob (fst key) (snd key) uuid) \<noteq> None"
    by (auto simp: generation_entries_def split: option.splits blob_content.splits)
  from system_guarantee_uuids_used[OF guarantee this]
  show ?thesis by simp
qed

lemma delete_step_rewrite_origin:
  assumes "delete_step local shared event local' shared'"
    and "local' = Some (Rewrite_shards run rewrite_map')
         \<or> (\<exists>new_data. local' = Some (Delete_Snapshots_Contract.Await_publication
                                          run
                                          rewrite_map'
                                          new_data))"
    and "rewrite_map' key = Some (Shard_rewritten (Updated_shard_generation uuid) retained blobs)"
  shows "(\<exists>rewrite_map. (local = Some (Rewrite_shards run rewrite_map)
                         \<or> (\<exists>new_data. local = Some (Delete_Snapshots_Contract.Await_publication
                                                         run
                                                         rewrite_map
                                                         new_data)))
                        \<and> rewrite_map key = Some (Shard_rewritten
                                                      (Updated_shard_generation uuid)
                                                      retained
                                                      blobs))
         \<or> uuid \<notin> chosen_uuids shared"
  using assms
  unfolding delete_step_def delete_list_root_blobs_def delete_read_old_data_def
    delete_list_index_containers_def delete_list_shard_def delete_read_shard_generation_def
    delete_write_shard_generation_def delete_start_def delete_send_write_index_gen_def
    delete_receive_published_def delete_report_done_def delete_emit_removal_list_def
  apply (elim disjE exE conjE)
  apply (simp_all add: initial_rewrites_def split: if_splits)
  subgoal premises p
    using arg_cong[where f = "\<lambda>m. m key", OF conjunct2[OF p(2)]] p(1) by (simp split: if_splits)
  subgoal premises p for keya rewrite_map names repository_store'
    using arg_cong[where f = "\<lambda>m. m key", OF p(2)] p(1) by (cases "key = keya") simp_all
  subgoal premises p for keya rewrite_map names entries repository_store'
    using arg_cong[where f = "\<lambda>m. m key", OF p(2)] p(1)
    by (cases "key = keya") (simp_all add: Let_def split: if_splits)
  subgoal premises p for keya rewrite_map names entries new_uuid repository_store'
  proof (cases "key = keya")
    case True
    from arg_cong[where f = "\<lambda>m. m key", OF p(2)] p(1) True have "uuid = new_uuid" by simp
    with p(6) show ?thesis by simp
  next
    case False
    from arg_cong[where f = "\<lambda>m. m key", OF p(2)] p(1) False show ?thesis by simp
  qed
  done

lemma delete_rewrite_used:
  assumes chosen: "link_generations_chosen sys" and retained: "link_delete_retained sys"
    and pos: "system_delete sys = Some (Rewrite_shards run rewrite_map)
              \<or> (\<exists>new_data. system_delete sys
                             = Some (Delete_Snapshots_Contract.Await_publication
                                         run
                                         rewrite_map
                                         new_data))"
    and entry: "rewrite_map key = Some (Shard_rewritten
                                            (Updated_shard_generation uuid)
                                            retained_files
                                            blobs)"
  shows "Shard_generation uuid \<in> used_generations sys"
  using pos
proof
  assume position: "system_delete sys = Some (Rewrite_shards run rewrite_map)"
  from chosen position have "rewrites_used (used_generations sys) rewrite_map"
    by (simp add: link_generations_chosen_def delete_generations_used_def)
  with entry show ?thesis unfolding rewrites_used_def by blast
next
  assume "\<exists>new_data. system_delete sys = Some (Delete_Snapshots_Contract.Await_publication
                                                   run
                                                   rewrite_map
                                                   new_data)"
  then obtain new_data where position: "system_delete sys
       = Some (Delete_Snapshots_Contract.Await_publication run rewrite_map new_data)" by blast
  from retained[unfolded link_delete_retained_def, rule_format, OF position entry] entry
  show ?thesis by blast
qed

lemma link_delete_unheld_step:
  assumes guarantee: "system_guarantee sys" and chosen: "link_generations_chosen sys"
    and retained: "link_delete_retained sys" and held_ok: "link_held_ok sys"
    and unheld: "link_delete_unheld sys" and step: "system_step participants sys sys'"
  shows "link_delete_unheld sys'"
  unfolding link_delete_unheld_def
proof (intro allI impI)
  fix run rewrite_map key retained_files blobs uuid
  assume pos': "system_delete sys' = Some (Rewrite_shards run rewrite_map)
                \<or> (\<exists>new_data. system_delete sys'
                               = Some (Delete_Snapshots_Contract.Await_publication
                                           run
                                           rewrite_map
                                           new_data))"
    and entry: "rewrite_map key = Some (Shard_rewritten
                                            (Updated_shard_generation uuid)
                                            retained_files
                                            blobs)"
  have before: "\<not> shard_held (system_sip sys) key (Shard_generation uuid)
                \<and> uuid \<notin> record_news (system_shard sys)"
  proof -
    have from_position: "\<And>rewrite_map. (system_delete sys = Some (Rewrite_shards run rewrite_map)
                                        \<or> (\<exists>new_data. system_delete sys
                                                       = Some (Delete_Snapshots_Contract.Await_publication
                                                                   run
                                                                   rewrite_map
                                                                   new_data)))
          \<Longrightarrow> rewrite_map key = Some (Shard_rewritten
                                        (Updated_shard_generation uuid)
                                        retained_files
                                        blobs)
          \<Longrightarrow> \<not> shard_held (system_sip sys) key (Shard_generation uuid)
            \<and> uuid \<notin> record_news (system_shard sys)"
    proof -
      fix rewrite_map
      assume position: "system_delete sys = Some (Rewrite_shards run rewrite_map)
                        \<or> (\<exists>new_data. system_delete sys
                                       = Some (Delete_Snapshots_Contract.Await_publication
                                                   run
                                                   rewrite_map
                                                   new_data))"
        and entry: "rewrite_map key = Some (Shard_rewritten
                                                (Updated_shard_generation uuid)
                                                retained_files
                                                blobs)"
      from unheld[unfolded link_delete_unheld_def, rule_format, OF position entry]
      have "\<not> shard_held (system_sip sys) key (Shard_generation uuid)" .
      moreover from delete_rewrite_used[OF chosen retained position entry]
      have "uuid \<notin> record_news (system_shard sys)" by (simp add: used_generations_def)
      ultimately show "\<not> shard_held (system_sip sys) key (Shard_generation uuid)
                       \<and> uuid \<notin> record_news (system_shard sys)" by blast
    qed
    show ?thesis
    proof (cases "system_delete sys' = system_delete sys")
      case True
      from pos' True have posb: "system_delete sys = Some (Rewrite_shards run rewrite_map)
                                 \<or> (\<exists>new_data. system_delete sys
                                                = Some (Delete_Snapshots_Contract.Await_publication
                                                            run
                                                            rewrite_map
                                                            new_data))"
        by simp
      from from_position[OF posb entry] show ?thesis .
    next
      case False
      from pos' have ne: "system_delete sys' \<noteq> None" by auto
      from system_step_delete_move[OF step False ne]
      obtain event shared' where
        dstep: "delete_step
                    (system_delete sys)
                    (delete_view (system_common sys))
                    event
                    (system_delete sys')
                    shared'"
        by blast
      from delete_step_rewrite_origin[OF dstep pos' entry]
      show ?thesis
      proof
        assume "\<exists>rewrite_map0. (system_delete sys = Some (Rewrite_shards run rewrite_map0)
                                \<or> (\<exists>new_data. system_delete sys = Some (Delete_Snapshots_Contract.Await_publication
                                                                            run
                                                                            rewrite_map0
                                                                            new_data)))
                               \<and> rewrite_map0 key = Some (Shard_rewritten
                                                              (Updated_shard_generation uuid)
                                                              retained_files
                                                              blobs)"
        then show ?thesis using from_position by blast
      next
        assume fresh: "uuid \<notin> chosen_uuids (delete_view (system_common sys))"
        then have fresh: "uuid \<notin> chosen_uuids (system_common sys)" by (simp add: delete_view_def)
        have "\<not> shard_held (system_sip sys) key (Shard_generation uuid)"
        proof
          assume "shard_held (system_sip sys) key (Shard_generation uuid)"
          from shard_held_chosen[OF guarantee held_ok this refl] fresh
          show False by blast
        qed
        moreover have "uuid \<notin> record_news (system_shard sys)"
        proof
          assume "uuid \<in> record_news (system_shard sys)"
          then obtain other where "uuid \<in> news_of (system_shard sys other)" unfolding record_news_def by blast
          from news_chosen[OF guarantee this] fresh
          show False by blast
        qed
        ultimately show ?thesis by blast
      qed
    qed
  qed
  show "\<not> shard_held (system_sip sys') key (Shard_generation uuid)"
  proof (rule unheld_step_general[OF guarantee step conjunct1[OF before]])
    from conjunct2[OF before] show "\<forall>uuid'. Shard_generation uuid = Shard_generation uuid'
                                      \<longrightarrow> uuid' \<notin> record_news (system_shard sys)" by simp
  next
    from pos' show "repository_shard_generations (system_sip sys') key \<noteq> Shard_generation uuid
                    \<or> (\<forall>run rewrite_map new_data published removals.
                          system_delete sys' \<noteq> Some (Report_deleted
                                                         run
                                                         rewrite_map
                                                         new_data
                                                         published
                                                         removals))"
      by (intro disjI2) auto
  qed
qed

lemma data_used_generation:
  assumes "data_generations_used (used_generations sys) repository_data"
  shows "delete_done_shard_generations repository_data key \<in> used_generations sys"
  using assms
  by (cases key) (auto simp: data_generations_used_def delete_done_shard_generations_def used_generations_def
      split: option.splits)

lemma data_generation_present:
  assumes typed: "store_typed store"
    and intact: "reachable_blobs store repository_data \<subseteq> present_blobs store"
  shows "generation_entries store key (delete_done_shard_generations repository_data key) \<noteq> None"
proof (cases "shard_generations repository_data (fst key) (snd key)")
  case None
  then show ?thesis by (simp add: delete_done_shard_generations_def generation_entries_def)
next
  case (Some shard_gen)
  show ?thesis
  proof (cases shard_gen)
    case New_shard_generation
    with Some show ?thesis by (simp add: delete_done_shard_generations_def generation_entries_def)
  next
    case (Shard_generation uuid)
    with Some have gen: "shard_generations repository_data (fst key) (snd key) = Some (Shard_generation uuid)" by simp
    have ref: "Shard_generation_blob (fst key) (snd key) uuid \<in> referenced_blobs repository_data"
      using gen by (auto simp: referenced_blobs_def shard_generation_blobs_def)
    from subsetD[OF intact subsetD[OF referenced_blobs_reachable[of repository_data store] ref]]
    have complete: "Shard_generation_blob (fst key) (snd key) uuid \<in> present_blobs store"
      using intact referenced_blobs_reachable[of repository_data store] ref by blast
    then obtain content where c: "store (Shard_generation_blob (fst key) (snd key) uuid) = Some content"
      and notpartial: "content \<noteq> Partial_blob_content" by (auto simp: present_blobs_def)
    with typed have "content_fits (Shard_generation_blob (fst key) (snd key) uuid) content"
      by (auto simp: store_typed_def)
    then obtain history where "content = Shard_generation_content history"
      by (cases content) (use notpartial in \<open>auto simp: content_fits_def\<close>)
    with c gen show ?thesis by (simp add: delete_done_shard_generations_def generation_entries_def)
  qed
qed

lemma link_unresolved_copy_step:
  assumes reachable: "system_reachable sys" and guarantee: "system_guarantee sys" and live: "live_set sys"
    and step: "system_step participants sys sys'"
  shows "link_unresolved_copy sys'"
  unfolding link_unresolved_copy_def
proof (intro allI impI)
  fix member_data
  assume member': "member_data \<in> system_unresolved sys'"
  from live have chain: "link_shard_chain sys" and held_ok: "link_held_ok sys" and unresolved: "link_unresolved sys"
    by (simp_all add: live_set_def live_set_held_def)
  from live have chosen: "link_generations_chosen sys" and typed: "link_store_typed sys"
    and handed: "link_handed_copy sys" and data: "link_finalize_data sys" and clinks: "container_links sys"
    by (simp_all add: live_set_def live_set_held_def live_set_base_def)
  from clinks have register: "link_register_safe sys" by (simp add: container_links_def)
  from unresolved have roots: "link_unresolved_roots sys" and unresolved_copy: "link_unresolved_copy sys"
    and retained: "link_delete_retained sys" and unheld: "link_delete_unheld sys"
    by (simp_all add: link_unresolved_def)
  from chosen have distinct_news: "news_distinct sys" by (simp add: link_generations_chosen_def)
  note grow = used_generations_grow[OF guarantee distinct_news step]
  have at_to_used: "\<And>data0. data_generations_used (used_generations sys) data0
                    \<Longrightarrow> data_generations_used (used_generations sys') data0"
    by (rule data_generations_used_mono[OF _ grow])
  show "data_generations_used (used_generations sys') member_data
        \<and> (\<forall>key. repository_shard_generations (system_sip sys') key
                  \<noteq> delete_done_shard_generations member_data key
              \<longrightarrow> generation_extends
                    (system_store (system_common sys'))
                    key
                    (delete_done_shard_generations member_data key)
                    (repository_shard_generations (system_sip sys') key)
                \<and> unheld_generation
                      (system_sip sys')
                      key
                      (delete_done_shard_generations member_data key))"
  proof (cases "member_data \<notin> system_unresolved sys")
    case False
    then have member: "member_data \<in> system_unresolved sys" by simp
    then have ne: "system_unresolved sys \<noteq> {}" by blast
    from roots ne have quiet: "root_resolving_operation (root_operation (system_root sys))"
      by (simp add: link_unresolved_roots_def)
    from unresolved_copy[unfolded link_unresolved_copy_def, rule_format, OF member]
    have used: "data_generations_used (used_generations sys) member_data"
      and rest: "\<forall>key. repository_shard_generations (system_sip sys) key
                    \<noteq> delete_done_shard_generations member_data key
                  \<longrightarrow> generation_extends
                        (system_store (system_common sys))
                        key
                        (delete_done_shard_generations member_data key)
                        (repository_shard_generations (system_sip sys) key)
                    \<and> unheld_generation
                          (system_sip sys)
                          key
                          (delete_done_shard_generations member_data key)"
      by simp_all
    note moves = copy_moves_only_by_failed_finalize[OF step quiet]
    have used': "data_generations_used (used_generations sys') member_data"
      using used by (rule at_to_used)
    show ?thesis
    proof (rule conjI[OF used'], intro allI impI)
      fix key
      assume differs': "repository_shard_generations (system_sip sys') key
                          \<noteq> delete_done_shard_generations member_data key"
      from moves have cases: "repository_shard_generations (system_sip sys') key = repository_shard_generations (system_sip sys) key
                              \<or> (\<exists>snapshot_id sip_after.
                                    sip_step
                                        (system_sip sys)
                                        (Some (Receive_finalize_response (Finalize_failed snapshot_id)))
                                        sip_after
                                    \<and> system_sip sys' = sip_after)"
        by auto
      from copy_relation_step[OF guarantee chain held_ok chosen step data_used_generation[OF used, of key] spec[OF rest, of key] cases
          differs']
      show "generation_extends
                (system_store (system_common sys'))
                key
                (delete_done_shard_generations member_data key)
                (repository_shard_generations (system_sip sys') key)
            \<and> unheld_generation
                  (system_sip sys')
                  key
                  (delete_done_shard_generations member_data key)" .
    qed
  next
    case True
    from new_member_cases[OF True member' step] show ?thesis
    proof (elim disjE exE conjE)
      fix snapshot_id expected existing sip_after
      assume pos: "system_finalize sys = Some (Finalizer_Contract.Await_publication
                                                   snapshot_id
                                                   expected
                                                   existing
                                                   member_data)"
        and op: "root_operation (system_root sys) = Some Fail_publish"
        and lt: "generation (system_metadata (system_common sys))
                 < pending_generation (system_metadata (system_common sys))"
        and sip: "sip_step
                      (system_sip sys)
                      (Some (Receive_finalize_response (Finalize_failed snapshot_id)))
                      sip_after"
        and sipeq: "system_sip sys' = sip_after" and common: "system_common sys' = system_common sys"
      from establish_old_data[OF roots op lt, unfolded old_data_awaiting_def] pos
      have "register_data sys = Some existing" by blast
      then have at: "repository_data_at (system_store (system_common sys)) (safe_generation (system_sip sys))
                       = Some existing"
        using register by (simp add: register_data_def link_register_safe_def)
      from chosen pos have used: "data_generations_used (used_generations sys) existing
                                  \<and> data_generations_used (used_generations sys) member_data"
        by (simp add: link_generations_chosen_def finalize_generations_used_def)
      from link_finalize_data_await[OF data pos] obtain entry0 where entry0: "entry0 \<in> set (entries (system_sip sys))"
        "snapshot entry0 = snapshot_id"
        "\<forall>key. delete_done_shard_generations member_data key =
           (case shards entry0 key of
              Some (Shard_Snapshot_Status.Shard_success success) \<Rightarrow> success
            | _ \<Rightarrow> delete_done_shard_generations existing key)"
        by (auto simp: finalize_data_from_entry_def)
      from sip_step_finalize_failed_copy[OF sip] obtain before entry after where
        entries: "entries (system_sip sys) = before @ entry # after" "snapshot entry = snapshot_id"
        and copy': "repository_shard_generations sip_after =
           (\<lambda>key. case shards entry key of
                    Some (Shard_Snapshot_Status.Shard_success success) \<Rightarrow> success
                  | _ \<Rightarrow> repository_shard_generations (system_sip sys) key)" by blast
      from guarantee have distinct: "distinct_snapshots (system_sip sys)"
        by (simp add: system_guarantee_def sip_guarantee_def)
      from entries entry0 have "entry0 = entry"
        using distinct_snapshots_same[OF distinct entry0(1)] by auto
      have used': "data_generations_used (used_generations sys') member_data"
        using used by (blast intro: at_to_used)
      show ?thesis
      proof (rule conjI[OF used'], intro allI impI)
        fix key
        assume differs': "repository_shard_generations (system_sip sys') key
                            \<noteq> delete_done_shard_generations member_data key"
        from copy' sipeq have c3: "repository_shard_generations (system_sip sys') key =
            (case shards entry key of
               Some (Shard_Snapshot_Status.Shard_success success) \<Rightarrow> success
             | _ \<Rightarrow> repository_shard_generations (system_sip sys) key)" by simp
        have e3: "delete_done_shard_generations member_data key =
            (case shards entry key of
               Some (Shard_Snapshot_Status.Shard_success success) \<Rightarrow> success
             | _ \<Rightarrow> delete_done_shard_generations existing key)"
          using spec[OF entry0(3), of key] \<open>entry0 = entry\<close> by simp
        have notsucc: "\<not> (\<exists>success. shards entry key = Some (Shard_Snapshot_Status.Shard_success success))"
        proof
          assume "\<exists>success. shards entry key = Some (Shard_Snapshot_Status.Shard_success success)"
          then obtain success where "shards entry key = Some (Shard_Snapshot_Status.Shard_success success)" by blast
          with c3 e3 differs' show False by simp
        qed
        have ns: "\<And>x. (case shards entry key of
             Some (Shard_Snapshot_Status.Shard_success success) \<Rightarrow> success | _ \<Rightarrow> (x :: shard_generation)) = x"
          using notsucc by (auto split: option.splits Shard_Snapshot_Status.shard_snapshot_status.splits)
        from c3 ns have k1: "repository_shard_generations (system_sip sys') key
            = repository_shard_generations (system_sip sys) key" by metis
        from e3 ns have k2: "delete_done_shard_generations member_data key = delete_done_shard_generations existing key"
          by metis
        from differs' k2 have differs_old: "repository_shard_generations (system_sip sys') key
                                              \<noteq> delete_done_shard_generations existing key" by simp
        have hand: "repository_shard_generations (system_sip sys) key \<noteq> delete_done_shard_generations existing key
                    \<longrightarrow> generation_extends
                          (system_store (system_common sys))
                          key
                          (delete_done_shard_generations existing key)
                          (repository_shard_generations (system_sip sys) key)
                      \<and> unheld_generation
                            (system_sip sys)
                            key
                            (delete_done_shard_generations existing key)"
          using handed[unfolded link_handed_copy_def, rule_format, OF at, of key] by simp
        have cases: "repository_shard_generations (system_sip sys') key = repository_shard_generations (system_sip sys) key
                     \<or> (\<exists>snapshot_id sip_after.
                           sip_step
                               (system_sip sys)
                               (Some (Receive_finalize_response (Finalize_failed snapshot_id)))
                               sip_after
                           \<and> system_sip sys' = sip_after)" using k1 by blast
        from copy_relation_step[OF guarantee chain held_ok chosen step data_used_generation[OF conjunct1[OF used], of key]
            hand cases differs_old]
        show "generation_extends
                  (system_store (system_common sys'))
                  key
                  (delete_done_shard_generations member_data key)
                  (repository_shard_generations (system_sip sys') key)
              \<and> unheld_generation
                    (system_sip sys')
                    key
                    (delete_done_shard_generations member_data key)"
          using k2 by simp
      qed
    next
      fix run rewrite_map sip_after
      assume pos: "system_delete sys = Some (Delete_Snapshots_Contract.Await_publication
                                                 run
                                                 rewrite_map
                                                 member_data)"
        and op: "root_operation (system_root sys) = Some Fail_publish"
        and lt: "generation (system_metadata (system_common sys))
                 < pending_generation (system_metadata (system_common sys))"
        and sip: "sip_step (system_sip sys) (Some Receive_delete_failed) sip_after"
        and sipeq: "system_sip sys' = sip_after" and common: "system_common sys' = system_common sys"
      from establish_old_data[OF roots op lt, unfolded old_data_awaiting_def] pos
      have "register_data sys = Some (run_old run)" by blast
      then have at: "repository_data_at (system_store (system_common sys)) (safe_generation (system_sip sys))
                       = Some (run_old run)"
        using register by (simp add: register_data_def link_register_safe_def)
      from guarantee have intact: "intact (system_store (system_common sys)) (generation (system_metadata (system_common sys)))"
        by (simp add: system_guarantee_def root_guarantee_def root_safe_generation_intact_def root_view_def)
      from intact register at obtain data0 where
        at0: "repository_data_at (system_store (system_common sys)) (safe_generation (system_sip sys)) = Some data0"
        and reach0: "reachable_blobs (system_store (system_common sys)) data0
                       \<subseteq> present_blobs (system_store (system_common sys))"
        by (auto simp: intact_def link_register_safe_def)
      from at at0 have data0: "data0 = run_old run" by simp
      from typed have store_typed: "store_typed (system_store (system_common sys))" by (simp add: link_store_typed_def)
      note old_present = data_generation_present[OF store_typed reach0[unfolded data0]]
      from chosen pos have used: "data_generations_used (used_generations sys) member_data"
        by (simp_all add: link_generations_chosen_def delete_generations_used_def)
      from chosen at have old_used: "data_generations_used (used_generations sys) (run_old run)"
        by (auto simp: link_generations_chosen_def)
      from guarantee have dguarantee: "delete_guarantee (system_delete sys) (delete_view (system_common sys))"
        by (simp add: system_guarantee_def)
      from delete_guarantee_position[OF dguarantee pos]
      have position: "member_data = remove_snapshots
                                        (run_targets run)
                                        (rewrite_updates rewrite_map)
                                        (run_old run)"
        by (auto simp only: delete_position_ok.simps delete_view_def delete_shared.simps)
      have quiet_event: "\<forall>snapshot_id reported. Some Receive_delete_failed
                           \<noteq> Some (Receive_finalize_response (Finalize_done snapshot_id reported))"
        "\<forall>reported shards. Some Receive_delete_failed \<noteq> Some (Receive_delete_published reported shards)"
        "\<forall>snapshot_id. Some Receive_delete_failed \<noteq> Some (Receive_finalize_response (Finalize_failed snapshot_id))"
        by simp_all
      from sip_step_copy_stays[OF sip quiet_event] sipeq
      have copy_same: "repository_shard_generations (system_sip sys') = repository_shard_generations (system_sip sys)"
        by simp
      have used': "data_generations_used (used_generations sys') member_data"
        using used by (rule at_to_used)
      show ?thesis
      proof (rule conjI[OF used'], intro allI impI)
        fix key
        assume differs': "repository_shard_generations (system_sip sys') key
                            \<noteq> delete_done_shard_generations member_data key"
        with copy_same have differs: "repository_shard_generations (system_sip sys) key
                            \<noteq> delete_done_shard_generations member_data key" by simp
        have no_report: "repository_shard_generations (system_sip sys') key = repository_shard_generations (system_sip sys) key"
          using copy_same by simp
        have hand_old: "repository_shard_generations (system_sip sys) key \<noteq> delete_done_shard_generations (run_old run) key
                    \<longrightarrow> generation_extends
                          (system_store (system_common sys))
                          key
                          (delete_done_shard_generations (run_old run) key)
                          (repository_shard_generations (system_sip sys) key)
                      \<and> unheld_generation
                            (system_sip sys)
                            key
                            (delete_done_shard_generations (run_old run) key)"
          using handed[unfolded link_handed_copy_def, rule_format, OF at, of key] by simp
        have cases: "repository_shard_generations (system_sip sys') key = repository_shard_generations (system_sip sys) key
                     \<or> (\<exists>snapshot_id sip_after.
                           sip_step
                               (system_sip sys)
                               (Some (Receive_finalize_response (Finalize_failed snapshot_id)))
                               sip_after
                           \<and> system_sip sys' = sip_after)" using no_report by blast
        obtain index shard where key_def: "key = (index, shard)" by (cases key)
        show "generation_extends
                  (system_store (system_common sys'))
                  key
                  (delete_done_shard_generations member_data key)
                  (repository_shard_generations (system_sip sys') key)
              \<and> unheld_generation
                    (system_sip sys')
                    key
                    (delete_done_shard_generations member_data key)"
        proof (cases "delete_done_shard_generations member_data key = New_shard_generation")
          case True
          then show ?thesis
            by (simp add: generation_extends_def generation_entries_def unheld_generation_def common)
        next
          case False
          show ?thesis
          proof (cases "index_snapshots (run_old run) index - run_targets run = {}")
            case True
            with position key_def False show ?thesis
              by (simp add: delete_done_shard_generations_def remove_snapshots_def)
          next
            case no_drop: False
            show ?thesis
            proof (cases "rewrite_updates rewrite_map key")
              case None
              with position no_drop key_def have gen_eq: "delete_done_shard_generations member_data key
                                                          = delete_done_shard_generations (run_old run) key"
                by (simp add: delete_done_shard_generations_def remove_snapshots_def)
              from differs' gen_eq have differs_old: "repository_shard_generations (system_sip sys') key
                                                        \<noteq> delete_done_shard_generations (run_old run) key" by simp
              from copy_relation_step[OF guarantee chain held_ok chosen step data_used_generation[OF old_used, of key]
                  hand_old cases differs_old]
              show ?thesis using gen_eq common by simp
            next
              case (Some update)
              show ?thesis
              proof (cases update)
                case Deleted_shard_generation
                with position no_drop key_def Some False
                show ?thesis
                  by (simp add: delete_done_shard_generations_def remove_snapshots_def)
              next
                case (Updated_shard_generation uuid)
                with Some have updates: "rewrite_updates rewrite_map key = Some (Updated_shard_generation uuid)" by simp
                from updates obtain retained_files blobs where entry: "rewrite_map key
                       = Some (Shard_rewritten (Updated_shard_generation uuid) retained_files blobs)"
                  by (cases "rewrite_map key") (auto simp: rewrite_updates_def split: shard_progress.splits)
                from position no_drop key_def updates
                have gen_eq: "delete_done_shard_generations member_data key
                                                                    = Shard_generation uuid"
                  by (simp add: delete_done_shard_generations_def remove_snapshots_def)
                from old_present[of key] have old_present_key:
                  "generation_entries
                       (system_store (system_common sys))
                       key
                       (delete_done_shard_generations (run_old run) key) \<noteq> None" .
                from retained[unfolded link_delete_retained_def, rule_format, OF pos entry]
                have old_used_key: "delete_done_shard_generations (run_old run) key \<in> used_generations sys"
                  and subset: "\<forall>listing. generation_entries
                                             (system_store (system_common sys))
                                             key
                                             (delete_done_shard_generations (run_old run) key)
                                         =
                                          Some listing
                                  \<longrightarrow> retained_files \<subseteq>\<^sub>m listing"
                  and new_part: "\<forall>uuid'. Updated_shard_generation uuid = Updated_shard_generation uuid'
                                    \<longrightarrow> Shard_generation uuid' \<in> used_generations sys
                                      \<and> (\<forall>listing. generation_entries
                                                       (system_store (system_common sys))
                                                       key
                                                       (Shard_generation uuid')
                                                   =
                                                    Some listing
                                                      \<longrightarrow> listing = retained_files)"
                  by blast+
                from new_part have new_used: "Shard_generation uuid \<in> used_generations sys"
                  and new_listing: "\<forall>listing. generation_entries
                                                  (system_store (system_common sys))
                                                  key
                                                  (Shard_generation uuid)
                                              =
                                               Some listing
                                                      \<longrightarrow> listing = retained_files" by blast+
                have pos_disj: "system_delete sys = Some (Rewrite_shards run rewrite_map)
                                \<or> (\<exists>new_data. system_delete sys
                                       = Some (Delete_Snapshots_Contract.Await_publication
                                                   run
                                                   rewrite_map
                                                   new_data))" using pos by blast
                from unheld[unfolded link_delete_unheld_def, rule_format, OF pos_disj entry]
                have u0: "\<not> shard_held (system_sip sys) key (Shard_generation uuid)" .
                have u: "unheld_generation (system_sip sys) key (Shard_generation uuid)"
                  using u0 by (simp add: unheld_generation_def)
                from differs' gen_eq have d: "repository_shard_generations (system_sip sys') key \<noteq> Shard_generation uuid"
                  by simp
                from unheld_generation_step[OF guarantee step u disjI2[OF new_used] d] gen_eq
                have unheld': "unheld_generation
                                   (system_sip sys')
                                   key
                                   (delete_done_shard_generations member_data key)"
                  by simp
                have extends: "generation_extends
                                   (system_store (system_common sys'))
                                   key
                                   (delete_done_shard_generations member_data key)
                                   (repository_shard_generations (system_sip sys') key)"
                  unfolding generation_extends_def
                proof (intro allI impI)
                  fix listing_new listing_copy
                  assume ln: "generation_entries
                                  (system_store (system_common sys'))
                                  key
                                  (delete_done_shard_generations member_data key)
                              =
                               Some listing_new"
                    and lc: "generation_entries
                                 (system_store (system_common sys'))
                                 key
                                 (repository_shard_generations (system_sip sys') key)
                             =
                              Some listing_copy"
                  from ln gen_eq common new_listing
                  have lnr: "listing_new = retained_files" by simp
                  from old_present_key obtain listing_old where lo: "generation_entries
                                                                         (system_store (system_common sys))
                                                                         key
                                                                         (delete_done_shard_generations (run_old run) key)
                                                                     =
                                                                      Some listing_old" by blast
                  from subset lo have ret_old: "retained_files \<subseteq>\<^sub>m listing_old" by blast
                  have old_copy: "listing_old \<subseteq>\<^sub>m listing_copy"
                  proof (cases "repository_shard_generations (system_sip sys) key
                                  = delete_done_shard_generations (run_old run) key")
                    case True
                    with lc lo common copy_same have "listing_copy = listing_old" by simp
                    then show ?thesis by (simp add: map_le_def)
                  next
                    case False
                    from hand_old False have "generation_extends
                                                  (system_store (system_common sys))
                                                  key
                                                  (delete_done_shard_generations (run_old run) key)
                                                  (repository_shard_generations (system_sip sys) key)"
                      by simp
                    with lo lc common copy_same show ?thesis by (simp add: generation_extends_def)
                  qed
                  from map_le_trans[OF ret_old old_copy] lnr
                  show "listing_new \<subseteq>\<^sub>m listing_copy" by simp
                qed
                from extends unheld' show ?thesis by blast
              qed
            qed
          qed
        qed
      qed
    qed
  qed
qed

lemma link_unresolved_step:
  assumes reachable: "system_reachable sys" and guarantee: "system_guarantee sys" and live: "live_set sys"
    and base': "live_set_base sys'"
    and rg': "root_guarantee (system_root sys') (root_view (system_common sys'))"
    and fg': "finalizer_guarantee (system_finalize sys') (finalize_view (system_common sys'))"
    and step: "system_step participants sys sys'"
  shows "link_unresolved sys'"
proof -
  from live have chain_ok: "link_held_ok sys" and unresolved: "link_unresolved sys"
    by (simp_all add: live_set_def live_set_held_def)
  from live have links: "snapshot_links sys"
    and old: "link_old_data sys" and restores: "link_restores sys" and targets: "link_delete_targets sys"
    and old_rows: "link_restore_rows sys" and finalize_data: "link_finalize_data sys"
    and chosen: "link_generations_chosen sys" and fresh: "link_rewrites_fresh sys"
    and unused: "link_cleanup_unused sys" and clinks: "container_links sys"
    by (simp_all add: live_set_def live_set_held_def live_set_base_def)
  from clinks have register: "link_register_safe sys" and root_data: "link_root_data sys"
    by (simp_all add: container_links_def)
  from links have slots: "link_finalize_slot sys" "link_delete_slot sys" by (simp_all add: snapshot_links_def)
  from unresolved have roots: "link_unresolved_roots sys" and rows: "link_unresolved_rows sys"
    and cleanup: "link_unresolved_cleanup sys" and shape: "link_unresolved_shape sys"
    and retained: "link_delete_retained sys" and unheld: "link_delete_unheld sys"
    by (simp_all add: link_unresolved_def)
  note roots' = link_unresolved_roots_step[OF guarantee roots root_data slots old rg' step]
  note rows' = link_unresolved_rows_step[OF guarantee roots restores targets rows old_rows rg' step]
  note cleanup' = link_unresolved_cleanup_step[OF guarantee roots cleanup fresh unused register rg' step]
  note shape' = link_unresolved_shape_step[OF guarantee roots shape finalize_data rg' step]
  note copy' = link_unresolved_copy_step[OF reachable guarantee live step]
  note retained' = link_delete_retained_step[OF guarantee chosen retained step]
  note unheld' = link_delete_unheld_step[OF guarantee chosen retained chain_ok unheld step]
  from roots' rows' cleanup' shape' copy' retained' unheld'
  show ?thesis by (simp add: link_unresolved_def)
qed

end
