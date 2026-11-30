theory System_Unresolved_Frame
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

end
