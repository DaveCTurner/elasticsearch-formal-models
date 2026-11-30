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
                     \<Longrightarrow> root_writing_operation (root_operation (system_root sys'))"
  shows "unresolved_blobs_adoptable sys'"
  unfolding unresolved_blobs_adoptable_def
proof (intro allI impI)
  fix root_generation repository_data
  assume gt: "generation (system_metadata (system_common sys')) < root_generation"
    and at': "repository_data_at (system_store (system_common sys')) root_generation = Some repository_data"
  from rg' have ordered: "empty_repo_gen \<le> generation (system_metadata (system_common sys'))"
    by (auto simp: root_guarantee_def generations_ordered_def root_view_def)
  with gt have not_empty: "root_generation \<noteq> empty_repo_gen" by simp
  from at' not_empty have blob': "system_store (system_common sys') (Index_generation_blob root_generation)
                                    = Some (Repository_data_blob repository_data)"
    by (auto simp: repository_data_at_def split: option.splits blob_content.splits)
  have kept: "\<And>data. register_data sys = Some data \<Longrightarrow> register_data sys' = Some data"
    using register_data_kept[OF guarantee rg' step gen_same] .
  show "adoptable_data sys' repository_data
        \<or> (root_writing_operation (root_operation (system_root sys'))
           \<and> awaiting_data sys' repository_data)"
  proof (cases "system_store (system_common sys) (Index_generation_blob root_generation)")
    case None
    from system_step_store(2)[OF guarantee step, rule_format, OF None] blob'
    have "Root_component \<in> participants" by (auto simp: new_blob_written_def)
    from system_step_root_blob_written[OF guarantee step None blob']
    show ?thesis
    proof
      assume "\<exists>operation data. root_operation (system_root sys) = Some operation
                               \<and> root_write_data operation = Some data
                               \<and> Repository_data_blob repository_data = Repository_data_blob data"
      then obtain operation data where op: "root_operation (system_root sys) = Some operation"
        and written: "root_write_data operation = Some data" and eq: "repository_data = data" by auto
      from root_data[unfolded link_root_data_def, rule_format, OF op written]
      have "awaiting_data sys repository_data" using eq by (auto simp: awaiting_data_def)
      from await_stays[OF this] new_blob[OF None _ op written] blob'
      show ?thesis by simp
    next
      assume "\<exists>data. Repository_data_blob repository_data = Repository_data_blob data
                     \<and> repository_data_at (system_store (system_common sys))
                          (generation (system_metadata (system_common sys))) = Some data"
      then have "register_data sys = Some repository_data" by (auto simp: register_data_def)
      from kept[OF this] show ?thesis by (simp add: adoptable_data_def)
    qed
  next
    case (Some content)
    have ne: "system_store (system_common sys) (Index_generation_blob root_generation) \<noteq> None"
      using Some by simp
    from system_step_store(1)[OF guarantee step, rule_format, OF ne] blob'
    have same: "system_store (system_common sys) (Index_generation_blob root_generation)
                  = Some (Repository_data_blob repository_data)" by auto
    from gt gen_same have gt0: "generation (system_metadata (system_common sys)) < root_generation" by simp
    from same not_empty have at0: "repository_data_at (system_store (system_common sys)) root_generation
                                     = Some repository_data" by (simp add: repository_data_at_def)
    from blobs[unfolded unresolved_blobs_adoptable_def, rule_format, OF gt0 at0]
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
    root_answer_publish_failed_def root_resolve_adopt_def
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
           \<Longrightarrow> root_writing_operation (root_operation (system_root sys'))"
  proof -
    fix root_generation operation data
    assume "system_store (system_common sys) (Index_generation_blob root_generation) = None"
      and "system_store (system_common sys') (Index_generation_blob root_generation) \<noteq> None"
      and "root_operation (system_root sys) = Some operation" and "root_write_data operation = Some data"
    from root_fault_step_new_blob_writing[OF fstep _ _ this(3,4) rg2] this(1,2) eq
    show "root_writing_operation (root_operation (system_root sys'))"
      by (simp add: root_inject_def root_view_def)
  qed
qed


lemma r3_vacuous:
  assumes rg': "root_guarantee (system_root sys') (root_view (system_common sys'))"
    and "pending_generation (system_metadata (system_common sys'))
         \<le> generation (system_metadata (system_common sys'))"
  shows "unresolved_blobs_adoptable sys'"
  unfolding unresolved_blobs_adoptable_def
proof (intro allI impI)
  fix root_generation repository_data
  assume gt: "generation (system_metadata (system_common sys')) < root_generation"
    and at': "repository_data_at (system_store (system_common sys')) root_generation = Some repository_data"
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

lemma r3_answer:
  assumes blobs: "unresolved_blobs_adoptable sys"
    and slots: "link_finalize_slot sys" "link_delete_slot sys"
    and rg': "root_guarantee (system_root sys') (root_view (system_common sys'))"
    and common: "system_common sys' = system_common sys"
    and only: "\<And>repository_data. awaiting_data sys repository_data \<Longrightarrow> repository_data = new_data"
    and set': "system_unresolved sys' = (if generation (system_metadata (system_common sys))
                                          < pending_generation (system_metadata (system_common sys))
                                       then insert new_data (system_unresolved sys)
                                       else system_unresolved sys)"
  shows "unresolved_blobs_adoptable sys'"
proof (cases "generation (system_metadata (system_common sys))
              < pending_generation (system_metadata (system_common sys))")
  case False
  with common show ?thesis by (intro r3_vacuous[OF rg']) simp
next
  case True
  show ?thesis unfolding unresolved_blobs_adoptable_def
  proof (intro allI impI)
    fix root_generation repository_data
    assume gt: "generation (system_metadata (system_common sys')) < root_generation"
      and at': "repository_data_at (system_store (system_common sys')) root_generation = Some repository_data"
    from gt at' common have "generation (system_metadata (system_common sys)) < root_generation"
      and "repository_data_at (system_store (system_common sys)) root_generation = Some repository_data" by simp_all
    from blobs[unfolded unresolved_blobs_adoptable_def, rule_format, OF this]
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
    and fstep: "root_fault_step
                    (system_root sys)
                    (root_view (system_common sys))
                    (Some (Root_resolved candidate repository_data))
                    root_after
                    shared_after"
    and eq: "system_common sys' = root_inject shared_after (system_common sys)"
  shows "unresolved_blobs_adoptable sys'"
  unfolding unresolved_blobs_adoptable_def
proof (intro allI impI)
  fix root_generation data
  assume gt: "generation (system_metadata (system_common sys')) < root_generation"
    and at': "repository_data_at (system_store (system_common sys')) root_generation = Some data"
  from root_resolve_adopt_data[OF rfg root_fault_step_resolved[OF fstep]] eq
  have gen': "generation (system_metadata (system_common sys')) = candidate"
    and store: "system_store (system_common sys') = system_store (system_common sys)"
    by (simp_all add: root_inject_def root_view_def)
  from root_fault_step_resolved[OF fstep] obtain latest metadata' where
    op: "root_operation (system_root sys) = Some (Resolve_adopt latest candidate repository_data)"
    unfolding root_resolve_adopt_def by blast
  from rfg op have "root_resolution_ok
                        (system_store (system_common sys))
                        (system_metadata (system_common sys))
                        (Resolve_adopt latest candidate repository_data)"
    by (auto simp: root_fault_guarantee_def root_view_def)
  then have none: "\<forall>root_generation. candidate < root_generation
          \<longrightarrow> system_store (system_common sys) (Index_generation_blob root_generation) = None"
    by simp
  from rfg have ordered: "empty_repo_gen \<le> generation (system_metadata (system_common sys))"
    by (auto simp: root_fault_guarantee_def root_guarantee_def generations_ordered_def root_view_def)
  from root_resolve_adopt_data[OF rfg root_fault_step_resolved[OF fstep]]
  have "generation (root_metadata (root_view (system_common sys))) \<le> candidate"
    by simp
  with ordered gt gen' have gt': "candidate < root_generation" and ne: "root_generation \<noteq> empty_repo_gen"
    by (simp_all add: root_view_def)
  from none[rule_format, OF gt'] ne at' store
  show "adoptable_data sys' data
        \<or> (root_writing_operation (root_operation (system_root sys'))
           \<and> awaiting_data sys' data)"
    by (auto simp: repository_data_at_def split: if_splits option.splits)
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
               \<Longrightarrow> root_writing_operation (root_operation (system_root sys'))"
      proof -
        fix root_generation operation data
        assume "system_store (system_common sys) (Index_generation_blob root_generation) = None"
          and "system_store (system_common sys') (Index_generation_blob root_generation) \<noteq> None"
        from system_step_store(2)[OF guarantee step, rule_format, OF this] False
        show "root_writing_operation (root_operation (system_root sys'))"
          by (simp add: new_blob_written_def)
      qed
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
               \<Longrightarrow> root_writing_operation (root_operation (system_root sys'))"
          using root_request_finalize(4) by simp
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
               \<Longrightarrow> root_writing_operation (root_operation (system_root sys'))"
          using root_request_delete(4) by simp
      qed
    next
      case (root_publish_finalize new_generation root_after shared_after snapshot_id expected existing new_data
          finalize_after sip_after)
      from root_published_pending[OF root_publish_finalize(2) rg] root_publish_finalize(6)
      show ?thesis by (intro r3_vacuous[OF rg']) (simp add: root_inject_def root_view_def)
    next
      case (root_publish_delete new_generation root_after shared_after run rewrite_map new_data delete_after sip_after)
      from root_published_pending[OF root_publish_delete(2) rg] root_publish_delete(6)
      show ?thesis by (intro r3_vacuous[OF rg']) (simp add: root_inject_def root_view_def)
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
      show ?thesis by (rule r3_answer[OF blobs slots rg' common only set'])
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
      show ?thesis by (rule r3_answer[OF blobs slots rg' common only set'])
    next
      case (root_resolve_adopt candidate repository_data root_after shared_after sip_after)
      show ?thesis
        by (rule r3_adopt[OF rfg root_resolve_adopt(2)]) (use root_resolve_adopt in simp)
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
    root_answer_publish_failed_def root_resolve_adopt_def root_failing_operation_def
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
                    \<and> root_quiet_operation (root_operation (system_root sys')))" .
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
  While the set of unresolved data is nonempty no write is in flight: the root is quiet, so no step
  publishes, answers a failure or moves the safe generation, and the set stays as it is (the next
  step that changes it is the adoption).
\<close>

lemma frozen_step:
  assumes guarantee: "system_guarantee sys" and roots: "link_unresolved_roots sys"
    and before: "system_unresolved sys \<noteq> {}" and after: "system_unresolved sys' \<noteq> {}"
    and step: "system_step participants sys sys'"
  shows "system_unresolved sys' = system_unresolved sys
         \<and> generation (system_metadata (system_common sys')) = generation (system_metadata (system_common sys))"
proof -
  from roots before have quiet: "root_quiet_operation (root_operation (system_root sys))"
    by (simp add: link_unresolved_roots_def)
  have set_same: "system_unresolved sys' = system_unresolved sys"
    using step after
    by (cases rule: system_step.cases)
       (use quiet in \<open>auto dest: root_fault_step_answer_failed simp: root_quiet_operation_def\<close>)
  from system_step_register_cases[OF guarantee step]
  show ?thesis
  proof (elim disjE conjE)
    assume "generation (system_metadata (system_common sys')) = generation (system_metadata (system_common sys))"
    with set_same show ?thesis by simp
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
    from root_published_commit[OF this] quiet show ?thesis by (auto simp: root_quiet_operation_def)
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
    from root_published_commit[OF this] quiet show ?thesis by (auto simp: root_quiet_operation_def)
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
                 system_unresolved := {},
                 system_common     := root_inject shared_after (system_common sys)
               \<rparr>"
    with after show ?thesis by auto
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
  proof (cases "system_unresolved sys = {}")
    case False
    from frozen_step[OF guarantee roots False _ step] member'
    have
      same: "system_unresolved sys' = system_unresolved sys"
      and gen: "generation (system_metadata (system_common sys')) = generation (system_metadata (system_common sys))"
      by auto
    from register_data_exists[OF guarantee] obtain data0 where reg0: "register_data sys = Some data0" by blast
    from register_data_kept[OF guarantee rg' step gen reg0] reg'
    have "old = data0" by simp
    from shape[unfolded link_unresolved_shape_def, rule_format, of repository_data old] member' same reg0 \<open>old = data0\<close>
    show ?thesis by simp
  next
    case True
    from roots have quiet: "system_unresolved sys \<noteq> {} \<longrightarrow> root_quiet_operation (root_operation (system_root sys))"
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
    qed auto
  qed
qed

text \<open>
  The data of a failed write is new in a step only at one of the two joints that answer a failed
  publication (the set is empty before): it is then the data the position was waiting to publish,
  and the position afterwards is gone. While the set is nonempty the root is quiet, so a position that
  is emitting its cleanup list was emitting it before.
\<close>
lemma new_member_cases:
  assumes empty: "system_unresolved sys = {}" and member: "member_data \<in> system_unresolved sys'"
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
  using step member empty
proof (cases rule: system_step.cases)
  case (root_fail_answer_finalize root_after snapshot_id expected existing new_data finalize_after sip_after)
  from root_fault_step_answer_failed[OF root_fail_answer_finalize(2)]
  have
    op: "root_operation (system_root sys) = Some Fail_publish" by simp
  from root_fail_answer_finalize(6) member empty have lt: "generation (system_metadata (system_common sys))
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
  from root_fail_answer_delete(6) member empty have lt: "generation (system_metadata (system_common sys))
        < pending_generation (system_metadata (system_common sys))" and eq: "member_data = new_data"
    by (auto split: if_splits)
  from delete_fault_step_publish_failed[OF root_fail_answer_delete(4)]
  have "delete_after = None" by simp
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
    from frozen_step[OF guarantee roots False _ step] member'
    have
      same: "system_unresolved sys' = system_unresolved sys"
      and gen: "generation (system_metadata (system_common sys')) = generation (system_metadata (system_common sys))"
      by auto
    from register_data_exists[OF guarantee] obtain data0 where reg0: "register_data sys = Some data0" by blast
    from register_data_kept[OF guarantee rg' step gen reg0]
    have reg': "register_data sys' = Some data0" .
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
  assumes step: "system_step participants sys sys'" and quiet: "root_quiet_operation (root_operation (system_root sys))"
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
  show ?thesis by (auto simp: root_quiet_operation_def)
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
    and new: "system_finalize sys' = Some (Emit_cleanup_list
                                               snapshot_id
                                               expected
                                               existing
                                               new_data
                                               published
                                               cleanup_list)"
    and listed: "Shard_generation_blob index shard uuid \<in> cleanup_list"
  show "shard_generations member_data index shard \<noteq> Some (Shard_generation uuid)"
  proof (cases "system_unresolved sys = {}")
    case False
    from frozen_step[OF guarantee roots False _ step] member'
    have
      same: "system_unresolved sys' = system_unresolved sys" by auto
    from roots False have quiet: "root_quiet_operation (root_operation (system_root sys))"
      by (simp add: link_unresolved_roots_def)
    from emit_stays_quiet[OF step quiet new] have old: "system_finalize sys = Some (Emit_cleanup_list
                                                                                        snapshot_id
                                                                                        expected
                                                                                        existing
                                                                                        new_data
                                                                                        published
                                                                                        cleanup_list)" .
    from cleanup[unfolded link_unresolved_cleanup_def, rule_format, of member_data] member' same old listed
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

lemma link_unresolved_step:
  assumes "system_reachable sys" and "system_guarantee sys" and "live_set sys"
    and "live_set_base sys'"
    and "root_guarantee (system_root sys') (root_view (system_common sys'))"
    and "finalizer_guarantee (system_finalize sys') (finalize_view (system_common sys'))"
    and "system_step participants sys sys'"
  shows "link_unresolved sys'"
  oops

end
