theory System_Unresolved_Answers
  imports System_Unresolved_Frame
begin

section \<open>The answers to a failed write\<close>

text \<open>
  The answers to a failed write and the adoption of a root blob keep the clauses about the data of the unresolved writes: the generation (r3_*) and the clauses about the requests and the awaiting steps (r4_*).
\<close>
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


lemma r3_takeover:
  assumes guarantee: "system_guarantee sys" and blobs: "unresolved_blobs_adoptable sys"
    and root_data: "link_root_data sys"
    and takeover: "system_takeover sys sys'"
  shows "unresolved_blobs_adoptable sys'"
proof -
  from guarantee have rfg: "root_fault_guarantee (system_root sys) (root_view (system_common sys))"
    by (simp add: system_guarantee_def root_fault_guarantee_iff)
  then have rg: "root_guarantee (system_root sys) (root_view (system_common sys))"
    by (simp add: root_fault_guarantee_def)
  from rfg have below: "inflight_roots_below (system_root sys) (root_view (system_common sys))"
    by (auto simp: root_fault_guarantee_def root_fault_clauses_def root_inflight_ok_def)
  from takeover have same_common: "system_common sys' = system_common sys"
    and root': "system_root sys' = (system_root sys)\<lparr>
      root_operation := None,
      root_inflight  := root_inflight (system_root sys) \<union> takeover_inflight (system_root sys)
    \<rparr>"
    and unresolved': "system_unresolved sys' = (if generation (system_metadata (system_common sys))
                                   < pending_generation (system_metadata (system_common sys))
                                then system_unresolved sys \<union> takeover_failed_data sys
                                else system_unresolved sys)"
    and register': "register_data sys' = register_data sys"
    by (simp_all add: register_data_def)
  have failed_of: "\<And>data. root_writing_operation (root_operation (system_root sys))
      \<Longrightarrow> awaiting_data sys data \<Longrightarrow> data \<in> takeover_failed_data sys"
  proof -
    fix data
    assume "root_writing_operation (root_operation (system_root sys))" "awaiting_data sys data"
    then obtain root_op where op: "root_operation (system_root sys) = Some root_op"
      and writes: "root_writing_write root_op" by (auto simp: root_writing_operation_def split: option.splits)
    from \<open>awaiting_data sys data\<close> have awaited: "(\<exists>snapshot_id expected existing.
        system_finalize sys = Some (Finalizer_Contract.Await_publication
                                        snapshot_id
                                        expected
                                        existing
                                        data))
                                                 \<or> (\<exists>run rewrite_map. system_delete sys = Some (Delete_Snapshots_Contract.Await_publication
                                                                                                    run
                                                                                                    rewrite_map
                                                                                                    data))"
      by (simp add: awaiting_data_def)
    from writes op have "data \<in> (case root_operation (system_root sys) of
          None \<Rightarrow> {}
        | Some Fail_publish \<Rightarrow> UNIV
        | Some (Mark_root_corrupted corrupted) \<Rightarrow> UNIV
        | Some operation \<Rightarrow> if root_write_in_progress operation then UNIV else {})"
      by (cases root_op) simp_all
    with awaited show "data \<in> takeover_failed_data sys" by (auto simp: takeover_failed_data_def)
  qed
  have flight_failed: "\<And>root_generation data. (root_generation, data) \<in> takeover_inflight (system_root sys)
      \<Longrightarrow> data \<in> takeover_failed_data sys"
  proof -
    fix root_generation data
    assume member: "(root_generation, data) \<in> takeover_inflight (system_root sys)"
    then obtain root_op expected where op: "root_operation (system_root sys) = Some root_op"
      and shape: "root_op = Write_root_blob data expected root_generation
                  \<or> root_op = Commit_root data expected root_generation"
      by (auto simp: takeover_inflight_def split: option.splits root_write.splits)
    from shape have written: "root_write_data root_op = Some data" by auto
    from root_data[unfolded link_root_data_def, rule_format, OF op written]
    have "awaiting_data sys data" by (auto simp: awaiting_data_def)
    moreover from shape have "root_writing_operation (root_operation (system_root sys))"
      using op by (auto simp: root_writing_operation_def)
    ultimately show "data \<in> takeover_failed_data sys" using failed_of by blast
  qed
  show ?thesis
    unfolding unresolved_blobs_adoptable_def
  proof (intro allI impI)
    fix root_generation repository_data
    assume gt: "generation (system_metadata (system_common sys')) < root_generation"
      and present: "repository_data_at (system_store (system_common sys')) root_generation = Some repository_data
                    \<or> (root_generation, repository_data) \<in> root_inflight (system_root sys')"
    from gt same_common have gt_old: "generation (system_metadata (system_common sys)) < root_generation" by simp
    from rg have ordered: "generations_ordered (root_metadata (root_view (system_common sys)))"
      and not_above: "roots_not_above_pending (system_root sys) (root_view (system_common sys))"
      by (simp_all add: root_guarantee_def)
    from ordered have ordered_metadata: "generation (system_metadata (system_common sys))
        \<le> pending_generation (system_metadata (system_common sys))"
      by (simp add: generations_ordered_def root_view_def)
    show "adoptable_data sys' repository_data
          \<or> (root_writing_operation (root_operation (system_root sys'))
             \<and> awaiting_data sys' repository_data)"
    proof (cases "generation (system_metadata (system_common sys))
                  < pending_generation (system_metadata (system_common sys))")
      case True
      with unresolved' have set': "system_unresolved sys' = system_unresolved sys \<union> takeover_failed_data sys"
        by simp
      have old_or_new: "repository_data_at (system_store (system_common sys)) root_generation = Some repository_data
                        \<or> (root_generation, repository_data) \<in> root_inflight (system_root sys)
                        \<or> (root_generation, repository_data) \<in> takeover_inflight (system_root sys)"
        using present same_common root' by auto
      show ?thesis
      proof (cases "(root_generation, repository_data) \<in> takeover_inflight (system_root sys)")
        case True
        from flight_failed[OF True] set' show ?thesis by (simp add: adoptable_data_def)
      next
        case False
        with old_or_new have old: "repository_data_at (system_store (system_common sys)) root_generation = Some repository_data
                                   \<or> (root_generation, repository_data) \<in> root_inflight (system_root sys)" by blast
        from blobs[unfolded unresolved_blobs_adoptable_def, rule_format, OF gt_old old]
        show ?thesis
        proof
          assume "adoptable_data sys repository_data"
          with set' register' show ?thesis by (auto simp: adoptable_data_def)
        next
          assume writing: "root_writing_operation (root_operation (system_root sys))
                           \<and> awaiting_data sys repository_data"
          from failed_of[OF conjunct1[OF writing] conjunct2[OF writing]] set'
          show ?thesis by (simp add: adoptable_data_def)
        qed
      qed
    next
      case False
      with ordered_metadata have "pending_generation (system_metadata (system_common sys))
          \<le> generation (system_metadata (system_common sys))" by simp
      from present show ?thesis
      proof
        assume "repository_data_at (system_store (system_common sys')) root_generation = Some repository_data"
        from rfg have empty_ordered: "empty_repo_gen \<le> generation (system_metadata (system_common sys))"
          by (auto simp: root_fault_guarantee_def root_guarantee_def generations_ordered_def root_view_def)
        from gt_old empty_ordered have not_empty: "root_generation \<noteq> empty_repo_gen" by simp
        with \<open>repository_data_at (system_store (system_common sys')) root_generation = Some repository_data\<close>
        have "system_store (system_common sys) (Index_generation_blob root_generation) \<noteq> None"
          by (auto simp: repository_data_at_def same_common split: option.splits blob_content.splits)
        with not_above gt_old False ordered_metadata
        show ?thesis
          by (auto simp: roots_not_above_pending_def root_view_def)
      next
        assume "(root_generation, repository_data) \<in> root_inflight (system_root sys')"
        then have "(root_generation, repository_data) \<in> root_inflight (system_root sys)
                   \<or> (root_generation, repository_data) \<in> takeover_inflight (system_root sys)" using root' by simp
        then have "root_generation \<le> pending_generation (system_metadata (system_common sys))"
        proof
          assume "(root_generation, repository_data) \<in> root_inflight (system_root sys)"
          with below show ?thesis by (auto simp: inflight_roots_below_def root_view_def)
        next
          assume "(root_generation, repository_data) \<in> takeover_inflight (system_root sys)"
          from takeover_inflight_ok[OF rfg this] show ?thesis by (simp add: root_view_def)
        qed
        with False gt_old ordered_metadata show ?thesis by simp
      qed
    qed
  qed
qed

text \<open>
  The twin of a restart: the takeover of the same state has the same store, register, root, finalize,
  delete and unresolved data. A statement that reads only those carries over from the takeover to the
  restart.
\<close>

lemma restart_twin:
  assumes "restarted sys sys'"
  obtains sys'' where "system_takeover sys sys''"
    and "system_root sys'' = system_root sys'" and "system_finalize sys'' = system_finalize sys'"
    and "system_delete sys'' = system_delete sys'" and "system_unresolved sys'' = system_unresolved sys'"
    and "system_orphans sys'' = system_orphans sys'"
    and "system_store (system_common sys'') = system_store (system_common sys')"
    and "system_metadata (system_common sys'') = system_metadata (system_common sys')"
proof -
  from assms have rs: "system_restart sys sys'" by (simp add: restarted_def)
  let ?twin = "sys\<lparr>
    system_sip        := (system_sip sys)\<lparr>write_task := Write_idle\<rparr>,
    system_root       := (system_root sys)\<lparr>
      root_operation := None,
      root_inflight  := root_inflight (system_root sys) \<union> takeover_inflight (system_root sys)
    \<rparr>,
    system_finalize   := None,
    system_delete     := None,
    system_orphans    := system_orphans sys
                         \<union> takeover_orphans
                               (system_finalize sys)
                               (system_delete sys)
                               (system_store (system_common sys)),
    system_unresolved := (if generation (system_metadata (system_common sys))
                          < pending_generation (system_metadata (system_common sys))
                       then system_unresolved sys \<union> takeover_failed_data sys
                       else system_unresolved sys)
  \<rparr>"
  have "system_takeover sys ?twin" by simp
  moreover from rs have "system_root ?twin = system_root sys'" "system_finalize ?twin = system_finalize sys'"
    "system_delete ?twin = system_delete sys'" "system_unresolved ?twin = system_unresolved sys'"
    "system_orphans ?twin = system_orphans sys'"
    "system_store (system_common ?twin) = system_store (system_common sys')"
    "system_metadata (system_common ?twin) = system_metadata (system_common sys')"
    by auto
  ultimately show ?thesis using that by blast
qed

lemma r3_restart:
  assumes guarantee: "system_guarantee sys" and blobs: "unresolved_blobs_adoptable sys"
    and root_data: "link_root_data sys" and rs: "restarted sys sys'"
  shows "unresolved_blobs_adoptable sys'"
proof -
  from restart_twin[OF rs] obtain twin where take: "system_takeover sys twin"
    and root: "system_root twin = system_root sys'" and fin: "system_finalize twin = system_finalize sys'"
    and del: "system_delete twin = system_delete sys'" and unres: "system_unresolved twin = system_unresolved sys'"
    and store: "system_store (system_common twin) = system_store (system_common sys')"
    and meta: "system_metadata (system_common twin) = system_metadata (system_common sys')" by blast
  from r3_takeover[OF guarantee blobs root_data take]
  show ?thesis
    unfolding unresolved_blobs_adoptable_def adoptable_data_def awaiting_data_def register_data_def
    using root fin del unres store meta by simp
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
    next
      case master_takeover
      from r3_takeover[OF guarantee blobs root_data master_takeover(2)]
      show ?thesis .
      next
      case full_cluster_restart
      from r3_restart[OF guarantee blobs root_data] full_cluster_restart
      show ?thesis by (simp add: restarted_def)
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
    qed (use True failing' in \<open>auto simp: root_failing_operation_def\<close>)
  qed
qed

end
