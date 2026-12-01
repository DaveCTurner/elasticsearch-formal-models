theory Root_Protocol_Fault_Guarantees
  imports Root_Protocol_Fault_Resolution
begin

section \<open>The late landing of a write that was reported failed\<close>

text \<open>
  The late landing of a write that was reported failed, the guarantee under a step of the fault rules (RP-G4, RP-G7), the environment, and what the rules that touch the root protocol alone do to the store.
\<close>

text \<open>
  A landing creates a root blob that is absent. A root blob that is present is never replaced
  (create-if-absent), so what the positions of the resolution read at present roots stays, and the
  write in progress, which is for a generation above every write in flight, finds no root blob there.
\<close>

lemma data_at_landing:
  assumes "repository_store (Index_generation_blob landed) = None" and "empty_repo_gen < landed"
    and "repository_data_at repository_store root_generation \<noteq> None"
  shows "repository_data_at (repository_store(Index_generation_blob landed \<mapsto> content)) root_generation
         = repository_data_at repository_store root_generation"
proof (cases "root_generation = landed")
  case True
  with assms have False by (simp add: repository_data_at_def)
  then show ?thesis ..
next
  case False
  then show ?thesis by (simp add: repository_data_at_def)
qed

lemma root_write_ok_landing:
  assumes "root_write_ok repository_store metadata operation"
    and "repository_store (Index_generation_blob landed) = None"
    and "root_write_in_progress operation \<Longrightarrow> landed \<le> generation metadata"
    and "content \<noteq> Partial_blob_content"
  shows "root_write_ok (repository_store(Index_generation_blob landed \<mapsto> content)) metadata operation"
  using assms
  by (cases operation)
    (auto simp: roots_below_def references_present_root_write)

lemma root_resolution_ok_landing:
  assumes "root_resolution_ok repository_store metadata operation"
    and "repository_store (Index_generation_blob landed) = None" and "empty_repo_gen < landed"
  shows "root_resolution_ok
             (repository_store(Index_generation_blob landed \<mapsto> content))
             metadata
             operation"
proof (cases operation)
  case (Resolve_read latest)
  with assms show ?thesis
    by (auto simp: root_resolution_ok.simps data_at_landing[where repository_store=repository_store and landed=landed, OF assms(2) assms(3)])
next
  case (Resolve_adopt latest candidate repository_data)
  with assms show ?thesis
    by (auto simp: root_resolution_ok.simps data_at_landing[where repository_store=repository_store and landed=landed, OF assms(2) assms(3)])
next
  case (Resolve_copy latest repository_data)
  with assms show ?thesis
    by (auto simp: root_resolution_ok.simps data_at_landing[where repository_store=repository_store and landed=landed, OF assms(2) assms(3)])
qed (use assms in \<open>simp_all add: root_resolution_ok.simps\<close>)

lemma root_late_landing_guarantee:
  assumes "root_fault_guarantee local shared" and "root_late_landing local shared local' shared'"
  shows "root_fault_guarantee local' shared'"
proof -
  from assms(2) obtain landed repository_data where
    member: "(landed, repository_data) \<in> root_inflight local"
    and local': "local' = local\<lparr>
         root_written_data := (if root_store shared (Index_generation_blob landed) = None
                               then (root_written_data local)(landed \<mapsto> repository_data)
                               else root_written_data local)\<rparr>"
    and shared': "shared' = shared\<lparr>
         root_store := land_blob
                           True
                           (Index_generation_blob landed)
                           (Repository_data_blob repository_data)
                           (root_store shared)\<rparr>"
    by (auto simp: root_late_landing_def)
  from assms(1) have base: "root_guarantee local shared"
    and unresolved: "unresolved_intact (root_store shared) (root_metadata shared)"
    and written: "written_roots_present local shared"
    and resolution: "\<And>operation. root_operation local = Some operation
        \<Longrightarrow> root_resolution_ok (root_store shared) (root_metadata shared) operation"
    and infl: "root_inflight_ok local shared"
    by (auto simp: root_fault_guarantee_def)
  from infl have below: "landed \<le> pending_generation (root_metadata shared)"
    and nonempty: "empty_repo_gen < landed"
    and settled: "\<And>operation. root_operation local = Some operation \<Longrightarrow> root_write_in_progress operation
        \<Longrightarrow> landed \<le> generation (root_metadata shared)"
    and present_refs: "generation (root_metadata shared) < landed
        \<Longrightarrow> references_present (root_store shared) repository_data"
    using member by (auto simp: root_inflight_ok_def inflight_roots_below_def inflight_references_present_def)
  show ?thesis
  proof (cases "root_store shared (Index_generation_blob landed) = None")
    case False
    then have store: "root_store shared' = root_store shared"
      using shared' by (auto simp: land_blob_def write_blob_effect_def)
    have ops: "\<And>operation. root_operation local' = Some operation
        \<Longrightarrow> root_write_ok (root_store shared) (root_metadata shared) operation
          \<and> root_resolution_ok (root_store shared) (root_metadata shared) operation"
      using assms(1) local' by (auto simp: root_fault_guarantee_def root_guarantee_def)
    have settled': "\<And>operation root_generation repository_data'. root_operation local' = Some operation
        \<Longrightarrow> root_write_in_progress operation
        \<Longrightarrow> (root_generation, repository_data') \<in> root_inflight local'
        \<Longrightarrow> root_generation \<le> generation (root_metadata shared)"
      using infl local' by (auto simp: root_inflight_ok_def)
    show ?thesis
      by (rule fault_guarantee_position[OF assms(1) store _ _ _ _ ops _ settled'])
        (use False in \<open>auto simp: local' shared'\<close>)
  next
    case absent: True
    have store': "root_store shared' = (root_store shared)(Index_generation_blob landed
                                          \<mapsto> Repository_data_blob repository_data)"
      using shared' absent by (auto simp: land_blob_def write_blob_effect_def)
    from base have ordered: "generations_ordered (root_metadata shared)"
      and above: "roots_not_above_pending local shared"
      and written_data: "roots_are_written_data local shared"
      and intact: "root_safe_generation_intact shared"
      and twice: "\<not> root_index_blob_written_twice local"
      by (simp_all add: root_guarantee_def)
    have not_safe: "landed \<noteq> generation (root_metadata shared)"
    proof
      assume eq: "landed = generation (root_metadata shared)"
      from intact have "intact (root_store shared) (generation (root_metadata shared))"
        by (simp add: root_safe_generation_intact_def)
      from intact_root_present[OF this] eq nonempty absent
      show False by simp
    qed
    have guarantee: "root_guarantee local' shared'"
      unfolding root_guarantee_def
    proof (intro conjI allI impI)
      show "generations_ordered (root_metadata shared')" using ordered shared' by simp
      show "roots_not_above_pending local' shared'"
        using above below store' shared' local' by (auto simp: roots_not_above_pending_def split: if_splits)
      show "roots_are_written_data local' shared'"
        using written_data store' local' absent by (auto simp: roots_are_written_data_def split: if_splits)
      show "root_safe_generation_intact shared'"
        using intact_root_write[of "root_store shared" "generation (root_metadata shared)" landed
            "Repository_data_blob repository_data"] intact not_safe store' shared'
        by (simp add: root_safe_generation_intact_def)
      show "\<not> root_index_blob_written_twice local'" using twice local' by simp
      fix operation'
      assume operation': "root_operation local' = Some operation'"
      with local' have operation: "root_operation local = Some operation'" by simp
      from root_guarantee_operation[OF base operation]
      have "root_write_ok (root_store shared) (root_metadata shared) operation'" .
      from root_write_ok_landing[OF this absent settled[OF operation] _] store' shared'
      show "root_write_ok (root_store shared') (root_metadata shared') operation'" by simp
    qed
    have "unresolved_intact (root_store shared') (root_metadata shared')"
    proof (cases "generation (root_metadata shared) < landed")
      case True
      from unresolved_intact_root_write[OF unresolved absent present_refs[OF True] nonempty[THEN less_imp_neq, THEN not_sym]]
      show ?thesis using store' shared' by simp
    next
      case False
      show ?thesis
        unfolding unresolved_intact_def
      proof (intro allI impI)
        fix root_generation
        assume lower: "generation (root_metadata shared') < root_generation"
          and upper: "root_generation \<le> pending_generation (root_metadata shared')"
          and "root_store shared' (Index_generation_blob root_generation) \<noteq> None"
        with shared' False have other: "root_generation \<noteq> landed" by simp
        with store' shared' \<open>root_store shared' (Index_generation_blob root_generation) \<noteq> None\<close>
        have "root_store shared (Index_generation_blob root_generation) \<noteq> None" by simp
        with unresolved lower upper shared' have "intact (root_store shared) root_generation"
          by (simp add: unresolved_intact_def)
        from intact_root_write[OF this other, of "Repository_data_blob repository_data"] store'
        show "intact (root_store shared') root_generation" by simp
      qed
    qed
    moreover have "written_roots_present local' shared'"
      using written store' shared' local' absent
      by (auto simp: written_roots_present_def split: if_splits)
    moreover have "\<forall>operation'. root_operation local' = Some operation'
        \<longrightarrow> root_resolution_ok (root_store shared') (root_metadata shared') operation'"
    proof (intro allI impI)
      fix operation'
      assume "root_operation local' = Some operation'"
      with local' have operation: "root_operation local = Some operation'" by simp
      from root_resolution_ok_landing[where repository_store="root_store shared" and landed=landed,
          OF resolution[OF operation] absent nonempty, of "Repository_data_blob repository_data"]
      show "root_resolution_ok (root_store shared') (root_metadata shared') operation'"
        using store' shared' by simp
    qed
    moreover have "root_inflight_ok local' shared'"
    proof (rule root_inflight_ok_preserved[OF infl])
      show "root_metadata shared' = root_metadata shared" using shared' by simp
    next
      fix repository_data'
      assume "references_present (root_store shared) repository_data'"
      from references_present_root_write[OF this, of "Repository_data_blob repository_data" landed]
      show "references_present (root_store shared') repository_data'" using store' by simp
    next
      show "root_inflight local' = root_inflight local
            \<or> (\<exists>root_generation repository_data'.
                 root_inflight local' = insert (root_generation, repository_data') (root_inflight local)
                 \<and> root_generation \<le> pending_generation (root_metadata shared)
                 \<and> empty_repo_gen < root_generation
                 \<and> (generation (root_metadata shared) < root_generation
                     \<longrightarrow> references_present (root_store shared) repository_data'))"
        using local' by simp
    next
      fix operation root_generation repository_data'
      assume "root_operation local' = Some operation" "root_write_in_progress operation"
        "(root_generation, repository_data') \<in> root_inflight local'"
      then show "root_generation \<le> generation (root_metadata shared)"
        using infl local' by (auto simp: root_inflight_ok_def)
    qed
    ultimately show ?thesis using guarantee by (simp add: root_fault_guarantee_def)
  qed
qed

theorem root_fault_step_guarantee:
  assumes "root_fault_guarantee local shared" and "root_fault_step local shared event local' shared'"
  shows "root_fault_guarantee local' shared'"
  using assms(2) unfolding root_fault_step_def
proof (elim disjE conjE exE)
  assume "root_protocol_step local shared event local' shared'"
  then show ?thesis
    unfolding root_protocol_step_def
    by (elim disjE conjE exE)
      (auto intro: root_set_pending_generation_fault_guarantee[OF assms(1)]
        root_ensure_safe_generation_exists_fault_guarantee[OF assms(1)]
        root_mark_repo_corrupted_fault_guarantee[OF assms(1)]
        root_write_index_blob_fault_guarantee[OF assms(1)]
        root_start_write_index_gen_fault_guarantee[OF assms(1)]
        root_set_safe_generation_fault_guarantee[OF assms(1)])
qed (auto intro: root_write_index_blob_failed_guarantee[OF assms(1)]
        root_start_resolution_guarantee[OF assms(1)]
        root_resolve_list_guarantee[OF assms(1)]
        root_resolve_read_guarantee[OF assms(1)]
        root_resolve_copy_guarantee[OF assms(1)]
        root_late_landing_guarantee[OF assms(1)]
        root_answer_publish_failed_guarantee[OF assms(1)]
        root_resolve_adopt_guarantee[OF assms(1)])

lemma root_fault_alone_step_guarantee:
  assumes "root_fault_guarantee local shared" and "root_fault_alone_step local shared local' shared'"
  shows "root_fault_guarantee local' shared'"
  using assms root_fault_step_guarantee unfolding root_fault_step_def root_fault_alone_step_def by blast

text \<open>The answer @{const Publish_failed} ends the write: the operation goes, nothing else moves.\<close>

lemma root_fault_step_answer_failed:
  assumes "root_fault_step local shared (Some (Root_answered Publish_failed)) local' shared'"
  shows "local' = local\<lparr>root_operation := None\<rparr>
         \<and> shared' = shared
         \<and> root_operation local = Some Fail_publish"
  using assms
  unfolding root_fault_step_def root_protocol_step_def root_answer_publish_failed_def
  by auto

lemma root_fault_step_guarantee_protocol:
  assumes "root_fault_guarantee local shared" and "root_protocol_step
                                                       local
                                                       shared
                                                       event
                                                       local'
                                                       shared'"
  shows "root_fault_guarantee local' shared'"
  using assms root_fault_step_guarantee unfolding root_fault_step_def by blast

subsection \<open>RP-G4 and RP-G7\<close>

text \<open>
  RP-G4 (a failed write): the write that fails leaves the register alone, so the safe generation is
  unchanged and the pending generation stays at the generation of the root blob, which is in the
  store with the data of the write or as before (absent, when the write is of a new generation). The write answers failure and the caller learns
  nothing about the blob.
\<close>

lemma rp_g4_failed_write_leaves_orphan:
  assumes "root_operation local = Some (Write_root_blob repository_data expected new)"
    and "root_write_index_blob_failed local shared local' shared'"
  shows "root_metadata shared' = root_metadata shared
         \<and> root_operation local' = Some Fail_publish
         \<and> (root_store shared' (Index_generation_blob new) = root_store shared (Index_generation_blob new)
            \<or> root_store shared' (Index_generation_blob new) = Some (Repository_data_blob repository_data))
         \<and> (\<forall>blob_name. blob_name \<noteq> Index_generation_blob new
               \<longrightarrow> root_store shared' blob_name = root_store shared blob_name)"
proof -
  from assms(2) obtain repository_store' where
    "root_operation local = Some (Write_root_blob repository_data expected new)"
    and failed: "(Write_failed, repository_store') \<in>
        write_blob_atomic
            True
            (Index_generation_blob new)
            (Repository_data_blob repository_data)
            (root_store shared)"
    and "root_operation local' = Some Fail_publish" "shared' = shared\<lparr>root_store := repository_store'\<rparr>"
    using assms(1) by (auto simp: root_write_index_blob_failed_def)
  moreover from write_blob_atomic_failed[OF failed]
  have "repository_store' = root_store shared
        \<or> repository_store' = (root_store shared)(Index_generation_blob new \<mapsto> Repository_data_blob repository_data)"
    by (auto simp: write_blob_effect_def split: if_splits)
  ultimately show ?thesis using failed write_blob_atomic_frame by auto
qed

text \<open>
  RP-G7 (the greatest root is found): after the listing, the only root blob that can be above
  @{text latest} is the one of the pending generation, which is one above the safe generation: a
  write reported failed may land after the listing (the late landing). The copy of the safe data to
  the next generation is a create-if-absent write, which finds that root blob present and restarts
  the resolution.
\<close>

lemma rp_g7_latest_is_greatest:
  assumes "root_fault_guarantee local shared"
    and "root_operation local = Some (Resolve_read latest)"
  shows "generation (root_metadata shared) \<le> latest
         \<and> latest \<le> pending_generation (root_metadata shared)
         \<and> (\<forall>root_generation. latest < root_generation
               \<longrightarrow> root_store shared (Index_generation_blob root_generation) \<noteq> None
               \<longrightarrow> root_generation = pending_generation (root_metadata shared))"
proof -
  from assms have ok: "generation (root_metadata shared) \<le> latest"
    "latest \<le> pending_generation (root_metadata shared)"
    and above: "roots_not_above_pending local shared"
    and close: "pending_generation (root_metadata shared) \<le> generation (root_metadata shared) + 1"
    by (auto simp: root_fault_guarantee_def root_guarantee_def root_inflight_ok_def)
  have "\<And>root_generation. latest < root_generation
          \<Longrightarrow> root_store shared (Index_generation_blob root_generation) \<noteq> None
          \<Longrightarrow> root_generation = pending_generation (root_metadata shared)"
  proof -
    fix root_generation
    assume "latest < root_generation" "root_store shared (Index_generation_blob root_generation) \<noteq> None"
    with above close ok show "root_generation = pending_generation (root_metadata shared)"
      by (auto simp: roots_not_above_pending_def)
  qed
  with ok show ?thesis by auto
qed

text \<open>
  RP-G7 (the resolution): when the last candidate, the pending generation, is made the safe
  generation, the pending generation equals the safe generation, the data at the safe generation is
  the data read at the greatest root found, @{text d}, every generation from that root up holds the
  same data (the copies), and the write that waited fails. Nothing written below the greatest root
  is lost, and a write that follows builds on this data.
\<close>

theorem rp_g7_resolution:
  assumes "root_fault_guarantee local shared"
    and "root_operation local = Some (Resolve_adopt
                                          latest
                                          (pending_generation (root_metadata shared))
                                          repository_data)"
    and "root_resolve_adopt
             (pending_generation (root_metadata shared))
             repository_data
             local
             shared
             local'
             shared'"
  shows "generation (root_metadata shared') = pending_generation (root_metadata shared')
         \<and> repository_data_at (root_store shared') (generation (root_metadata shared')) = Some repository_data
         \<and> root_operation local' = Some Fail_publish"
proof -
  from assms(3) obtain metadata' where
    task: "(True, metadata') = resolve_generation_task (pending_generation (root_metadata shared)) (root_metadata shared)"
    and local': "root_operation local' = Some Fail_publish"
    and shared': "shared' = shared\<lparr>root_metadata := metadata'\<rparr>"
    using assms(2) by (auto simp: root_resolve_adopt_def)
  from assms(1,2) have ok: "generation (root_metadata shared) \<le> pending_generation (root_metadata shared)"
    "latest \<le> pending_generation (root_metadata shared)"
    "\<And>root_generation. latest \<le> root_generation
       \<Longrightarrow> generation (root_metadata shared) \<le> root_generation
       \<Longrightarrow> root_generation \<le> pending_generation (root_metadata shared)
       \<Longrightarrow> repository_data_at (root_store shared) root_generation = Some repository_data"
    by (auto simp: root_fault_guarantee_def)
  from task ok(1) have "metadata' = (root_metadata shared)\<lparr>generation := pending_generation (root_metadata shared)\<rparr>"
    by (auto simp: resolve_generation_task_def split: if_splits)
  with shared' ok(3)[of "pending_generation (root_metadata shared)"] ok(1,2) local' show ?thesis by simp
qed

subsection \<open>The environment keeps the guarantee\<close>

text \<open>
  A step of the environment that satisfies the rely adds no root blob, replaces none, and keeps
  the roots from the safe generation up and the blobs they reference, so the extra clauses of the
  guarantee survive it.
\<close>

lemma root_fault_guarantee_after_rely:
  assumes "root_fault_guarantee local shared" and "root_rely local shared shared'"
  shows "root_fault_guarantee local shared'"
proof -
  from assms(2) have register: "root_metadata shared' = root_metadata shared"
    and unwritten: "rely_root_roots_unwritten shared shared'"
    and write_once: "rely_root_blobs_write_once shared shared'"
    and roots_stay: "rely_root_roots_stay shared shared'"
    and unresolved_stay: "rely_root_unresolved_stay shared shared'"
    by (simp_all add: root_rely_def rely_root_register_unchanged_def)
  from assms(1) have base: "root_guarantee local shared"
    and unresolved: "unresolved_intact (root_store shared) (root_metadata shared)"
    and written: "written_roots_present local shared"
    and ok: "\<And>operation. root_operation local = Some operation
               \<Longrightarrow> root_resolution_ok (root_store shared) (root_metadata shared) operation"
    by (auto simp: root_fault_guarantee_def)
  have absent: "\<And>root_generation. root_store shared (Index_generation_blob root_generation) = None
                   \<Longrightarrow> root_store shared' (Index_generation_blob root_generation) = None"
    using unwritten by (simp add: rely_root_roots_unwritten_def)
  have kept: "\<And>root_generation. generation (root_metadata shared) \<le> root_generation
                \<Longrightarrow> root_store shared (Index_generation_blob root_generation) \<noteq> None
                \<Longrightarrow> root_store shared' (Index_generation_blob root_generation)
                    = root_store shared (Index_generation_blob root_generation)"
  proof -
    fix root_generation
    assume "generation (root_metadata shared) \<le> root_generation"
      and present: "root_store shared (Index_generation_blob root_generation) \<noteq> None"
    with roots_stay have "root_store shared' (Index_generation_blob root_generation) \<noteq> None"
      by (auto simp: rely_root_roots_stay_def)
    with write_once present show "root_store shared' (Index_generation_blob root_generation)
                                  = root_store shared (Index_generation_blob root_generation)"
      by (auto simp: rely_root_blobs_write_once_def)
  qed
  have data_same: "\<And>root_generation. generation (root_metadata shared) \<le> root_generation
                    \<Longrightarrow> repository_data_at (root_store shared') root_generation
                        = repository_data_at (root_store shared) root_generation"
  proof -
    fix root_generation
    assume lower: "generation (root_metadata shared) \<le> root_generation"
    show "repository_data_at (root_store shared') root_generation
          = repository_data_at (root_store shared) root_generation"
    proof (cases "root_store shared (Index_generation_blob root_generation) = None")
      case True
      with absent show ?thesis by (simp add: repository_data_at_def)
    next
      case False
      from kept[OF lower False] show ?thesis by (simp add: repository_data_at_def)
    qed
  qed
  have intact': "unresolved_intact (root_store shared') (root_metadata shared')"
    unfolding unresolved_intact_def register
  proof (intro allI impI)
    fix root_generation
    assume above: "generation (root_metadata shared) < root_generation"
      and below: "root_generation \<le> pending_generation (root_metadata shared)"
      and present': "root_store shared' (Index_generation_blob root_generation) \<noteq> None"
    have present: "root_store shared (Index_generation_blob root_generation) \<noteq> None"
    proof
      assume "root_store shared (Index_generation_blob root_generation) = None"
      from absent[OF this] present' show False by simp
    qed
    from unresolved[unfolded unresolved_intact_def, rule_format, OF above below present]
    obtain repository_data where
      at: "repository_data_at (root_store shared) root_generation = Some repository_data"
      and refs: "reachable_blobs (root_store shared) repository_data \<subseteq> present_blobs (root_store shared)"
      by (auto simp: intact_def)
    from data_same[of root_generation] above at
    have at': "repository_data_at (root_store shared') root_generation = Some repository_data" by simp
    from unresolved_generation_blobs_same[OF assms(2) unresolved above below] at at'
    have same: "reachable_blobs (root_store shared') repository_data
                  = reachable_blobs (root_store shared) repository_data"
      by (simp add: safe_generation_blobs_def)
    have "reachable_blobs (root_store shared) repository_data
            \<subseteq> present_blobs (root_store shared')"
    proof
      fix blob_name
      assume member: "blob_name \<in> reachable_blobs (root_store shared) repository_data"
      with refs have old: "blob_name \<in> present_blobs (root_store shared)" by blast
      then have stored: "root_store shared blob_name \<noteq> None" by (simp add: present_blobs_def)
      from member at above below
      have "blob_name \<in> unresolved_blobs (root_store shared) (root_metadata shared)"
        unfolding unresolved_blobs_def by (auto simp: safe_generation_blobs_def)
      with stored unresolved_stay have stored': "root_store shared' blob_name \<noteq> None"
        by (simp add: rely_root_unresolved_stay_def)
      from kept_content[OF write_once stored stored']
      have "root_store shared' blob_name = root_store shared blob_name" .
      with old show "blob_name \<in> present_blobs (root_store shared')" by (simp add: present_blobs_def)
    qed
    with at' same show "intact (root_store shared') root_generation" by (auto simp: intact_def)
  qed
  have written': "written_roots_present local shared'"
    using written kept register by (auto simp: written_roots_present_def)
  have resolution: "\<And>operation. root_operation local = Some operation
      \<Longrightarrow> root_resolution_ok (root_store shared') (root_metadata shared') operation"
  proof -
    fix operation
    assume op: "root_operation local = Some operation"
    from ok[OF op] have h: "root_resolution_ok (root_store shared) (root_metadata shared) operation" .
    show "root_resolution_ok (root_store shared') (root_metadata shared') operation"
    proof (cases operation)
      case (Resolve_read latest)
      from h[unfolded Resolve_read root_resolution_ok.simps]
      have h1: "generation (root_metadata shared) \<le> latest" and h2: "latest \<le> pending_generation (root_metadata shared)"
        and h4: "repository_data_at (root_store shared) latest \<noteq> None" by blast+
      show ?thesis
        unfolding Resolve_read root_resolution_ok.simps register
        using h1 h2 h4 data_same[OF h1] by simp
    next
      case (Resolve_adopt latest candidate repository_data)
      from h[unfolded Resolve_adopt root_resolution_ok.simps]
      have a1: "latest \<le> candidate" and a2: "generation (root_metadata shared) \<le> candidate"
        and a3: "candidate \<le> pending_generation (root_metadata shared)"
        and d: "\<forall>root_generation. latest \<le> root_generation
                  \<longrightarrow> generation (root_metadata shared) \<le> root_generation
                  \<longrightarrow> root_generation \<le> candidate
                  \<longrightarrow> repository_data_at (root_store shared) root_generation = Some repository_data" by blast+
      have d': "\<forall>root_generation. latest \<le> root_generation
                  \<longrightarrow> generation (root_metadata shared) \<le> root_generation
                  \<longrightarrow> root_generation \<le> candidate
                  \<longrightarrow> repository_data_at (root_store shared') root_generation = Some repository_data"
      proof (intro allI impI)
        fix root_generation
        assume l1: "latest \<le> root_generation" and l2: "generation (root_metadata shared) \<le> root_generation"
          and l3: "root_generation \<le> candidate"
        from data_same[OF l2] d[rule_format, OF l1 l2 l3]
        show "repository_data_at (root_store shared') root_generation = Some repository_data"
          by simp
      qed
      show ?thesis
        unfolding Resolve_adopt root_resolution_ok.simps register using a1 a2 a3 d' by blast
    next
      case (Resolve_copy latest repository_data)
      from h[unfolded Resolve_copy root_resolution_ok.simps]
      have c1: "latest \<le> generation (root_metadata shared)"
        and c2: "generation (root_metadata shared) < pending_generation (root_metadata shared)"
        and d: "\<forall>root_generation. latest \<le> root_generation
                  \<longrightarrow> generation (root_metadata shared) \<le> root_generation
                  \<longrightarrow> root_generation \<le> generation (root_metadata shared)
                  \<longrightarrow> repository_data_at (root_store shared) root_generation = Some repository_data" by blast+
      have d': "\<forall>root_generation. latest \<le> root_generation
                  \<longrightarrow> generation (root_metadata shared) \<le> root_generation
                  \<longrightarrow> root_generation \<le> generation (root_metadata shared)
                  \<longrightarrow> repository_data_at (root_store shared') root_generation = Some repository_data"
      proof (intro allI impI)
        fix root_generation
        assume l1: "latest \<le> root_generation" and l2: "generation (root_metadata shared) \<le> root_generation"
          and l3: "root_generation \<le> generation (root_metadata shared)"
        from data_same[OF l2] d[rule_format, OF l1 l2 l3]
        show "repository_data_at (root_store shared') root_generation = Some repository_data"
          by simp
      qed
      show ?thesis
        unfolding Resolve_copy root_resolution_ok.simps register using c1 c2 d' by blast
    qed (simp_all add: register)
  qed
  have inflight': "root_inflight_ok local shared'"
  proof -
    from assms(1) have infl: "root_inflight_ok local shared" by (simp add: root_fault_guarantee_def)
    then have below: "inflight_roots_below local shared"
      and present: "inflight_references_present local shared"
      by (simp_all add: root_inflight_ok_def)
    have stays: "rely_root_inflight_stay local shared shared'"
      using assms(2) by (simp add: root_rely_def)
    have once: "blobs_write_once (root_store shared) (root_store shared')"
      using write_once by (simp add: rely_root_blobs_write_once_def blobs_write_once_def)
    have "inflight_references_present local shared'"
      unfolding inflight_references_present_def
    proof (intro allI impI)
      fix root_generation repository_data
      assume member: "(root_generation, repository_data) \<in> root_inflight local"
        and above: "generation (root_metadata shared') < root_generation"
      from above register have above': "generation (root_metadata shared) < root_generation" by simp
      from below[unfolded inflight_roots_below_def] member
      have below': "root_generation \<le> pending_generation (root_metadata shared)" by blast
      from present[unfolded inflight_references_present_def] member above'
      have refs: "references_present (root_store shared) repository_data" by blast
      have same: "reachable_blobs (root_store shared') repository_data
                  = reachable_blobs (root_store shared) repository_data"
      proof (rule reachable_blobs_stable[OF once refs])
        show "\<forall>blob_name \<in> reachable_blobs (root_store shared) repository_data.
                root_store shared blob_name \<noteq> None \<longrightarrow> root_store shared' blob_name \<noteq> None"
          using stays member above' below' by (auto simp: rely_root_inflight_stay_def inflight_blobs_def)
      qed
      have "reachable_blobs (root_store shared) repository_data \<subseteq> present_blobs (root_store shared')"
      proof
        fix blob_name
        assume in_reach: "blob_name \<in> reachable_blobs (root_store shared) repository_data"
        with refs have old: "blob_name \<in> present_blobs (root_store shared)" by (auto simp: references_present_def)
        then have stored: "root_store shared blob_name \<noteq> None" by (simp add: present_blobs_def)
        from stays member above' below' in_reach stored
        have stored': "root_store shared' blob_name \<noteq> None"
          by (auto simp: rely_root_inflight_stay_def inflight_blobs_def)
        from kept_content[OF write_once stored stored'] old
        show "blob_name \<in> present_blobs (root_store shared')" by (simp add: present_blobs_def)
      qed
      with same show "references_present (root_store shared') repository_data"
        by (simp add: references_present_def)
    qed
    with infl register show ?thesis
      by (auto simp: root_inflight_ok_def inflight_roots_below_def)
  qed
  from root_guarantee_after_rely[OF base assms(2)] intact' written' resolution inflight'
  show ?thesis by (simp add: root_fault_guarantee_def)
qed

text \<open>The positions the rules that touch the root protocol alone move to hold no data.\<close>

lemma root_fault_alone_step_no_data:
  assumes "root_fault_alone_step local shared local' shared'"
    and "root_operation local' = Some operation"
  shows "root_write_data operation = None \<or> root_late_landing local shared local' shared'"
  using assms unfolding root_fault_alone_step_def
  by (auto simp: root_write_index_blob_failed_def root_start_resolution_def root_resolve_list_def
      root_resolve_read_def root_resolve_copy_def split: write_response.splits)
     (metis write_response.exhaust)

subsection \<open>What the rules that touch the root protocol alone do to the store\<close>

lemma write_blob_atomic_create_shape:
  assumes "(response, repository_store') \<in> write_blob_atomic True blob_name content repository_store"
  shows "repository_store' = repository_store
         \<or> (repository_store blob_name = None
            \<and> repository_store' = repository_store(blob_name \<mapsto> content))"
  using write_blob_atomic_store_cases[OF assms]
  by (auto simp: write_blob_effect_def split: if_splits)

text \<open>
  The store is unchanged, or gains one root blob. The register is unchanged. A root blob that
  appears holds the data of the write in flight, or data that the safe generation holds (the copy).
\<close>

lemma root_fault_alone_step_store:
  assumes "root_fault_alone_step local shared local' shared'"
  shows "root_store shared' = root_store shared
         \<or> (\<exists>root_generation content.
               root_store shared (Index_generation_blob root_generation) = None
               \<and> root_store shared'
                   = (root_store shared)(Index_generation_blob root_generation \<mapsto> content))"
  using assms unfolding root_fault_alone_step_def
proof (elim disjE)
  assume "root_write_index_blob_failed local shared local' shared'"
  then obtain new repository_data repository_store' where
    written: "(Write_failed, repository_store') \<in>
        write_blob_atomic
            True
            (Index_generation_blob new)
            (Repository_data_blob repository_data)
            (root_store shared)"
    and shared': "shared' = shared\<lparr>root_store := repository_store'\<rparr>"
    by (auto simp: root_write_index_blob_failed_def)
  from write_blob_atomic_create_shape[OF written] shared'
  show ?thesis by auto
next
  assume "root_start_resolution local shared local' shared'"
  then show ?thesis by (auto simp: root_start_resolution_def)
next
  assume "root_resolve_list local shared local' shared'"
  then show ?thesis by (auto simp: root_resolve_list_def list_blobs_by_prefix_consistent_def)
next
  assume "root_resolve_read local shared local' shared'"
  then show ?thesis
    by (auto simp: root_resolve_read_def read_blob_def split: if_splits)
next
  assume "root_resolve_copy local shared local' shared'"
  then obtain response repository_data repository_store' where
    written: "(response, repository_store') \<in>
        write_blob_atomic
            True
            (Index_generation_blob (generation (root_metadata shared) + 1))
            (Repository_data_blob repository_data)
            (root_store shared)"
    and shared': "shared' = shared\<lparr>root_store := repository_store'\<rparr>"
    by (auto simp: root_resolve_copy_def)
  from write_blob_atomic_create_shape[OF written] shared'
  show ?thesis by auto
next
  assume "root_late_landing local shared local' shared'"
  then show ?thesis
    by (auto simp: root_late_landing_def land_blob_def write_blob_effect_def split: if_splits)
qed

lemma root_fault_alone_step_metadata:
  assumes "root_fault_alone_step local shared local' shared'"
  shows "root_metadata shared' = root_metadata shared"
  using assms unfolding root_fault_alone_step_def
  by (auto simp: root_write_index_blob_failed_def root_start_resolution_def root_resolve_list_def
      root_resolve_read_def root_resolve_copy_def root_late_landing_def)

lemma root_fault_alone_step_blob_data:
  assumes "root_fault_guarantee local shared" and "root_fault_alone_step local shared local' shared'"
    and "root_store shared (Index_generation_blob root_generation) = None"
    and "root_store shared' (Index_generation_blob root_generation) = Some content"
  shows "(\<exists>operation repository_data. root_operation local = Some operation
                                      \<and> root_write_data operation = Some repository_data
                                      \<and> content = Repository_data_blob repository_data)
         \<or> (\<exists>repository_data. content = Repository_data_blob repository_data
                              \<and> repository_data_at (root_store shared) (generation (root_metadata shared))
                                  = Some repository_data)
         \<or> (\<exists>repository_data. content = Repository_data_blob repository_data
                              \<and> (root_generation, repository_data) \<in> root_inflight local)"
  using assms(2) unfolding root_fault_alone_step_def
proof (elim disjE)
  assume "root_write_index_blob_failed local shared local' shared'"
  then obtain new repository_data expected repository_store' where
    operation: "root_operation local = Some (Write_root_blob repository_data expected new)"
    and written: "(Write_failed, repository_store') \<in>
        write_blob_atomic
            True
            (Index_generation_blob new)
            (Repository_data_blob repository_data)
            (root_store shared)"
    and shared': "shared' = shared\<lparr>root_store := repository_store'\<rparr>"
    by (auto simp: root_write_index_blob_failed_def)
  from write_blob_atomic_create_shape[OF written] shared' assms(3,4) operation
  show ?thesis
    by (auto split: if_splits)
next
  assume "root_start_resolution local shared local' shared'"
  with assms(3,4) show ?thesis by (auto simp: root_start_resolution_def)
next
  assume "root_resolve_list local shared local' shared'"
  with assms(3,4) show ?thesis by (auto simp: root_resolve_list_def list_blobs_by_prefix_consistent_def)
next
  assume "root_resolve_read local shared local' shared'"
  with assms(3,4) show ?thesis by (auto simp: root_resolve_read_def read_blob_def split: if_splits)
next
  assume "root_resolve_copy local shared local' shared'"
  then obtain latest repository_data response repository_store' where
    operation: "root_operation local = Some (Resolve_copy latest repository_data)"
    and written: "(response, repository_store') \<in>
        write_blob_atomic
            True
            (Index_generation_blob (generation (root_metadata shared) + 1))
            (Repository_data_blob repository_data)
            (root_store shared)"
    and shared': "shared' = shared\<lparr>root_store := repository_store'\<rparr>"
    by (auto simp: root_resolve_copy_def)
  from assms(1) operation have ok: "root_resolution_ok
                                        (root_store shared)
                                        (root_metadata shared)
                                        (Resolve_copy latest repository_data)"
    by (auto simp: root_fault_guarantee_def)
  from ok have at: "repository_data_at (root_store shared) (generation (root_metadata shared))
                      = Some repository_data"
    by (auto simp: root_resolution_ok.simps)
  from write_blob_atomic_create_shape[OF written] assms(3,4) shared' at
  show ?thesis by (auto split: if_splits)
next
  assume "root_late_landing local shared local' shared'"
  with assms(3,4) show ?thesis
    by (auto simp: root_late_landing_def land_blob_def write_blob_effect_def split: if_splits)
qed

end
