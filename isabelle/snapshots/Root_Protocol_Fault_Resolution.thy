theory Root_Protocol_Fault_Resolution
  imports Root_Protocol_Fault_Rules
begin

section \<open>The copy of the resolution\<close>

text \<open>
  The guarantee of the root protocol under the rules that copy the resolution to the master and under the rules of the happy path that run beside a failed write, and the initial state.
\<close>

lemma root_resolve_copy_guarantee:
  assumes "root_fault_guarantee local shared" and "root_resolve_copy local shared local' shared'"
  shows "root_fault_guarantee local' shared'"
proof -
  from assms(2) obtain latest repository_data response repository_store' where
    operation: "root_operation local = Some (Resolve_copy latest repository_data)"
    and wrote: "(response, repository_store') \<in>
        write_blob_atomic
            True
            (Index_generation_blob (generation (root_metadata shared) + 1))
            (Repository_data_blob repository_data)
            (root_store shared)"
    and local': "local' = local\<lparr>
      root_operation    := (case response of
                              Write_succeeded \<Rightarrow> Some (Resolve_adopt
                                                          latest
                                                          (generation (root_metadata shared) + 1)
                                                          repository_data)
                            | Already_exists \<Rightarrow> Some Resolve_list
                            | Write_failed \<Rightarrow> Some Fail_publish),
      root_written_data := (if root_store shared (Index_generation_blob (generation (root_metadata shared) + 1)) = None
                               \<and> repository_store' (Index_generation_blob (generation (root_metadata shared) + 1))
                                 \<noteq> None
                            then (root_written_data local)(generation (root_metadata shared) + 1
                                                             \<mapsto> repository_data)
                            else root_written_data local),
      root_inflight     := (if response = Write_failed
                            then insert (generation (root_metadata shared) + 1, repository_data)
                                   (root_inflight local)
                            else root_inflight local)
    \<rparr>"
    and shared': "shared' = shared\<lparr>root_store := repository_store'\<rparr>"
    by (auto simp: root_resolve_copy_def)
  let ?next = "generation (root_metadata shared) + 1"
  from assms(1) have base: "root_guarantee local shared"
    and unresolved: "unresolved_intact (root_store shared) (root_metadata shared)"
    and written: "written_roots_present local shared"
    and ok: "root_resolution_ok
                 (root_store shared)
                 (root_metadata shared)
                 (Resolve_copy latest repository_data)"
    using operation by (auto simp: root_fault_guarantee_def)
  from ok have bounds: "latest \<le> generation (root_metadata shared)"
    "generation (root_metadata shared) < pending_generation (root_metadata shared)"
    and data: "repository_data_at (root_store shared) (generation (root_metadata shared)) = Some repository_data"
    by auto
  from base have ordered: "generations_ordered (root_metadata shared)"
    and above: "roots_not_above_pending local shared"
    and written_data: "roots_are_written_data local shared"
    and intact: "root_safe_generation_intact shared"
    and twice: "\<not> root_index_blob_written_twice local"
    by (simp_all add: root_guarantee_def)
  from intact data have present: "references_present (root_store shared) repository_data"
    by (auto simp: root_safe_generation_intact_def intact_def references_present_def)
  from ordered have not_empty: "?next \<noteq> empty_repo_gen" by (simp add: generations_ordered_def)
  from wrote have outcomes:
    "(response = Write_succeeded
      \<and> root_store shared (Index_generation_blob ?next) = None
      \<and> repository_store' = (root_store shared)(Index_generation_blob ?next \<mapsto> Repository_data_blob repository_data))
     \<or> (response = Write_failed \<and> repository_store' = root_store shared)
     \<or> (response = Write_failed
        \<and> root_store shared (Index_generation_blob ?next) = None
        \<and> repository_store' = (root_store shared)(Index_generation_blob ?next \<mapsto> Repository_data_blob repository_data))
     \<or> (response = Already_exists \<and> repository_store' = root_store shared)"
    by (auto simp: write_blob_atomic_def write_blob_effect_def write_blob_response_def split: if_splits)
  from root_inflight_okI[OF assms(1)] have close: "pending_generation (root_metadata shared) \<le> generation (root_metadata shared) + 1"
    by (simp add: root_inflight_ok_def)
  have inflight_copy: "root_inflight local' = root_inflight local
                       \<or> (\<exists>root_generation repository_data'.
                            root_inflight local' = insert (root_generation, repository_data') (root_inflight local)
                            \<and> root_generation \<le> pending_generation (root_metadata shared)
                            \<and> empty_repo_gen < root_generation
                            \<and> (generation (root_metadata shared) < root_generation
                                \<longrightarrow> references_present (root_store shared) repository_data'))"
  proof (cases "response = Write_failed")
    case True
    then have ins: "root_inflight local' = insert (?next, repository_data) (root_inflight local)"
      using local' by simp
    from bounds(2) have "?next \<le> pending_generation (root_metadata shared)" by simp
    moreover from ordered have "empty_repo_gen < ?next" by (simp add: generations_ordered_def)
    ultimately show ?thesis using ins present by blast
  next
    case False
    then show ?thesis using local' by simp
  qed
  have landed: "root_store shared (Index_generation_blob ?next) = None
      \<Longrightarrow> repository_store' = (root_store shared)(Index_generation_blob ?next \<mapsto> Repository_data_blob repository_data)
      \<Longrightarrow> response \<noteq> Already_exists
      \<Longrightarrow> root_fault_guarantee local' shared'"
  proof -
    assume absent: "root_store shared (Index_generation_blob ?next) = None"
      and landed: "repository_store' = (root_store shared)(Index_generation_blob ?next \<mapsto> Repository_data_blob repository_data)"
      and response: "response \<noteq> Already_exists"
    have local'': "root_written_data local' = (root_written_data local)(?next \<mapsto> repository_data)"
      using local' landed response absent by simp
    have position: "root_operation local' = Some (Resolve_adopt latest ?next repository_data)
                    \<or> root_operation local' = Some Fail_publish"
      using local' outcomes response by (auto split: write_response.splits)
    have guarantee: "root_guarantee local' shared'"
      unfolding root_guarantee_def
    proof (intro conjI allI impI)
      show "generations_ordered (root_metadata shared')" using ordered shared' by simp
      show "roots_not_above_pending local' shared'"
        using above shared' landed local' bounds(2)
        by (auto simp: roots_not_above_pending_def split: if_splits)
      show "roots_are_written_data local' shared'"
        using written_data shared' landed local'' by (auto simp: roots_are_written_data_def split: if_splits)
      show "root_safe_generation_intact shared'"
        using intact_root_write[of "root_store shared" "generation (root_metadata shared)" ?next
            "Repository_data_blob repository_data"] intact shared' landed
        by (simp add: root_safe_generation_intact_def)
      show "\<not> root_index_blob_written_twice local'" using twice local' by simp
      fix operation'
      assume "root_operation local' = Some operation'"
      with position show "root_write_ok (root_store shared') (root_metadata shared') operation'" by auto
    qed
    have "unresolved_intact (root_store shared') (root_metadata shared')"
      using unresolved_intact_root_write[OF unresolved absent present not_empty] landed shared' by simp
    moreover have "written_roots_present local' shared'"
      using written landed shared' local'' absent
      by (auto simp: written_roots_present_def split: if_splits)
    moreover have "\<forall>operation'. root_operation local' = Some operation'
        \<longrightarrow> root_resolution_ok (root_store shared') (root_metadata shared') operation'"
    proof (intro allI impI)
      fix operation'
      assume "root_operation local' = Some operation'"
      with position consider (adopt) "operation' = Resolve_adopt latest ?next repository_data"
        | (fail) "operation' = Fail_publish" by auto
      then show "root_resolution_ok (root_store shared') (root_metadata shared') operation'"
      proof cases
        case adopt
        have "\<And>root_generation. latest \<le> root_generation
                \<Longrightarrow> generation (root_metadata shared') \<le> root_generation
                \<Longrightarrow> root_generation \<le> ?next
                \<Longrightarrow> repository_data_at (root_store shared') root_generation = Some repository_data"
        proof -
          fix root_generation
          assume lower: "latest \<le> root_generation" and upper: "root_generation \<le> ?next"
            and safe_lower: "generation (root_metadata shared') \<le> root_generation"
          show "repository_data_at (root_store shared') root_generation = Some repository_data"
          proof (cases "root_generation = ?next")
            case True
            with landed shared' not_empty show ?thesis by (simp add: repository_data_at_def)
          next
            case False
            with upper have "root_generation \<le> generation (root_metadata shared)" by simp
            from ok lower safe_lower shared' this have old: "repository_data_at (root_store shared) root_generation = Some repository_data"
              by simp
            from False landed shared' have "root_generation \<noteq> empty_repo_gen \<longrightarrow>
                root_store shared' (Index_generation_blob root_generation)
                  = root_store shared (Index_generation_blob root_generation)" by simp
            from repository_data_at_same_root[where repository_store'="root_store shared'"
                and repository_store="root_store shared" and root_generation=root_generation, OF this]
              old shared' show ?thesis by simp
          qed
        qed
        then show ?thesis
          using adopt bounds shared' by simp
      qed simp
    qed
    moreover have "root_inflight_ok local' shared'"
    proof -
      from assms(1) have infl: "root_inflight_ok local shared" by (simp add: root_fault_guarantee_def)
      have none_in_progress: "\<And>operation. root_operation local' = Some operation
          \<Longrightarrow> root_write_in_progress operation \<Longrightarrow> False"
        using position by auto
      show ?thesis
      proof (rule root_inflight_ok_preserved[OF infl])
        show "root_metadata shared' = root_metadata shared" using shared' by simp
      next
        fix repository_data'
        assume "references_present (root_store shared) repository_data'"
        from references_present_root_write[OF this, of "Repository_data_blob repository_data" ?next]
        show "references_present (root_store shared') repository_data'" using landed shared' by simp
      next
        show "root_inflight local' = root_inflight local
              \<or> (\<exists>root_generation repository_data'.
                   root_inflight local' = insert (root_generation, repository_data') (root_inflight local)
                   \<and> root_generation \<le> pending_generation (root_metadata shared)
                   \<and> empty_repo_gen < root_generation
                   \<and> (generation (root_metadata shared) < root_generation
                       \<longrightarrow> references_present (root_store shared) repository_data'))"
          by (rule inflight_copy)
      next
        fix operation root_generation repository_data'
        assume "root_operation local' = Some operation" "root_write_in_progress operation"
        from none_in_progress[OF this] show "root_generation \<le> generation (root_metadata shared)" by simp
      qed
    qed
    ultimately show ?thesis using guarantee by (simp add: root_fault_guarantee_def)
  qed
  from outcomes show ?thesis
  proof (elim disjE conjE)
    assume "response = Write_succeeded" "root_store shared (Index_generation_blob ?next) = None"
      "repository_store' = (root_store shared)(Index_generation_blob ?next \<mapsto> Repository_data_blob repository_data)"
    then show ?thesis by (intro landed) simp_all
  next
    assume "response = Write_failed" and same: "repository_store' = root_store shared"
    then show ?thesis
      using same bounds inflight_copy
      by (intro fault_guarantee_position[OF assms(1)]) (auto simp: local' shared')
  next
    assume "response = Write_failed" "root_store shared (Index_generation_blob ?next) = None"
      "repository_store' = (root_store shared)(Index_generation_blob ?next \<mapsto> Repository_data_blob repository_data)"
    then show ?thesis by (intro landed) simp_all
  next
    assume "response = Already_exists" and same: "repository_store' = root_store shared"
    then show ?thesis
      using same bounds inflight_copy
      by (intro fault_guarantee_position[OF assms(1)]) (auto simp: local' shared')
  qed
qed

subsection \<open>The rules of the happy path\<close>

text \<open>
  The extra clauses survive the rules that take the write from the request to the commit. Only
  the claim and the commit change the range of generations above the safe one, and the write of
  the root blob changes the store at the root blob of the pending generation.
\<close>

lemma root_start_write_index_gen_fault_guarantee:
  assumes "root_fault_guarantee local shared"
    and "root_start_write_index_gen repository_data expected local shared local' shared'"
  shows "root_fault_guarantee local' shared'"
  using assms(2)
  by (intro fault_guarantee_position[OF assms(1)])
    (auto simp: root_start_write_index_gen_def references_present_def
      dest: root_guarantee_operation[OF conjunct1[OF assms(1)[unfolded root_fault_guarantee_def]]])

lemma root_ensure_safe_generation_exists_fault_guarantee:
  assumes "root_fault_guarantee local shared"
    and "root_ensure_safe_generation_exists local shared local' shared'"
  shows "root_fault_guarantee local' shared'"
proof -
  from assms(2) obtain repository_data expected new where
    operation: "root_operation local = Some (Ensure_root_exists repository_data expected new)"
    by (auto simp: root_ensure_safe_generation_exists_def)
  from assms(1) have base: "root_guarantee local shared" by (simp add: root_fault_guarantee_def)
  have "root_guarantee local' shared'"
    by (rule root_ensure_safe_generation_exists_guarantee[OF base assms(2)])
  moreover from assms(2) operation have same:
    "root_store shared' = root_store shared" "root_metadata shared' = root_metadata shared"
    "root_written_data local' = root_written_data local"
    "root_inflight local' = root_inflight local"
    "root_operation local' = Some (Write_root_blob repository_data expected new)
     \<or> root_operation local' = Some (Mark_root_corrupted expected)"
    by (auto simp: root_ensure_safe_generation_exists_def blob_exists_def split: if_splits)
  moreover have "root_inflight_ok local' shared'"
  proof -
    from assms(1) have infl: "root_inflight_ok local shared" by (simp add: root_fault_guarantee_def)
    show ?thesis
    proof (rule root_inflight_ok_preserved[OF infl])
      show "root_metadata shared' = root_metadata shared" using same(2) .
    next
      fix repository_data'
      assume "references_present (root_store shared) repository_data'"
      then show "references_present (root_store shared') repository_data'" using same(1) by simp
    next
      show "root_inflight local' = root_inflight local
            \<or> (\<exists>root_generation repository_data'.
                 root_inflight local' = insert (root_generation, repository_data') (root_inflight local)
                 \<and> root_generation \<le> pending_generation (root_metadata shared)
                 \<and> empty_repo_gen < root_generation
                 \<and> (generation (root_metadata shared) < root_generation
                     \<longrightarrow> references_present (root_store shared) repository_data'))"
        using same(4) by simp
    next
      fix operation' root_generation repository_data'
      assume "root_operation local' = Some operation'" "root_write_in_progress operation'"
        "(root_generation, repository_data') \<in> root_inflight local'"
      from infl operation have old: "\<And>g D. (g, D) \<in> root_inflight local
          \<Longrightarrow> g \<le> generation (root_metadata shared)"
        by (auto simp: root_inflight_ok_def)
      from \<open>(root_generation, repository_data') \<in> root_inflight local'\<close> same(4)
      have member: "(root_generation, repository_data') \<in> root_inflight local"
        by (metis \<open>(root_generation, repository_data') \<in> root_inflight local'\<close> same(4))
      have bound: "root_generation \<le> generation (root_metadata shared)" by (rule old[OF member])
      show "root_generation \<le> generation (root_metadata shared)" by (rule bound)
    qed
  qed
  ultimately show ?thesis
    using assms(1) base
    by (auto simp: root_fault_guarantee_def written_roots_present_def)
qed

lemma root_set_pending_generation_fault_guarantee:
  assumes "root_fault_guarantee local shared"
    and "root_set_pending_generation local shared local' shared'"
  shows "root_fault_guarantee local' shared'"
proof -
  from assms(2) obtain repository_data expected new metadata' where
    operation: "root_operation local = Some (Claim_generation repository_data expected)"
    and equal: "pending_generation (root_metadata shared) = generation (root_metadata shared)"
    and task: "(new, metadata') = set_pending_generation_task (root_metadata shared)"
    and local': "local' = local\<lparr>
      root_operation           := Some (Ensure_root_exists repository_data expected new),
      root_claimed_generations := insert new (root_claimed_generations local)
    \<rparr>"
    and shared': "shared' = shared\<lparr>root_metadata := metadata'\<rparr>"
    by (auto simp: root_set_pending_generation_def)
  from assms(1) have base: "root_guarantee local shared"
    and unresolved: "unresolved_intact (root_store shared) (root_metadata shared)"
    and written: "written_roots_present local shared"
    by (simp_all add: root_fault_guarantee_def)
  from root_set_pending_generation_guarantee[OF base assms(2)]
  have base': "root_guarantee local' shared'" .
  from task have metadata': "metadata' = (root_metadata shared)\<lparr>pending_generation := new\<rparr>"
    and new: "new = pending_generation (root_metadata shared) + 1"
    by (simp_all add: set_pending_generation_task_def)
  from base have above: "roots_not_above_pending local shared" by (simp add: root_guarantee_def)
  have absent: "root_store shared (Index_generation_blob new) = None"
    using above new by (auto simp: roots_not_above_pending_def)
  have "unresolved_intact (root_store shared') (root_metadata shared')"
    unfolding unresolved_intact_def
  proof (intro allI impI)
    fix root_generation
    assume lower: "generation (root_metadata shared') < root_generation"
      and upper: "root_generation \<le> pending_generation (root_metadata shared')"
      and present: "root_store shared' (Index_generation_blob root_generation) \<noteq> None"
    from lower upper shared' metadata' new equal have "root_generation = new" by auto
    with present shared' absent show "intact (root_store shared') root_generation" by simp
  qed
  moreover have "written_roots_present local' shared'"
    using written shared' metadata' local' by (simp add: written_roots_present_def)
  moreover have "\<forall>operation'. root_operation local' = Some operation'
      \<longrightarrow> root_resolution_ok (root_store shared') (root_metadata shared') operation'"
    using local' by auto
  moreover have "root_inflight_ok local' shared'"
  proof -
    from assms(1) have infl: "root_inflight_ok local shared" by (simp add: root_fault_guarantee_def)
    then have below: "inflight_roots_below local shared"
      and present: "inflight_references_present local shared"
      and nonempty: "\<And>root_generation repository_data. (root_generation, repository_data) \<in> root_inflight local
                       \<Longrightarrow> empty_repo_gen < root_generation"
      by (auto simp: root_inflight_ok_def)
    have inflight_same: "root_inflight local' = root_inflight local" using local' by simp
    show ?thesis
      unfolding root_inflight_ok_def
    proof (intro conjI allI impI)
      show "inflight_roots_below local' shared'"
        using below inflight_same shared' metadata' new by (auto simp: inflight_roots_below_def)
      show "inflight_references_present local' shared'"
        using present inflight_same shared' metadata' by (auto simp: inflight_references_present_def)
      show "pending_generation (root_metadata shared') \<le> generation (root_metadata shared') + 1"
        using shared' metadata' new equal by simp
      fix root_generation repository_data
      assume "(root_generation, repository_data) \<in> root_inflight local'"
      with inflight_same nonempty show "empty_repo_gen < root_generation" by simp
    next
      fix operation' root_generation repository_data
      assume "(root_generation, repository_data) \<in> root_inflight local'"
      with inflight_same below equal have "root_generation \<le> generation (root_metadata shared)"
        by (auto simp: inflight_roots_below_def)
      then show "root_generation \<le> generation (root_metadata shared')" using shared' metadata' by simp
    qed
  qed
  ultimately show ?thesis using base' by (simp add: root_fault_guarantee_def)
qed

lemma root_mark_repo_corrupted_fault_guarantee:
  assumes "root_fault_guarantee local shared" and "root_mark_repo_corrupted
                                                       local
                                                       shared
                                                       local'
                                                       shared'"
  shows "root_fault_guarantee local' shared'"
proof -
  from assms(2) obtain expected where "root_operation local = Some (Mark_root_corrupted expected)"
    by (auto simp: root_mark_repo_corrupted_def)
  from root_guarantee_operation[of local shared] assms(1) this
  show ?thesis
    by (simp add: root_fault_guarantee_def)
qed

lemma root_write_index_blob_fault_guarantee:
  assumes "root_fault_guarantee local shared" and "root_write_index_blob local shared local' shared'"
  shows "root_fault_guarantee local' shared'"
proof -
  from assms(2) obtain repository_data expected new response repository_store' where
    operation: "root_operation local = Some (Write_root_blob repository_data expected new)"
    and blob_write: "(response, repository_store') \<in>
        write_blob_atomic
            True
            (Index_generation_blob new)
            (Repository_data_blob repository_data)
            (root_store shared)"
    and not_failed: "response \<noteq> Write_failed"
    and local': "local' = local\<lparr>
      root_operation                := (case response of
                                          Write_succeeded \<Rightarrow> Some (Commit_root
                                                                      repository_data
                                                                      expected
                                                                      new)
                                        | _ \<Rightarrow> None),
      root_written_data             := (case response of
                                          Write_succeeded \<Rightarrow> (root_written_data local)(new \<mapsto> repository_data)
                                        | _ \<Rightarrow> root_written_data local),
      root_index_blob_written_twice := (root_index_blob_written_twice local
                                        \<or> response = Already_exists)
    \<rparr>"
    and shared': "shared' = shared\<lparr>root_store := repository_store'\<rparr>"
    by (auto simp: root_write_index_blob_def)
  from assms(1) have base: "root_guarantee local shared" by (simp add: root_fault_guarantee_def)
  from root_guarantee_operation[OF base operation, unfolded root_write_ok.simps]
  have "roots_below (root_store shared) new" by blast
  then have absent: "root_store shared (Index_generation_blob new) = None"
    by (auto simp: roots_below_def)
  from write_blob_atomic_create_if_absent_absent[OF blob_write absent not_failed]
  have response: "response = Write_succeeded"
    and store': "repository_store' = (root_store shared)(Index_generation_blob new
                                                           \<mapsto> Repository_data_blob repository_data)"
    by simp_all
  from base have twice: "\<not> root_index_blob_written_twice local" by (simp add: root_guarantee_def)
  have local'': "root_operation local' = Some (Commit_root repository_data expected new)"
    "root_written_data local' = (root_written_data local)(new \<mapsto> repository_data)"
    "root_claimed_generations local' = root_claimed_generations local"
    "root_index_blob_written_twice local' = root_index_blob_written_twice local"
    "root_inflight local' = root_inflight local"
    using local' response twice by simp_all
  from root_write_index_blob_guarantee[OF base assms(2)]
  have base': "root_guarantee local' shared'" .
  show ?thesis
    using store' shared' local''
    by (intro fault_guarantee_landed[OF assms(1) operation])
      (auto dest: root_guarantee_operation[OF base'])
qed

lemma root_set_safe_generation_fault_guarantee:
  assumes "root_fault_guarantee local shared"
    and "root_set_safe_generation new local shared local' shared'"
  shows "root_fault_guarantee local' shared'"
proof -
  from assms(2) obtain repository_data expected metadata' where
    operation: "root_operation local = Some (Commit_root repository_data expected new)"
    and task: "(True, metadata') = set_safe_generation_task expected new (root_metadata shared)"
    and local': "local' = local\<lparr>root_operation := None\<rparr>"
    and shared': "shared' = shared\<lparr>root_metadata := metadata'\<rparr>"
    by (auto simp: root_set_safe_generation_def)
  from assms(1) have base: "root_guarantee local shared"
    and written: "written_roots_present local shared"
    by (simp_all add: root_fault_guarantee_def)
  from root_guarantee_operation[OF base operation, unfolded root_write_ok.simps]
  have ok: "new = pending_generation (root_metadata shared)" by blast
  from task ok have metadata': "metadata' = \<lparr>generation = new, pending_generation = new\<rparr>"
    by (auto simp: set_safe_generation_task_def split: if_splits)
  from root_set_safe_generation_guarantee[OF base assms(2)]
  have base': "root_guarantee local' shared'" .
  from base have above: "roots_not_above_pending local shared" by (simp add: root_guarantee_def)
  have "written_roots_present local' shared'"
  proof (unfold written_roots_present_def, intro allI impI)
    fix root_generation repository_data'
    assume lower: "generation (root_metadata shared') \<le> root_generation"
      and recorded: "root_written_data local' root_generation = Some repository_data'"
    from lower shared' metadata' have "new \<le> root_generation" by simp
    from written lower shared' metadata' recorded local' ok
    show "root_store shared' (Index_generation_blob root_generation)
          = Some (Repository_data_blob repository_data')"
    proof -
      from assms(1) base have "generation (root_metadata shared) \<le> new"
        using root_guarantee_operation[OF base operation] by (simp add: root_write_ok.simps)
      with \<open>new \<le> root_generation\<close> have "generation (root_metadata shared) \<le> root_generation" by simp
      with written recorded local' shared' show ?thesis
        by (auto simp: written_roots_present_def)
    qed
  qed
  moreover have "unresolved_intact (root_store shared') (root_metadata shared')"
    using shared' metadata' by (simp add: unresolved_intact_def)
  moreover have "root_inflight_ok local' shared'"
  proof -
    from assms(1) have infl: "root_inflight_ok local shared" by (simp add: root_fault_guarantee_def)
    then have below: "inflight_roots_below local shared"
      and present: "inflight_references_present local shared"
      and nonempty: "\<And>root_generation repository_data. (root_generation, repository_data) \<in> root_inflight local
                       \<Longrightarrow> empty_repo_gen < root_generation"
      by (auto simp: root_inflight_ok_def)
    have inflight_same: "root_inflight local' = root_inflight local" using local' by simp
    show ?thesis
      unfolding root_inflight_ok_def
    proof (intro conjI allI impI)
      show "inflight_roots_below local' shared'"
        using below inflight_same shared' metadata' ok by (auto simp: inflight_roots_below_def)
      show "inflight_references_present local' shared'"
      proof -
        from root_guarantee_operation[OF base operation]
        have "generation (root_metadata shared) \<le> new"
          by (simp add: root_write_ok.simps)
        then show ?thesis
          using present inflight_same shared' metadata' by (auto simp: inflight_references_present_def)
      qed
      show "pending_generation (root_metadata shared') \<le> generation (root_metadata shared') + 1"
        using shared' metadata' by simp
      fix root_generation repository_data
      assume "(root_generation, repository_data) \<in> root_inflight local'"
      with inflight_same nonempty show "empty_repo_gen < root_generation" by simp
    next
      fix operation' root_generation repository_data
      assume "root_operation local' = Some operation'"
      with local' show "root_generation \<le> generation (root_metadata shared')" by simp
    qed
  qed
  ultimately show ?thesis
    using base' local' by (simp add: root_fault_guarantee_def)
qed

subsection \<open>The local-step obligation\<close>

lemma root_fault_guarantee_initial:
  assumes "root_initial local shared"
  shows "root_fault_guarantee local shared"
proof -
  from assms have "root_guarantee local shared"
    using root_guarantee_initial unfolding root_protocol.guarantee_initial_def by blast
  with assms show ?thesis
    by (auto simp: root_fault_guarantee_def unresolved_intact_def written_roots_present_def root_initial_def
        initial_repository_metadata_def root_inflight_ok_def inflight_roots_below_def
        inflight_references_present_def)
qed

end
