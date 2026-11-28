theory Root_Protocol_Steps
  imports Root_Protocol_Rely
begin

section \<open>The root protocol's rules keep the guarantee\<close>

text \<open>
  The local-step obligation of the framework, one lemma per rule. Each lemma assumes the guarantee
  before the step and proves it after.
\<close>

subsection \<open>Helper lemmas\<close>

text \<open>The blobs a @{type repository_data} references directly are never root blobs.\<close>

lemma referenced_blobs_not_root:
  "blob_name \<in> referenced_blobs repository_data
    \<Longrightarrow> blob_name \<noteq> Index_generation_blob root_generation"
  by (auto simp: referenced_blobs_def snapshot_references_def shard_generation_blobs_def)

text \<open>
  Writing a root blob changes nothing the references of any data depend on, and leaves every
  other generation intact.
\<close>

lemma reachable_blobs_root_write:
  "reachable_blobs (repository_store(Index_generation_blob root_generation \<mapsto> content)) repository_data
    = reachable_blobs repository_store repository_data"
  using referenced_blobs_not_root by (intro reachable_blobs_same) auto

lemma references_present_root_write:
  assumes "references_present repository_store repository_data"
  shows "references_present
           (repository_store(Index_generation_blob root_generation \<mapsto> content)) repository_data"
  using assms
  by (auto simp: references_present_def present_blobs_def reachable_blobs_root_write)

lemma intact_root_write:
  assumes "intact repository_store root_generation" and "root_generation \<noteq> new"
  shows "intact (repository_store(Index_generation_blob new \<mapsto> content)) root_generation"
proof (cases "root_generation = empty_repo_gen")
  case True
  then show ?thesis by (simp add: intact_empty_repo_gen)
next
  case False
  from assms(1) obtain repository_data where
    data: "repository_data_at repository_store root_generation = Some repository_data"
    and refs: "references_present repository_store repository_data"
    by (auto simp: intact_def references_present_def)
  from data False assms(2) have
    "repository_data_at (repository_store(Index_generation_blob new \<mapsto> content)) root_generation
      = Some repository_data"
    by (simp add: repository_data_at_def)
  moreover from references_present_root_write[OF refs] have
    "references_present (repository_store(Index_generation_blob new \<mapsto> content)) repository_data" .
  ultimately show ?thesis by (auto simp: intact_def references_present_def)
qed

text \<open>
  A step that changes the data of the write in flight only, on a state that is unchanged otherwise,
  keeps the clauses about the state.
\<close>

lemma guarantee_with_operation:
  assumes "root_guarantee local shared"
    and "root_store shared' = root_store shared" "root_metadata shared' = root_metadata shared"
    and "root_written_data local' = root_written_data local"
    and "root_claimed_generations local' = root_claimed_generations local"
    and "root_index_blob_written_twice local' = root_index_blob_written_twice local"
    and "\<And>operation. root_operation local' = Some operation
           \<Longrightarrow> root_write_ok (root_store shared) (root_metadata shared) operation"
  shows "root_guarantee local' shared'"
  using assms
  by (auto simp: root_guarantee_def roots_not_above_pending_def roots_are_written_data_def
      safe_generation_intact_def)

subsection \<open>The rules\<close>

lemma root_start_write_index_gen_guarantee:
  assumes "root_guarantee local shared"
    and "root_start_write_index_gen repository_data expected local shared local' shared'"
  shows "root_guarantee local' shared'"
proof (rule guarantee_with_operation[OF assms(1)])
  from assms(2) show "root_store shared' = root_store shared" "root_metadata shared' = root_metadata shared"
    "root_written_data local' = root_written_data local"
    "root_claimed_generations local' = root_claimed_generations local"
    "root_index_blob_written_twice local' = root_index_blob_written_twice local"
    by (simp_all add: root_start_write_index_gen_def)
  fix operation
  assume "root_operation local' = Some operation"
  with assms(2) have "operation = Claim_generation repository_data expected"
    by (simp add: root_start_write_index_gen_def)
  with assms(2) show "root_write_ok (root_store shared) (root_metadata shared) operation"
    by (auto simp: root_start_write_index_gen_def references_present_def)
qed

lemma root_set_pending_generation_guarantee:
  assumes "root_guarantee local shared" and "root_set_pending_generation local shared local' shared'"
  shows "root_guarantee local' shared'"
proof -
  from assms(2) obtain repository_data expected new metadata' where
    operation: "root_operation local = Some (Claim_generation repository_data expected)"
    and task: "(new, metadata') = set_pending_generation_task (root_metadata shared)"
    and local': "local' = local\<lparr>
      root_operation           := Some (Ensure_root_exists repository_data expected new),
      root_claimed_generations := insert new (root_claimed_generations local)
    \<rparr>"
    and shared': "shared' = shared\<lparr>root_metadata := metadata'\<rparr>"
    by (auto simp: root_set_pending_generation_def)
  from root_guarantee_operation[OF assms(1) operation, unfolded root_write_ok.simps]
  have
    ok: "expected = generation (root_metadata shared)"
    "references_present (root_store shared) repository_data"
    by blast+
  from assms(1) have ordered: "generations_ordered (root_metadata shared)"
    and above: "roots_not_above_pending local shared"
    and written: "roots_are_written_data local shared"
    and intact: "safe_generation_intact shared"
    and twice: "\<not> root_index_blob_written_twice local"
    by (simp_all add: root_guarantee_def)
  from task have new: "new = pending_generation (root_metadata shared) + 1"
    and metadata': "metadata' = (root_metadata shared)\<lparr>pending_generation := new\<rparr>"
    by (simp_all add: set_pending_generation_task_def)
  from ordered new have "expected < new" using ok(1) by (simp add: generations_ordered_def)
  have "roots_below (root_store shared) new"
    using above new by (auto simp: roots_not_above_pending_def roots_below_def)
  show ?thesis
    unfolding root_guarantee_def
  proof (intro conjI allI impI)
    show "generations_ordered (root_metadata shared')"
      using ordered shared' metadata' new by (simp add: generations_ordered_def)
    show "roots_not_above_pending local' shared'"
      using above shared' local' metadata' new by (auto simp: roots_not_above_pending_def)
    show "roots_are_written_data local' shared'"
      using written shared' local' by (simp add: roots_are_written_data_def)
    show "safe_generation_intact shared'"
      using intact shared' metadata' by (simp add: safe_generation_intact_def)
    show "\<not> root_index_blob_written_twice local'" using twice local' by simp
    fix operation
    assume "root_operation local' = Some operation"
    with local' have op: "operation = Ensure_root_exists repository_data expected new" by simp
    show "root_write_ok (root_store shared') (root_metadata shared') operation"
      unfolding op root_write_ok.simps
      using shared' metadata' \<open>expected < new\<close> \<open>roots_below (root_store shared) new\<close> ok
      by simp
  qed
qed

lemma root_ensure_safe_generation_exists_guarantee:
  assumes "root_guarantee local shared"
    and "root_ensure_safe_generation_exists local shared local' shared'"
  shows "root_guarantee local' shared'"
proof -
  from assms(2) obtain repository_data expected new where
    operation: "root_operation local = Some (Ensure_root_exists repository_data expected new)"
    by (auto simp: root_ensure_safe_generation_exists_def)
  from root_guarantee_operation[OF assms(1) operation, unfolded root_write_ok.simps]
  have ok:
    "expected = generation (root_metadata shared)" "new = pending_generation (root_metadata shared)"
    "expected < new" "roots_below (root_store shared) new"
    "references_present (root_store shared) repository_data"
    by blast+
  from assms(1) have intact: "safe_generation_intact shared"
    by (simp add: root_guarantee_def)
  have present: "expected \<noteq> empty_repo_gen
      \<Longrightarrow> root_store shared (Index_generation_blob expected) \<noteq> None"
    using intact ok(1) by (simp add: safe_generation_intact_def intact_root_present)
  show ?thesis
  proof (rule guarantee_with_operation[OF assms(1)])
    from assms(2) operation have facts: "root_store shared' = root_store shared
                                         \<and> root_metadata shared' = root_metadata shared
                                         \<and> root_written_data local' = root_written_data local
                                         \<and> root_claimed_generations local' = root_claimed_generations local
                                         \<and> root_index_blob_written_twice local' = root_index_blob_written_twice local
                                         \<and> root_operation local' = Some (Write_root_blob
                                                                             repository_data
                                                                             expected
                                                                             new)"
      using present
      by (auto simp: root_ensure_safe_generation_exists_def blob_exists_def split: if_splits)
    from facts show "root_store shared' = root_store shared" "root_metadata shared' = root_metadata shared"
      "root_written_data local' = root_written_data local"
      "root_claimed_generations local' = root_claimed_generations local"
      "root_index_blob_written_twice local' = root_index_blob_written_twice local"
      by simp_all
    from facts have written: "root_operation local' = Some (Write_root_blob
                                                                repository_data
                                                                expected
                                                                new)"
      by simp
    fix operation'
    assume "root_operation local' = Some operation'"
    with written have op: "operation' = Write_root_blob repository_data expected new" by simp
    have "root_write_ok
              (root_store shared)
              (root_metadata shared)
              (Write_root_blob repository_data expected new)"
      unfolding root_write_ok.simps using ok by blast
    then show "root_write_ok (root_store shared) (root_metadata shared) operation'"
      unfolding op .
  qed
qed

lemma root_mark_repo_corrupted_guarantee:
  assumes "root_guarantee local shared" and "root_mark_repo_corrupted local shared local' shared'"
  shows "root_guarantee local' shared'"
proof -
  from assms(2) obtain expected where
    "root_operation local = Some (Mark_root_corrupted expected)"
    by (auto simp: root_mark_repo_corrupted_def)
  from root_guarantee_operation[OF assms(1) this] show ?thesis by simp
qed

lemma root_write_index_blob_guarantee:
  assumes "root_guarantee local shared" and "root_write_index_blob local shared local' shared'"
  shows "root_guarantee local' shared'"
proof -
  from assms(2) obtain repository_data expected new response repository_store' where
    operation: "root_operation local = Some (Write_root_blob repository_data expected new)"
    and blob_write: "(response, repository_store') \<in>
        write_blob
            True
            (Index_generation_blob new)
            (Repository_data_blob repository_data)
            (root_store shared)"
    and local': "local' = local\<lparr>
      root_operation                := (case response of
                                          Write_succeeded \<Rightarrow> Some (Commit_root
                                                                      repository_data
                                                                      expected
                                                                      new)
                                        | Already_exists \<Rightarrow> None),
      root_written_data             := (case response of
                                          Write_succeeded \<Rightarrow> (root_written_data local)(new \<mapsto> repository_data)
                                        | Already_exists \<Rightarrow> root_written_data local),
      root_index_blob_written_twice := (root_index_blob_written_twice local
                                        \<or> response = Already_exists)
    \<rparr>"
    and shared': "shared' = shared\<lparr>root_store := repository_store'\<rparr>"
    by (auto simp: root_write_index_blob_def)
  from root_guarantee_operation[OF assms(1) operation, unfolded root_write_ok.simps]
  have ok:
    "expected = generation (root_metadata shared)" "new = pending_generation (root_metadata shared)"
    "expected < new" "roots_below (root_store shared) new"
    "references_present (root_store shared) repository_data"
    by blast+
  from assms(1) have ordered: "generations_ordered (root_metadata shared)"
    and above: "roots_not_above_pending local shared"
    and written: "roots_are_written_data local shared"
    and intact: "safe_generation_intact shared"
    and twice: "\<not> root_index_blob_written_twice local"
    by (simp_all add: root_guarantee_def)
  from ok(4) have absent: "root_store shared (Index_generation_blob new) = None"
    by (auto simp: roots_below_def)
  from write_blob_create_if_absent_missing[OF blob_write absent]
  have
    response: "response = Write_succeeded"
    and store': "repository_store' = (root_store shared)(Index_generation_blob new \<mapsto> Repository_data_blob repository_data)"
    by simp_all
  have local'': "local' = local\<lparr>
    root_operation    := Some (Commit_root repository_data expected new),
    root_written_data := (root_written_data local)(new \<mapsto> repository_data)
  \<rparr>"
    using local' response twice by simp
  show ?thesis
    unfolding root_guarantee_def
  proof (intro conjI allI impI)
    show "generations_ordered (root_metadata shared')"
      using ordered shared' by simp
    show "roots_not_above_pending local' shared'"
      using above shared' local'' store' ok(2)
      by (auto simp: roots_not_above_pending_def split: if_splits)
    show "roots_are_written_data local' shared'"
      using written shared' local'' store'
      by (auto simp: roots_are_written_data_def split: if_splits)
    show "safe_generation_intact shared'"
      using intact_root_write[of "root_store shared" "generation (root_metadata shared)" new
          "Repository_data_blob repository_data"] intact ok shared' store'
      by (simp add: safe_generation_intact_def)
    show "\<not> root_index_blob_written_twice local'" using twice local'' by simp
    fix operation'
    assume "root_operation local' = Some operation'"
    with local'' have operation': "operation' = Commit_root repository_data expected new" by simp
    show "root_write_ok (root_store shared') (root_metadata shared') operation'"
      using operation' ok shared' store' references_present_root_write by simp
  qed
qed

lemma root_set_safe_generation_guarantee:
  assumes "root_guarantee local shared" and "root_set_safe_generation
                                                 new
                                                 local
                                                 shared
                                                 local'
                                                 shared'"
  shows "root_guarantee local' shared'"
proof -
  from assms(2) obtain repository_data expected metadata' where
    operation: "root_operation local = Some (Commit_root repository_data expected new)"
    and task: "(True, metadata') = set_safe_generation_task expected new (root_metadata shared)"
    and local': "local' = local\<lparr>root_operation := None\<rparr>"
    and shared': "shared' = shared\<lparr>root_metadata := metadata'\<rparr>"
    by (auto simp: root_set_safe_generation_def)
  from root_guarantee_operation[OF assms(1) operation, unfolded root_write_ok.simps]
  have ok:
    "expected = generation (root_metadata shared)" "new = pending_generation (root_metadata shared)"
    "expected < new"
    "root_store shared (Index_generation_blob new) = Some (Repository_data_blob repository_data)"
    "references_present (root_store shared) repository_data"
    by blast+
  from assms(1) have ordered: "generations_ordered (root_metadata shared)"
    and above: "roots_not_above_pending local shared"
    and written: "roots_are_written_data local shared"
    and twice: "\<not> root_index_blob_written_twice local"
    by (simp_all add: root_guarantee_def)
  from task ok have metadata': "metadata' = \<lparr>generation = new, pending_generation = new\<rparr>"
    by (auto simp: set_safe_generation_task_def split: if_splits)
  from ordered ok(1,3) have new_not_empty: "new \<noteq> empty_repo_gen"
    by (simp add: generations_ordered_def empty_repo_gen_def)
  have "safe_generation_intact shared'"
  proof -
    have "repository_data_at (root_store shared) new = Some repository_data"
      using ok(4) new_not_empty by (simp add: repository_data_at_def)
    then show ?thesis
      using ok(5) shared' metadata'
      by (auto simp: safe_generation_intact_def intact_def references_present_def)
  qed
  show ?thesis
    unfolding root_guarantee_def
  proof (intro conjI allI impI)
    show "generations_ordered (root_metadata shared')"
      using ordered ok(1,3) shared' metadata' by (simp add: generations_ordered_def)
    show "roots_not_above_pending local' shared'"
      using above shared' local' metadata' ok(2)
      by (auto simp: roots_not_above_pending_def)
    show "roots_are_written_data local' shared'"
      using written shared' local' by (simp add: roots_are_written_data_def)
    show "safe_generation_intact shared'" by fact
    show "\<not> root_index_blob_written_twice local'" using twice local' by simp
    fix operation'
    assume "root_operation local' = Some operation'"
    with local' show "root_write_ok (root_store shared') (root_metadata shared') operation'" by simp
  qed
qed

subsection \<open>The local-step obligation\<close>

lemma root_step_guarantee:
  assumes "root_guarantee local shared" and "root_protocol_step local shared event local' shared'"
  shows "root_guarantee local' shared'"
  using assms unfolding root_protocol_step_def
  by (auto intro: root_start_write_index_gen_guarantee root_set_pending_generation_guarantee
      root_ensure_safe_generation_exists_guarantee root_mark_repo_corrupted_guarantee
      root_write_index_blob_guarantee root_set_safe_generation_guarantee)

end
