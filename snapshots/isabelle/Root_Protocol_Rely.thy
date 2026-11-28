theory Root_Protocol_Rely
  imports Root_Protocol_Contract
begin

section \<open>The environment keeps the root protocol's guarantee\<close>

text \<open>
  The environment obligation of the framework: any step that satisfies the rely keeps the guarantee,
  whether or not the state is reachable. The rely says what survives: nothing is replaced, the
  roots from the safe generation up and the blobs the safe data and the write in flight reach are
  not removed, the register and the root blobs are untouched. The lemmas below turn that into
  statements about the reference graph.
\<close>

subsection \<open>The reference graph under the rely\<close>

lemma referenced_blobs_reachable:
  "referenced_blobs repository_data \<subseteq> reachable_blobs repository_store repository_data"
  by (auto simp: reachable_blobs_def blob_closure_def)

text \<open>
  The closure of the reference graph from the data depends on the store only through the content
  of the blobs the data references directly: the blobs below them name data blobs, and the data
  blobs name nothing.
\<close>

lemma reachable_blobs_same:
  assumes "\<forall>blob_name \<in> referenced_blobs repository_data.
             repository_store' blob_name = repository_store blob_name"
  shows "reachable_blobs repository_store' repository_data
         = reachable_blobs repository_store repository_data"
proof -
  have children: "(\<Union>root \<in> referenced_blobs repository_data. blob_children repository_store' root)
                  = (\<Union>root \<in> referenced_blobs repository_data. blob_children repository_store root)"
  proof (rule SUP_cong[OF refl])
    fix root
    assume "root \<in> referenced_blobs repository_data"
    with assms have "repository_store' root = repository_store root" by blast
    then show "blob_children repository_store' root = blob_children repository_store root"
      by (cases root) (simp_all add: blob_children_def)
  qed
  with assms show ?thesis
    by (auto simp: reachable_blobs_def blob_closure_def)
qed

lemma kept_content:
  assumes "rely_blobs_write_once shared shared'"
    and "root_store shared blob_name \<noteq> None"
    and "root_store shared' blob_name \<noteq> None"
  shows "root_store shared' blob_name = root_store shared blob_name"
  using assms by (auto simp: rely_blobs_write_once_def)

text \<open>
  Data whose references are present, and whose references the environment does not remove,
  still has the same references and they are still present.
\<close>

lemma reachable_stays:
  assumes "references_present (root_store shared) repository_data"
    and "rely_blobs_write_once shared shared'"
    and "\<forall>blob_name \<in> reachable_blobs (root_store shared) repository_data.
           root_store shared blob_name \<noteq> None \<longrightarrow> root_store shared' blob_name \<noteq> None"
  shows "reachable_blobs (root_store shared') repository_data
           = reachable_blobs (root_store shared) repository_data
         \<and> references_present (root_store shared') repository_data"
proof -
  have present: "\<forall>blob_name \<in> reachable_blobs (root_store shared) repository_data.
                   root_store shared blob_name \<noteq> None"
    using assms(1) by (auto simp: references_present_def present_blobs_def)
  have "\<forall>blob_name \<in> referenced_blobs repository_data.
          root_store shared' blob_name = root_store shared blob_name"
    using referenced_blobs_reachable present assms(2,3) kept_content by blast
  from reachable_blobs_same[OF this] have same: "reachable_blobs (root_store shared') repository_data
                                                   = reachable_blobs (root_store shared) repository_data" .
  have "reachable_blobs (root_store shared') repository_data \<subseteq> present_blobs (root_store shared')"
    using same present assms(3) by (auto simp: present_blobs_def)
  with same show ?thesis by (simp add: references_present_def)
qed

subsection \<open>The safe generation stays intact\<close>

lemma root_blob_data:
  assumes "repository_data_at repository_store root_generation = Some repository_data"
    and "root_generation \<noteq> empty_repo_gen"
  shows "repository_store (Index_generation_blob root_generation) = Some (Repository_data_blob repository_data)"
  using assms by (auto simp: repository_data_at_def split: option.splits blob_content.splits)

lemma safe_generation_intact_after_rely:
  assumes "safe_generation_intact shared" and "root_rely local shared shared'"
  shows "safe_generation_intact shared'"
proof (cases "generation (root_metadata shared) = empty_repo_gen")
  case True
  with assms(2) show ?thesis
    by (simp add: safe_generation_intact_def root_rely_def rely_register_unchanged_def
        intact_empty_repo_gen)
next
  case False
  from assms(2) have register: "root_metadata shared' = root_metadata shared"
    and once: "rely_blobs_write_once shared shared'"
    and roots: "rely_roots_stay shared shared'"
    and safe: "rely_safe_data_stays shared shared'"
    by (simp_all add: root_rely_def rely_register_unchanged_def)
  let ?root_generation = "generation (root_metadata shared)"
  from assms(1) obtain repository_data where
    data: "repository_data_at (root_store shared) ?root_generation = Some repository_data"
    and refs: "references_present (root_store shared) repository_data"
    by (auto simp: safe_generation_intact_def intact_def references_present_def)
  from root_blob_data[OF data False] have blob:
    "root_store shared (Index_generation_blob ?root_generation) = Some (Repository_data_blob repository_data)" .
  from roots blob have "root_store shared' (Index_generation_blob ?root_generation) \<noteq> None"
    by (auto simp: rely_roots_stay_def)
  from kept_content[OF once _ this] blob have blob':
    "root_store shared' (Index_generation_blob ?root_generation) = Some (Repository_data_blob repository_data)"
    by simp
  from safe data have "\<forall>blob_name \<in> reachable_blobs (root_store shared) repository_data.
                         root_store shared blob_name \<noteq> None \<longrightarrow> root_store shared' blob_name \<noteq> None"
    by (simp add: rely_safe_data_stays_def safe_generation_blobs_def)
  from reachable_stays[OF refs once this] have
    "references_present (root_store shared') repository_data" by simp
  with blob' False register show ?thesis
    by (simp add: safe_generation_intact_def intact_def repository_data_at_def references_present_def)
qed

subsection \<open>The write in flight\<close>

lemma root_write_ok_after_rely:
  assumes "root_write_ok (root_store shared) (root_metadata shared) operation"
    and "root_operation local = Some operation"
    and "root_rely local shared shared'"
  shows "root_write_ok (root_store shared') (root_metadata shared') operation"
proof -
  from assms(3) have register: "root_metadata shared' = root_metadata shared"
    and unwritten: "rely_roots_unwritten shared shared'"
    and once: "rely_blobs_write_once shared shared'"
    and roots: "rely_roots_stay shared shared'"
    and refs: "rely_references_stay local shared shared'"
    by (simp_all add: root_rely_def rely_register_unchanged_def)
  have below: "\<And>bound. roots_below (root_store shared) bound \<Longrightarrow> roots_below (root_store shared') bound"
    using unwritten unfolding roots_below_def rely_roots_unwritten_def by metis
  have references: "\<And>repository_data. root_write_data operation = Some repository_data
      \<Longrightarrow> references_present (root_store shared) repository_data
      \<Longrightarrow> references_present (root_store shared') repository_data"
    using refs assms(2) reachable_stays[OF _ once] by (auto simp: rely_references_stay_def)
  show ?thesis
  proof (cases operation)
    case (Claim_generation repository_data expected)
    with assms(1) register references show ?thesis by simp
  next
    case (Ensure_root_exists repository_data expected new)
    with assms(1) register references below show ?thesis by auto
  next
    case (Mark_root_corrupted expected)
    with assms(1) show ?thesis by simp
  next
    case (Write_root_blob repository_data expected new)
    with assms(1) register references below show ?thesis by auto
  next
    case (Commit_root repository_data expected new)
    from assms(1)[unfolded Commit_root root_write_ok.simps]
    have
      ordered: "expected = generation (root_metadata shared)" "expected < new"
      and blob: "root_store shared (Index_generation_blob new)
                 = Some (Repository_data_blob repository_data)"
      and refs: "references_present (root_store shared) repository_data"
      by blast+
    from roots blob ordered have "root_store shared' (Index_generation_blob new) \<noteq> None"
      by (auto simp: rely_roots_stay_def)
    from kept_content[OF once _ this] blob have blob':
      "root_store shared' (Index_generation_blob new) = Some (Repository_data_blob repository_data)"
      by simp
    from references[of repository_data] Commit_root refs
    have refs':
      "references_present (root_store shared') repository_data" by simp
    from assms(1)[unfolded Commit_root root_write_ok.simps]
    show ?thesis
      unfolding Commit_root root_write_ok.simps register using blob' refs' by blast
  qed
qed

subsection \<open>The environment obligation\<close>

lemma root_guarantee_after_rely:
  assumes "root_guarantee local shared" and "root_rely local shared shared'"
  shows "root_guarantee local shared'"
proof -
  from assms(2) have register: "root_metadata shared' = root_metadata shared"
    and unwritten: "rely_roots_unwritten shared shared'"
    and once: "rely_blobs_write_once shared shared'"
    by (simp_all add: root_rely_def rely_register_unchanged_def)
  have present: "\<And>root_generation. root_store shared' (Index_generation_blob root_generation) \<noteq> None
      \<Longrightarrow> root_store shared (Index_generation_blob root_generation) \<noteq> None"
    using unwritten by (auto simp: rely_roots_unwritten_def)
  from assms(1) have ordered: "generations_ordered (root_metadata shared)"
    and above: "roots_not_above_pending local shared"
    and written: "roots_are_written_data local shared"
    and intact: "safe_generation_intact shared"
    and twice: "\<not> root_index_blob_written_twice local"
    by (simp_all add: root_guarantee_def)
  have "roots_not_above_pending local shared'"
    using above register present by (auto simp: roots_not_above_pending_def)
  moreover have "roots_are_written_data local shared'"
  proof -
    have "\<And>root_generation content.
            root_store shared' (Index_generation_blob root_generation) = Some content
            \<Longrightarrow> root_store shared (Index_generation_blob root_generation) = Some content"
    proof -
      fix root_generation content
      assume new: "root_store shared' (Index_generation_blob root_generation) = Some content"
      with present have old: "root_store shared (Index_generation_blob root_generation) \<noteq> None" by simp
      from kept_content[OF once old] new show
        "root_store shared (Index_generation_blob root_generation) = Some content" by simp
    qed
    with written show ?thesis by (auto simp: roots_are_written_data_def)
  qed
  moreover have "\<forall>operation. root_operation local = Some operation
      \<longrightarrow> root_write_ok (root_store shared') (root_metadata shared') operation"
    using assms root_write_ok_after_rely root_guarantee_operation by blast
  moreover have "safe_generation_intact shared'"
    using safe_generation_intact_after_rely[OF intact assms(2)] .
  ultimately show ?thesis
    using ordered twice register by (simp add: root_guarantee_def)
qed

end
