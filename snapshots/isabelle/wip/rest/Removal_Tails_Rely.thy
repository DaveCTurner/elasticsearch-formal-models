theory Removal_Tails_Rely
  imports Removal_Tails_Contract
begin

section \<open>The environment keeps the removal tails' guarantee\<close>

text \<open>
  The environment obligation of the framework: any step that satisfies the rely keeps the guarantee,
  whether or not the state is reachable. The two local clauses mention only the local state, which an
  environment step leaves alone. The mixed clause (nothing a record can still remove is protected)
  is what the three conjuncts of the rely say: the blobs left do not become protected, the present
  blobs of a container that has not been listed do not become protected, and no new blob appears in
  such a container, so that the blobs present afterwards were present before.
\<close>

context removal_tails
begin

lemma container_blobs_after_rely:
  assumes unwritten: "rely_removal_containers_unwritten local shared shared'"
    and has_record: "removal_records local key = Some entry"
    and member: "blob_name \<in> container_blobs (removal_store shared') (removal_containers_left entry)"
  shows "blob_name \<in> container_blobs (removal_store shared) (removal_containers_left entry)"
proof -
  from member have inside: "blob_name \<in> blobs_in_containers (removal_containers_left entry)"
    and present: "removal_store shared' blob_name \<noteq> None"
    by (simp_all add: container_blobs_def)
  have "removal_store shared blob_name \<noteq> None"
  proof
    assume absent: "removal_store shared blob_name = None"
    from unwritten has_record inside absent present
    show False
      by (auto simp: rely_removal_containers_unwritten_def)
  qed
  with inside show ?thesis by (simp add: container_blobs_def)
qed

lemma removal_unprotected_after_rely:
  assumes unprotected: "removal_unprotected local shared"
    and rely: "removal_rely local shared shared'"
  shows "removal_unprotected local shared'"
  unfolding removal_unprotected_def
proof (intro allI impI)
  fix key entry
  assume has_record: "removal_records local key = Some entry"
  from unprotected has_record
  have blobs_left: "removal_blobs_left entry \<inter> protected_blobs shared = {}"
    and in_containers: "container_blobs (removal_store shared) (removal_containers_left entry)
                          \<inter> protected_blobs shared = {}"
    by (auto simp: removal_unprotected_def)
  from rely have listed: "rely_removal_listed_blobs_unprotected local shared shared'"
    and kept: "rely_removal_container_blobs_unprotected local shared shared'"
    and unwritten: "rely_removal_containers_unwritten local shared shared'"
    by (simp_all add: removal_rely_def)
  show "removal_blobs_left entry \<inter> protected_blobs shared' = {}
        \<and> container_blobs (removal_store shared') (removal_containers_left entry)
            \<inter> protected_blobs shared' = {}"
  proof (intro conjI)
    show "removal_blobs_left entry \<inter> protected_blobs shared' = {}"
      using listed has_record blobs_left by (auto simp: rely_removal_listed_blobs_unprotected_def)
  next
    show "container_blobs (removal_store shared') (removal_containers_left entry)
            \<inter> protected_blobs shared' = {}"
    proof (rule equals0I)
      fix blob_name
      assume "blob_name \<in> container_blobs (removal_store shared') (removal_containers_left entry)
                \<inter> protected_blobs shared'"
      then have member: "blob_name \<in> container_blobs (removal_store shared') (removal_containers_left entry)"
        and protected: "blob_name \<in> protected_blobs shared'"
        by auto
      from container_blobs_after_rely[OF unwritten has_record member]
      have "blob_name \<in> container_blobs (removal_store shared) (removal_containers_left entry)" .
      with in_containers have "blob_name \<notin> protected_blobs shared" by blast
      with kept has_record \<open>blob_name \<in> container_blobs (removal_store shared) (removal_containers_left entry)\<close>
        protected show False
        by (auto simp: rely_removal_container_blobs_unprotected_def)
    qed
  qed
qed

text \<open>The environment obligation: a step that satisfies the rely keeps the guarantee.\<close>

lemma removal_guarantee_after_rely:
  assumes "removal_guarantee local shared" and "removal_rely local shared shared'"
  shows "removal_guarantee local shared'"
proof -
  from assms(1) have "removal_unprotected local shared" by (simp add: removal_guarantee_def)
  from removal_unprotected_after_rely[OF this assms(2)] assms(1)
  show ?thesis
    by (simp add: removal_guarantee_def)
qed

end

end
