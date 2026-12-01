theory System_Removal_Obligations
  imports "System_Confinement" "System_Success_Blobs"
begin

section \<open>The rely obligations of the removal tails that follow from the live set\<close>

text \<open>
  A container that a removal has still to list is not a live index (the clause for the dropping
  containers). A step writes a new blob only into the container of an index that is live before the
  step, so no step writes into a container that a removal has left.
\<close>

lemma obligation_removal_containers_unwritten:
  "\<lbrakk> live_set sys; others_step Removal_component sys sys' \<rbrakk> \<Longrightarrow>
     system_removal.rely_removal_containers_unwritten
         (system_removal sys)
         (removal_shared_of sys)
         (removal_shared_of sys')"
proof -
  assume live: "live_set sys" and others: "others_step Removal_component sys sys'"
  from others obtain participants where guarantee: "system_guarantee sys"
    and step: "system_step participants sys sys'" by (auto simp: others_step_def)
  from live have dropping: "dropping_containers sys" by (simp add: live_set_def live_set_held_def live_set_base_def)
  show ?thesis unfolding system_removal.rely_removal_containers_unwritten_def
  proof (intro allI impI)
    fix key tail_record blob_name
    assume tail_record: "removal_records (system_removal sys) key = Some tail_record"
      and in_container: "blob_name \<in> blobs_in_containers (removal_containers_left tail_record)"
      and absent: "removal_store (removal_shared_of sys) blob_name = None"
    show "removal_store (removal_shared_of sys') blob_name = None"
    proof (rule ccontr)
      assume present': "removal_store (removal_shared_of sys') blob_name \<noteq> None"
      from in_container obtain index where index: "index \<in> removal_containers_left tail_record"
        and indexed: "blob_index blob_name = Some index" by (auto simp: blobs_in_containers_def)
      from tail_record index have "index \<in> dropping sys"
        by (auto simp: dropping_def removal_left_def ran_def)
      with dropping have not_live: "index \<notin> live_indices sys" by (simp add: dropping_containers_def)
      from system_step_new_blob_live[OF guarantee step _ _ indexed] absent present'
      have "index \<in> live_indices sys" by (simp add: removal_shared_of_def)
      with not_live show False by blast
    qed
  qed
qed

text \<open>
  The containers a delete lists for removal are dropped indices (the clause for the dropping
  containers), so no blob of theirs is protected (lemma P).
\<close>

lemma obligation_removal_delete_list_containers:
  assumes "system_guarantee sys" and "live_set sys"
    and "system_delete sys = Some (Emit_removal_list run rewrite_map new_data published removals)"
  shows "container_blobs (system_store (system_common sys)) (snd removals)
           \<inter> system_protected (removal_shared_of sys) = {}"
proof (rule ccontr)
  assume "container_blobs (system_store (system_common sys)) (snd removals)
            \<inter> system_protected (removal_shared_of sys) \<noteq> {}"
  then obtain blob_name where listed: "blob_name \<in> container_blobs (system_store (system_common sys)) (snd removals)"
    and protected: "blob_name \<in> system_protected (removal_shared_of sys)" by blast
  from listed obtain index where index: "index \<in> snd removals" and indexed: "blob_index blob_name = Some index"
    by (auto simp: container_blobs_def blobs_in_containers_def)
  from assms(1) have shard: "shard_guarantee (system_shard sys) (shard_view (system_common sys))"
    and restore: "restore_guarantee (system_restore sys) (restore_view (system_common sys))"
    by (simp_all add: system_guarantee_def)
  from assms(2) have base: "live_set_base sys" by (simp add: live_set_def live_set_held_def)
  from protected_blob_index_live[OF shard restore base protected indexed]
  have "index \<in> live_indices sys" .
  moreover from index assms(3) have "index \<in> dropping sys"
    by (simp add: dropping_def delete_dropped_def)
  moreover from assms(2) have "dropping_containers sys" by (simp add: live_set_def live_set_held_def live_set_base_def)
  ultimately show False by (simp add: dropping_containers_def)
qed

end
