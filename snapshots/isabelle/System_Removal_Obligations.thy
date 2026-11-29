theory System_Removal_Obligations
  imports System_Shard_Generation_Links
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
  from live have dropping: "dropping_containers sys" by (simp add: live_set_def)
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

end
