theory System_Live_Indices
  imports System_Generation_Step
begin

section \<open>The indices a finalize or a delete names are live indices\<close>

text \<open>
  The indices that a finalize or a delete names after a step were named before the step: by the
  entries (the results of the snapshot a finalize starts with), by the register (the data both
  read at the generation they expect, which is the register's), or by the operation itself.
\<close>

lemma sip_step_send_finalize_entry:
  assumes "sip_step
               state
               (Some (Send_finalize_request (Finalize_start snapshot_id expected)))
               state'"
  shows "\<exists>entry \<in> set (entries state). snapshot entry = snapshot_id"
  using assms by (cases rule: sip_step.cases) auto

lemma finalizer_step_live:
  assumes "link_finalize_slot sys" and "link_delete_slot sys" and "link_register_safe sys"
    and "link_expected_safe sys" and "link_results sys"
    and "finalizer_step
             (system_finalize sys)
             (finalize_view (system_common sys))
             event
             local'
             shared'"
    and "\<forall>snapshot_id expected. event = Some (Finalize_requested (Finalize_start snapshot_id expected))
           \<longrightarrow> (\<exists>entry \<in> set (entries (system_sip sys)). snapshot entry = snapshot_id)"
  shows "finalize_indices local' \<subseteq> live_indices sys"
proof
  fix index
  assume "index \<in> finalize_indices local'"
  with finalizer_step_indices[OF assms(6)] have
    "index \<in> finalize_indices (system_finalize sys)
     \<or> (\<exists>snapshot_id expected shard. system_finalize sys = None
                                     \<and> event = Some (Finalize_requested (Finalize_start snapshot_id expected))
                                     \<and> finalize_results
                                           (finalize_view (system_common sys))
                                           snapshot_id
                                           (index, shard) \<noteq> None)
     \<or> (\<exists>snapshot_id results expected. system_finalize sys = Some (Read_existing_data
                                                                       snapshot_id
                                                                       results
                                                                       expected)
                                       \<and> index \<in> safe_data_indices (finalize_store (finalize_view (system_common sys))) expected)"
    by blast
  then show "index \<in> live_indices sys"
  proof (elim disjE exE conjE)
    assume "index \<in> finalize_indices (system_finalize sys)"
    then show ?thesis by (simp add: live_indices_def)
  next
    fix snapshot_id expected shard
    assume "event = Some (Finalize_requested (Finalize_start snapshot_id expected))"
      and results: "finalize_results (finalize_view (system_common sys)) snapshot_id (index, shard) \<noteq> None"
    from assms(7) this(1) obtain entry where member: "entry \<in> set (entries (system_sip sys))"
      and named: "snapshot entry = snapshot_id" by blast
    from assms(5) results member named have "shards entry (index, shard) \<noteq> None"
      by (auto simp: link_results_def finalize_view_def)
    with member show ?thesis by (auto simp: live_indices_def entry_indices_def)
  next
    fix snapshot_id results expected
    assume position: "system_finalize sys = Some (Read_existing_data snapshot_id results expected)"
      and "index \<in> safe_data_indices (finalize_store (finalize_view (system_common sys))) expected"
    from expected_is_register_generation(1)[OF assms(1,2,3,4) position] this
    show ?thesis by (simp add: live_indices_def register_indices_def finalize_view_def)
  qed
qed

lemma delete_step_live:
  assumes "link_finalize_slot sys" and "link_delete_slot sys" and "link_register_safe sys"
    and "link_expected_safe sys"
    and "delete_step (system_delete sys) (delete_view (system_common sys)) event local' shared'"
  shows "delete_indices local' \<subseteq> live_indices sys"
proof
  fix index
  assume "index \<in> delete_indices local'"
  with delete_step_indices[OF assms(5)] have
    "index \<in> delete_indices (system_delete sys)
     \<or> (\<exists>targets expected root_blobs. system_delete sys = Some (Read_old_data
                                                                    targets
                                                                    expected
                                                                    root_blobs)
                                      \<and> index \<in> safe_data_indices (delete_store (delete_view (system_common sys))) expected)"
    by blast
  then show "index \<in> live_indices sys"
  proof (elim disjE exE conjE)
    assume "index \<in> delete_indices (system_delete sys)"
    then show ?thesis by (simp add: live_indices_def)
  next
    fix targets expected root_blobs
    assume position: "system_delete sys = Some (Read_old_data targets expected root_blobs)"
      and "index \<in> safe_data_indices (delete_store (delete_view (system_common sys))) expected"
    from expected_is_register_generation(2)[OF assms(1,2,3,4) position] this
    show ?thesis by (simp add: live_indices_def register_indices_def delete_view_def)
  qed
qed

end
