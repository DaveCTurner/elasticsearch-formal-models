theory Wip_Theory
  imports "Snapshots.System_Closure"
begin

context system_obligations
begin

subsection \<open>The blobs a step may newly protect\<close>

definition newly_ok :: "system \<Rightarrow> system \<Rightarrow> blob_name \<Rightarrow> bool"
  where "newly_ok sys sys' blob_name =
    ((\<exists>index shard uuid. held_generation sys' index shard uuid
        \<and> blob_name \<in> generation_blobs (system_store (system_common sys')) index shard uuid)
     \<or> (\<exists>uuid. blob_uuid blob_name = Some uuid \<and> uuid \<notin> chosen_uuids (system_common sys))
     \<or> (\<exists>snapshot_id. blob_derived_snapshot blob_name = Some snapshot_id
          \<and> (snapshot_id \<in> entry_snapshots (system_sip sys) \<or> snapshot_id \<notin> system_created sys)))"

lemma marker_blobs_held:
  assumes "link_markers_exact sys"
    and "blob_name \<in> marker_blobs (system_store (system_common sys)) (system_markers (system_common sys))"
  shows "\<exists>index shard uuid. held_generation sys index shard uuid
           \<and> blob_name \<in> generation_blobs (system_store (system_common sys)) index shard uuid"
proof -
  from marker_blobs_member[OF assms(2)] obtain snapshot_id index shard uuid where
    marker: "Init_marker snapshot_id index shard (Shard_generation uuid) \<in> system_markers (system_common sys)"
    and name: "blob_name = Shard_generation_blob index shard uuid
               \<or> blob_name \<in> blob_children (system_store (system_common sys)) (Shard_generation_blob index shard uuid)"
    by blast
  from assms(1)[unfolded link_markers_exact_def, rule_format, OF marker]
  obtain entry where "entry \<in> set (entries (system_sip sys))"
    and "shards entry (index, shard) = Some (Snapshots_In_Progress.Shard_init (Shard_generation uuid))"
    by blast
  then have "held_generation sys index shard uuid" by (auto simp: held_generation_def shard_held_def)
  moreover from name have "blob_name \<in> generation_blobs (system_store (system_common sys)) index shard uuid"
    by (auto simp: generation_blobs_def)
  ultimately show ?thesis by blast
qed

subsection \<open>A component that does not move keeps its footprint\<close>

lemma shard_protects_unmoved:
  assumes "system_reachable sys" and "system_guarantee sys" and "live_set sys"
    and "system_step participants sys sys'" and "Shard_component \<notin> participants"
  shows "shard_protects (system_shard sys') (shard_view (system_common sys'))
         = shard_protects (system_shard sys) (shard_view (system_common sys))"
proof -
  from others_step_intro[OF assms(1,2,4,5)] have "others_step Shard_component sys sys'" .
  from shard_protects_stable_after_rely[OF shard_environment[OF this assms(3)]]
    system_step_frame_locals[OF assms(4)] assms(5)
  show ?thesis by simp
qed

lemma root_protects_unmoved:
  assumes "system_reachable sys" and "system_guarantee sys"
    and "system_step participants sys sys'" and "Root_component \<notin> participants"
  shows "root_protects (system_root sys') (root_view (system_common sys'))
         = root_protects (system_root sys) (root_view (system_common sys))"
proof -
  from others_step_intro[OF assms(1,2,3,4)] have "others_step Root_component sys sys'" .
  from assms(2) have "root_guarantee (system_root sys) (root_view (system_common sys))"
    by (simp add: system_guarantee_def)
  from root_protects_stable_after_rely[OF root_environment[OF \<open>others_step Root_component sys sys'\<close>] this]
    system_step_frame_locals[OF assms(3)] assms(4)
  show ?thesis by simp
qed

lemma finalize_protects_unmoved:
  assumes "system_reachable sys" and "system_guarantee sys"
    and "system_step participants sys sys'" and "Finalize_component \<notin> participants"
  shows "finalize_protects (system_finalize sys') (finalize_view (system_common sys'))
         = finalize_protects (system_finalize sys) (finalize_view (system_common sys))"
proof -
  from others_step_intro[OF assms(1,2,3,4)] have "others_step Finalize_component sys sys'" .
  from assms(2) have "finalizer_guarantee (system_finalize sys) (finalize_view (system_common sys))"
    by (simp add: system_guarantee_def)
  from finalize_protects_stable_after_rely[OF finalize_environment[OF \<open>others_step Finalize_component sys sys'\<close>] this]
    system_step_frame_locals[OF assms(3)] assms(4)
  show ?thesis by simp
qed

lemma delete_protects_unmoved:
  assumes "system_reachable sys" and "system_guarantee sys"
    and "system_step participants sys sys'" and "Delete_component \<notin> participants"
  shows "delete_protects (system_delete sys') (delete_view (system_common sys'))
         = delete_protects (system_delete sys) (delete_view (system_common sys))"
proof -
  from others_step_intro[OF assms(1,2,3,4)] have "others_step Delete_component sys sys'" .
  from assms(2) have "delete_guarantee (system_delete sys) (delete_view (system_common sys))"
    by (simp add: system_guarantee_def)
  from delete_protects_stable_after_rely[OF delete_environment[OF \<open>others_step Delete_component sys sys'\<close>] this]
    system_step_frame_locals[OF assms(3)] assms(4)
  show ?thesis by simp
qed

lemma restore_protects_unmoved:
  assumes "system_reachable sys" and "system_guarantee sys"
    and "system_step participants sys sys'" and "Restore_component \<notin> participants"
  shows "restore_protects (system_restore sys') (restore_view (system_common sys'))
         = restore_protects (system_restore sys) (restore_view (system_common sys))"
proof -
  from others_step_intro[OF assms(1,2,3,4)] have "others_step Restore_component sys sys'" .
  from restore_protects_stable_after_rely[OF restore_environment[OF this]]
    system_step_frame_locals[OF assms(3)] assms(4)
  show ?thesis by simp
qed

end

end
