theory Wip_Theory
  imports "Snapshots.System_Closure" "Snapshots.Snapshots_In_Progress_Held"
begin

section \<open>The generations the master holds\<close>

definition held_generation :: "system \<Rightarrow> index_id \<Rightarrow> shard_id \<Rightarrow> uuid \<Rightarrow> bool"
  where "held_generation sys index shard uuid =
    shard_held (system_sip sys) (index, shard) (Shard_generation uuid)"

definition generation_blobs :: "repository_blob_store \<Rightarrow> index_id \<Rightarrow> shard_id \<Rightarrow> uuid \<Rightarrow> blob_name set"
  where "generation_blobs repository_store index shard uuid =
    insert (Shard_generation_blob index shard uuid)
      (blob_children repository_store (Shard_generation_blob index shard uuid))"

lemma system_step_store_removed:
  assumes "system_guarantee sys" and "system_step participants sys sys'"
  shows "store_extends (system_store (system_common sys)) (system_store (system_common sys'))
         \<or> (\<exists>removed key entry.
               removal_records (system_removal sys) key = Some entry
               \<and> removed \<in> removal_blobs_left entry
               \<and> system_store (system_common sys')
                   = (system_store (system_common sys))(removed := None))"
proof -
  from assms(1) have shard_g: "shard_guarantee (system_shard sys) (shard_view (system_common sys))"
    and finalize_g: "finalizer_guarantee (system_finalize sys) (finalize_view (system_common sys))"
    and delete_g: "delete_guarantee (system_delete sys) (delete_view (system_common sys))"
    by (simp_all add: system_guarantee_def)
  from system_step_writer[OF assms(2)] show ?thesis
  proof (elim disjE)
    assume "system_common sys' = system_common sys"
    then show ?thesis by (simp add: store_extends_refl)
  next
    assume "marker_published sys sys'"
    then show ?thesis by (auto simp: marker_published_def store_extends_refl)
  next
    assume "shard_writes participants sys sys'"
    then obtain event shared_after results where
      step': "shard_snapshotter_step (system_shard sys) (shard_view (system_common sys)) event
         (system_shard sys') shared_after"
      and "system_common sys' = (shard_inject shared_after (system_common sys))\<lparr>system_results := results\<rparr>"
      by (auto simp: shard_writes_def)
    with shard_step_store(1)[OF shard_g step'] show ?thesis
      by (auto simp: shard_inject_def shard_view_def)
  next
    assume "root_writes participants sys sys'"
    then obtain event shared_after where
      step': "root_protocol_step (system_root sys) (root_view (system_common sys)) event
         (system_root sys') shared_after"
      and "system_common sys' = root_inject shared_after (system_common sys)"
      by (auto simp: root_writes_def)
    from root_step_store[OF step'] show ?thesis
    proof
      assume "root_store shared_after = root_store (root_view (system_common sys))"
      with \<open>system_common sys' = _\<close> show ?thesis
        by (simp add: root_inject_def root_view_def store_extends_refl)
    next
      assume "\<exists>root_generation content.
        root_store (root_view (system_common sys)) (Index_generation_blob root_generation) = None
        \<and> root_store shared_after = (root_store (root_view (system_common sys)))
              (Index_generation_blob root_generation \<mapsto> content)"
      with \<open>system_common sys' = _\<close> show ?thesis
        by (auto simp: root_inject_def root_view_def intro: store_extends_write)
    qed
  next
    assume "finalize_writes participants sys sys'"
    then obtain event shared_after where
      step': "finalizer_step (system_finalize sys) (finalize_view (system_common sys)) event
         (system_finalize sys') shared_after"
      and "system_common sys' = finalize_inject shared_after (system_common sys)"
      by (auto simp: finalize_writes_def)
    with finalizer_step_store(1)[OF finalize_g step'] show ?thesis
      by (auto simp: finalize_inject_def finalize_view_def)
  next
    assume "delete_writes participants sys sys'"
    then obtain event shared_after where
      step': "delete_step (system_delete sys) (delete_view (system_common sys)) event
         (system_delete sys') shared_after"
      and "system_common sys' = delete_inject shared_after (system_common sys)"
      by (auto simp: delete_writes_def)
    with delete_step_store(1)[OF delete_g step'] show ?thesis
      by (auto simp: delete_inject_def delete_view_def)
  next
    assume "removal_writes participants sys sys'"
    then obtain event shared_after where
      step': "system_removal.removal_step (system_removal sys) (removal_shared_of sys) event
         (system_removal sys') shared_after"
      and "system_common sys' = removal_inject shared_after (system_common sys)"
      by (auto simp: removal_writes_def)
    from step' show ?thesis
    proof (cases rule: system_removal.removal_step_cases)
      case (create blobs containers)
      then show ?thesis using \<open>system_common sys' = _\<close>
        by (auto simp: system_removal.removal_create_record_def removal_inject_def
            removal_shared_of_def store_extends_refl)
    next
      case (remove key removed)
      from remove(2) obtain entry where
        "removal_records (system_removal sys) key = Some entry"
        and "removed \<in> removal_blobs_left entry"
        and "shared_after = (removal_shared_of sys)
               \<lparr>removal_store := (removal_store (removal_shared_of sys))(removed := None)\<rparr>"
        by (rule system_removal.removal_remove_blob_effect)
      with \<open>system_common sys' = _\<close> show ?thesis
        by (auto simp: removal_inject_def removal_shared_of_def)
    next
      case (list_container key container)
      then show ?thesis using \<open>system_common sys' = _\<close>
        by (auto simp: system_removal.removal_list_container_def removal_inject_def
            removal_shared_of_def store_extends_refl dest: list_blobs_by_prefix_store)
    next
      case (finish key)
      then show ?thesis using \<open>system_common sys' = _\<close>
        by (auto simp: system_removal.removal_finish_record_def removal_inject_def
            removal_shared_of_def store_extends_refl)
    qed
  next
    assume "restore_writes participants sys sys'"
    then obtain event shared_after where
      step': "restore_step (system_restore sys) (restore_view (system_common sys)) event
         (system_restore sys') shared_after"
      and "system_common sys' = restore_inject shared_after (system_common sys)"
      by (auto simp: restore_writes_def)
    from restore_step_shared[OF step'] have "shared_after = restore_view (system_common sys)" by simp
    with \<open>system_common sys' = _\<close> show ?thesis
      by (auto simp: restore_inject_def restore_view_def store_extends_refl)
  qed
qed

end
