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


lemma generation_blobs_extends:
  assumes "store_extends repository_store repository_store'"
    and "repository_store (Shard_generation_blob index shard uuid) \<noteq> None"
  shows "generation_blobs repository_store' index shard uuid
           = generation_blobs repository_store index shard uuid"
  using assms by (simp add: generation_blobs_def blob_children_def store_extends_def)

lemma generation_ok_removed:
  assumes "shard_generation_blob_ok repository_store index shard uuid"
    and "removed \<notin> generation_blobs repository_store index shard uuid"
  shows "shard_generation_blob_ok (repository_store(removed := None)) index shard uuid"
    and "generation_blobs (repository_store(removed := None)) index shard uuid
           = generation_blobs repository_store index shard uuid"
proof -
  from assms(1) obtain entries where
    content: "repository_store (Shard_generation_blob index shard uuid) = Some (Shard_generation_content entries)"
    and present: "stored_data_blobs index shard (listed_files entries) \<subseteq> present_blobs repository_store"
    by (auto simp: shard_generation_blob_ok_def)
  from assms(2) have other: "removed \<noteq> Shard_generation_blob index shard uuid"
    by (simp add: generation_blobs_def)
  have children: "stored_data_blobs index shard (listed_files entries)
        \<subseteq> generation_blobs repository_store index shard uuid"
    using content by (auto simp: generation_blobs_def blob_children_def)
  show "shard_generation_blob_ok (repository_store(removed := None)) index shard uuid"
    using content present children assms(2) other
    by (auto simp: shard_generation_blob_ok_def present_blobs_def)
  show "generation_blobs (repository_store(removed := None)) index shard uuid
           = generation_blobs repository_store index shard uuid"
    using content other by (simp add: generation_blobs_def blob_children_def)
qed


text \<open>The closure of a generation that a shard record is about to report is protected.\<close>

lemma report_generation_protected:
  assumes "system_shard sys (index, shard) = Some (Report_result snapshot_id index shard uuid)"
  shows "generation_blobs (system_store (system_common sys)) index shard uuid
           \<subseteq> system_protected (removal_shared_of sys)"
proof -
  have "record_relied_blobs (shard_store (shard_view (system_common sys)))
          (Report_result snapshot_id index shard uuid)
        \<subseteq> shard_protects (system_shard sys) (shard_view (system_common sys))"
    using shard_protects_record[of "system_shard sys" "(index, shard)" _ "shard_view (system_common sys)", OF assms] by simp
  then show ?thesis
    by (auto simp: system_protected_views generation_blobs_def shard_view_def)
qed

lemma delete_generation_protected:
  assumes "system_delete sys = Some (Report_deleted run rewrite_map new_data published removals)"
    and "shard_generations new_data index shard = Some (Shard_generation uuid)"
  shows "generation_blobs (system_store (system_common sys)) index shard uuid
           \<subseteq> system_protected (removal_shared_of sys)"
proof -
  have root: "Shard_generation_blob index shard uuid \<in> referenced_blobs new_data"
    using assms(2) by (auto simp: referenced_blobs_def shard_generation_blobs_def)
  have "generation_blobs (system_store (system_common sys)) index shard uuid
          \<subseteq> reachable_blobs (system_store (system_common sys)) new_data"
    using root by (auto simp: generation_blobs_def reachable_blobs_def blob_closure_def)
  also have "\<dots> \<subseteq> delete_protects (system_delete sys) (delete_view (system_common sys))"
    using assms(1)
    by (auto simp: delete_protects_def delete_position_footprint_def delete_view_def)
  finally show ?thesis by (auto simp: system_protected_views)
qed

lemma held_step:
  assumes "system_step participants sys sys'" and "held_generation sys' index shard uuid"
  shows "held_generation sys index shard uuid
         \<or> (\<exists>snapshot_id. system_shard sys (index, shard)
                          = Some (Report_result snapshot_id index shard uuid))
         \<or> (\<exists>run rewrite_map new_data published removals.
               system_delete sys = Some (Report_deleted run rewrite_map new_data published removals)
               \<and> shard_generations new_data index shard = Some (Shard_generation uuid))"
proof (cases "system_sip sys' = system_sip sys")
  case True
  with assms(2) show ?thesis by (simp add: held_generation_def)
next
  case False
  from system_step_sip_generations[OF assms(1) False] obtain event where
    step: "sip_step (system_sip sys) event (system_sip sys')"
    and report: "\<forall>snapshot_id index shard generation.
        event = Some (Receive_shard_result
                        (Shard_snapshot_result snapshot_id index shard (Shard_snapshot_success generation)))
        \<longrightarrow> (\<exists>uuid. generation = Shard_generation uuid
                  \<and> system_shard sys (index, shard) = Some (Report_result snapshot_id index shard uuid)
                  \<and> system_shard sys' = (system_shard sys)((index, shard) := None)
                  \<and> chosen_uuids (system_common sys') = chosen_uuids (system_common sys))"
    and deleted: "\<forall>generation new_shard_generations.
        event = Some (Receive_delete_done generation new_shard_generations)
        \<longrightarrow> (\<exists>run rewrite_map new_data removals.
               system_delete sys = Some (Report_deleted run rewrite_map new_data generation removals)
               \<and> new_shard_generations = delete_done_shard_generations new_data)"
    by blast
  have "shard_held (system_sip sys') (index, shard) (Shard_generation uuid)"
    using assms(2) by (simp add: held_generation_def)
  from sip_step_held[OF step this] have
    "shard_held (system_sip sys) (index, shard) (Shard_generation uuid)
     \<or> (\<exists>snapshot_id index' shard'. event = Some (Receive_shard_result
          (Shard_snapshot_result snapshot_id index' shard' (Shard_snapshot_success (Shard_generation uuid))))
          \<and> (index, shard) = (index', shard'))
     \<or> (\<exists>generation news. event = Some (Receive_delete_done generation news)
          \<and> news (index, shard) = Shard_generation uuid)"
    by blast
  then show ?thesis
  proof (elim disjE exE conjE)
    assume "shard_held (system_sip sys) (index, shard) (Shard_generation uuid)"
    then show ?thesis by (simp add: held_generation_def)
  next
    fix snapshot_id index' shard'
    assume "event = Some (Receive_shard_result
          (Shard_snapshot_result snapshot_id index' shard' (Shard_snapshot_success (Shard_generation uuid))))"
      and "(index, shard) = (index', shard')"
    with report show ?thesis by auto
  next
    fix generation news
    assume ev: "event = Some (Receive_delete_done generation news)"
      and held: "news (index, shard) = Shard_generation uuid"
    from deleted ev obtain run rewrite_map new_data removals where
      "system_delete sys = Some (Report_deleted run rewrite_map new_data generation removals)"
      and "news = delete_done_shard_generations new_data" by blast
    with held show ?thesis
      by (auto simp: delete_done_shard_generations_def split: option.splits)
  qed
qed

end
