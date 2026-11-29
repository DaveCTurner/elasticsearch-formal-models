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


subsection \<open>The shard snapshotter\<close>

lemma shard_alone_new:
  assumes guarantee: "system_guarantee sys" and live: "live_set sys" and live': "live_set sys'"
    and step: "shard_snapshotter_step (system_shard sys) (shard_view (system_common sys)) None
                 (system_shard sys') shared'"
    and common: "system_common sys' = shard_inject shared' (system_common sys)"
    and sip: "system_sip sys' = system_sip sys"
    and member: "blob_name \<in> shard_protects (system_shard sys') (shard_view (system_common sys'))"
  shows "blob_name \<in> shard_protects (system_shard sys) (shard_view (system_common sys))
         \<or> newly_ok sys sys' blob_name"
proof -
  from guarantee have shard_g: "shard_guarantee (system_shard sys) (shard_view (system_common sys))"
    by (simp add: system_guarantee_def)
  have view': "shard_view (system_common sys') = shared'" by (simp add: common shard_view_inject)
  have m: "blob_name \<in> shard_protects (system_shard sys') shared'" using member by (simp add: view')
  have store': "system_store (system_common sys') = shard_store shared'"
    by (simp add: common shard_inject_def)
  have chosen: "chosen_uuids (system_common sys) = chosen_uuids (shard_view (system_common sys))"
    by (simp add: shard_view_def)
  from step have cases: "start_shard_snapshot (system_shard sys) (shard_view (system_common sys)) (system_shard sys') shared'
      \<or> read_shard_generation_blob (system_shard sys) (shard_view (system_common sys)) (system_shard sys') shared'
      \<or> write_generation_blob (system_shard sys) (shard_view (system_common sys)) (system_shard sys') shared'
      \<or> upload_data_blob (system_shard sys) (shard_view (system_common sys)) (system_shard sys') shared'
      \<or> write_shard_level_snapshot_blob (system_shard sys) (shard_view (system_common sys)) (system_shard sys') shared'"
    by (simp add: shard_snapshotter_step_def)
  from cases show ?thesis
  proof (elim disjE)
    assume start: "start_shard_snapshot (system_shard sys) (shard_view (system_common sys)) (system_shard sys') shared'"
    then obtain snapshot index shard previous where none: "system_shard sys (index, shard) = None"
      and update: "system_shard sys' = (system_shard sys)((index, shard) \<mapsto> shard_start_position snapshot index shard previous)"
      and same: "shared' = shard_view (system_common sys)"
      by (auto simp: start_shard_snapshot_def)
    from member have "blob_name \<in> shard_protects (system_shard sys) shared'
         \<union> record_relied_blobs (shard_store shared') (shard_start_position snapshot index shard previous)"
      using shard_protects_insert[where records = "system_shard sys" and key = "(index, shard)"
          and operation = "shard_start_position snapshot index shard previous" and shared = shared', OF none]
        update view'
      by simp
    with same have "blob_name \<in> shard_protects (system_shard sys) (shard_view (system_common sys))
         \<or> blob_name \<in> record_relied_blobs (shard_store shared') (shard_start_position snapshot index shard previous)"
      by blast
    then show ?thesis
    proof
      assume "blob_name \<in> shard_protects (system_shard sys) (shard_view (system_common sys))"
      then show ?thesis by blast
    next
      assume relied: "blob_name \<in> record_relied_blobs (shard_store shared') (shard_start_position snapshot index shard previous)"
      show ?thesis
      proof (cases previous)
        case New_shard_generation
        with relied show ?thesis by (simp add: listed_files_def stored_data_blobs_def)
      next
        case (Shard_generation uuid)
        from live' have init: "link_records_init sys'" by (simp add: live_set_def)
        have "system_shard sys' (index, shard) = Some (Read_history snapshot index shard uuid)"
          using update Shard_generation by simp
        from init[unfolded link_records_init_def, rule_format, OF this]
        obtain generation_before entry where entry: "entry \<in> set (entries (system_sip sys'))"
          and shards: "shards entry (index, shard) = Some (Snapshots_In_Progress.Shard_init generation_before)"
          and ok: "record_previous_ok (system_store (system_common sys')) (index, shard)
                      (Read_history snapshot index shard uuid) generation_before"
          by blast
        from ok have "generation_before = Shard_generation uuid" by simp
        with entry shards have "held_generation sys' index shard uuid"
          by (auto simp: held_generation_def shard_held_def)
        moreover from relied Shard_generation have "blob_name \<in> generation_blobs (system_store (system_common sys')) index shard uuid"
          by (simp add: generation_blobs_def store')
        ultimately show ?thesis by (auto simp: newly_ok_def)
      qed
    qed
  next
    assume "read_shard_generation_blob (system_shard sys) (shard_view (system_common sys)) (system_shard sys') shared'"
    from shard_protects_read_history[OF this shard_g] have "blob_name \<in> shard_protects (system_shard sys)
        (shard_view (system_common sys))" by (rule subsetD[OF _ m])
    then show ?thesis by (rule disjI1)
  next
    assume wg: "write_generation_blob (system_shard sys) (shard_view (system_common sys)) (system_shard sys') shared'"
    note F = shard_protects_write_generation[OF wg shard_g]
    show ?thesis
    proof -
      obtain index shard new_generation new_files where sub: "shard_protects (system_shard sys') shared'
            \<subseteq> shard_protects (system_shard sys) (shard_view (system_common sys))
              \<union> insert (Shard_generation_blob index shard new_generation) (stored_data_blobs index shard new_files)"
        and fresh1: "new_generation \<notin> chosen_uuids (shard_view (system_common sys))"
        and fresh2: "data_file_uuid ` new_files \<inter> chosen_uuids (shard_view (system_common sys)) = {}"
        using F by metis
      have "blob_name \<in> shard_protects (system_shard sys) (shard_view (system_common sys))
              \<union> insert (Shard_generation_blob index shard new_generation) (stored_data_blobs index shard new_files)"
        by (rule subsetD[OF sub m])
      then have "blob_name \<in> shard_protects (system_shard sys) (shard_view (system_common sys))
        \<or> blob_name = Shard_generation_blob index shard new_generation
        \<or> blob_name \<in> stored_data_blobs index shard new_files" by blast
      then show ?thesis
      proof (elim disjE)
        assume "blob_name \<in> shard_protects (system_shard sys) (shard_view (system_common sys))"
        then show ?thesis by (rule disjI1)
      next
        assume "blob_name = Shard_generation_blob index shard new_generation"
        with fresh1 chosen show ?thesis by (auto simp: newly_ok_def)
      next
        assume "blob_name \<in> stored_data_blobs index shard new_files"
        then obtain uuid where "blob_name = Data_blob index shard uuid" and "Stored_file uuid \<in> new_files"
          by (auto simp: stored_data_blobs_def)
        moreover then have "uuid \<notin> chosen_uuids (shard_view (system_common sys))"
          using fresh2 by (force simp: image_def)
        ultimately show ?thesis using chosen by (auto simp: newly_ok_def)
      qed
    qed
  next
    assume "upload_data_blob (system_shard sys) (shard_view (system_common sys)) (system_shard sys') shared'"
    from shard_protects_upload_data[OF this shard_g] have "blob_name \<in> shard_protects (system_shard sys)
        (shard_view (system_common sys))"
      using shard_protects_upload_data[OF \<open>upload_data_blob (system_shard sys) (shard_view (system_common sys))
        (system_shard sys') shared'\<close> shard_g] m by simp
    then show ?thesis by (rule disjI1)
  next
    assume ws: "write_shard_level_snapshot_blob (system_shard sys) (shard_view (system_common sys)) (system_shard sys') shared'"
    note F = shard_protects_write_snapshot_blob[OF ws shard_g]
    show ?thesis
    proof -
      obtain snapshot_id index shard new_generation file_set where sub: "shard_protects (system_shard sys') shared'
            \<subseteq> shard_protects (system_shard sys) (shard_view (system_common sys))
              \<union> {Shard_snapshot_blob index shard snapshot_id}"
        and has_record: "system_shard sys (index, shard) = Some (Upload_data snapshot_id index shard new_generation file_set {})"
        using F by metis
      have "blob_name \<in> shard_protects (system_shard sys) (shard_view (system_common sys))
              \<union> {Shard_snapshot_blob index shard snapshot_id}"
        by (rule subsetD[OF sub m])
      then show ?thesis
      proof
        assume "blob_name \<in> shard_protects (system_shard sys) (shard_view (system_common sys))"
        then show ?thesis by (rule disjI1)
      next
        assume name: "blob_name \<in> {Shard_snapshot_blob index shard snapshot_id}"
        from live have init: "link_records_init sys" by (simp add: live_set_def)
        from init[unfolded link_records_init_def, rule_format, OF has_record]
        obtain generation_before entry where "entry \<in> set (entries (system_sip sys))"
          and "snapshot entry = fst (shard_position_target (Upload_data snapshot_id index shard new_generation file_set {}))"
          by blast
        then have "snapshot_id \<in> entry_snapshots (system_sip sys)" by (auto simp: entry_snapshots_def)
        with name show ?thesis by (auto simp: newly_ok_def)
      qed
    qed
  qed
qed

subsection \<open>The root protocol\<close>

lemma root_step_new:
  assumes guarantee: "root_guarantee local shared"
    and step: "root_protocol_step local shared event local' shared'"
  shows "root_protects local' shared'
         \<subseteq> root_protects local shared
            \<union> (case event of
                   Some (Root_requested (Write_index_gen repository_data expected)) \<Rightarrow>
                     reachable_blobs (root_store shared) repository_data
                 | _ \<Rightarrow> {})"
proof -
  from step[unfolded root_protocol_step_def] consider
      (alone) "event = None"
        "root_set_pending_generation local shared local' shared'
         \<or> root_ensure_safe_generation_exists local shared local' shared'
         \<or> root_mark_repo_corrupted local shared local' shared'
         \<or> root_write_index_blob local shared local' shared'"
    | (start) repository_data expected where
        "event = Some (Root_requested (Write_index_gen repository_data expected))"
        "root_start_write_index_gen repository_data expected local shared local' shared'"
    | (answer) new where "event = Some (Root_answered (Published new))"
        "root_set_safe_generation new local shared local' shared'"
    by blast
  then show ?thesis
  proof cases
    case alone
    from alone(2) show ?thesis
    proof (elim disjE)
      assume "root_set_pending_generation local shared local' shared'"
      from root_protects_claim[OF this] show ?thesis by (simp add: alone(1))
    next
      assume "root_ensure_safe_generation_exists local shared local' shared'"
      from root_protects_ensure_exists[OF this] show ?thesis by (simp add: alone(1))
    next
      assume "root_mark_repo_corrupted local shared local' shared'"
      from root_mark_repo_corrupted_unreachable[OF this guarantee] show ?thesis by simp
    next
      assume "root_write_index_blob local shared local' shared'"
      from root_protects_write_root_blob[OF this guarantee] show ?thesis by (simp add: alone(1))
    qed
  next
    case (start repository_data expected)
    from root_protects_start[OF start(2)] show ?thesis by (simp add: start(1))
  next
    case (answer new)
    from root_protects_commit[OF answer(2) guarantee] show ?thesis by (simp add: answer(1))
  qed
qed

subsection \<open>The finalizer\<close>

lemma finalize_step_new:
  assumes guarantee: "finalizer_guarantee local shared"
    and step: "finalizer_step local shared event local' shared'"
    and member: "blob_name \<in> finalize_protects local' shared'"
  shows "blob_name \<in> finalize_protects local shared
         \<or> (event = None
             \<and> (\<exists>snapshot results expected existing metas.
                   local = Some (Read_existing_data snapshot results expected)
                   \<and> blob_name \<in> snapshot_metadata_blobs snapshot metas
                   \<and> repository_data_at (finalize_store shared) expected = Some existing
                   \<and> (\<forall>index uuid. metas index = Some uuid
                         \<longrightarrow> reuses_index_metadata existing index uuid \<or> uuid \<notin> chosen_uuids shared)))
         \<or> (\<exists>snapshot expected request_results.
               event = Some (Finalize_requested (Finalize_start snapshot expected request_results))
               \<and> blob_name \<in> finalize_position_footprint (finalize_store shared)
                                    (Read_existing_data snapshot request_results expected))
         \<or> (\<exists>new_generation. event = Some (Root_published (Published new_generation))
                \<and> blob_name = Index_generation_blob new_generation)"
proof -
  from step[unfolded finalizer_step_def] consider
      (alone) "event = None"
        "finalize_read_existing_data local shared local' shared' \<or> finalize_write_metadata_blob local shared local' shared'"
    | (start) snapshot expected request_results where
        "event = Some (Finalize_requested (Finalize_start snapshot expected request_results))"
        "finalize_start snapshot expected request_results local shared local' shared'"
    | (send) new_data expected where "event = Some (Root_write_sent (Write_index_gen new_data expected))"
        "finalize_send_write_index_gen new_data expected local shared local' shared'"
    | (publish) new_generation where "event = Some (Root_published (Published new_generation))"
        "finalize_receive_published new_generation local shared local' shared'"
    | (report) snapshot new_generation where "event = Some (Finalize_reported (Finalize_done snapshot new_generation))"
        "finalize_report_done snapshot new_generation local shared local' shared'"
    | (emit) cleanup_list where "event = Some (Cleanup_emitted (Cleanup_list cleanup_list))"
        "finalize_emit_cleanup_list cleanup_list local shared local' shared'"
    by blast
  then show ?thesis
  proof cases
    case alone
    note none = alone(1)
    from alone(2) show ?thesis
    proof (elim disjE)
    assume read: "finalize_read_existing_data local shared local' shared'"
    from read obtain snapshot results expected existing metas repository_store' where
      local: "local = Some (Read_existing_data snapshot results expected)"
      and existing: "(if expected = empty_repo_gen
                      then existing = empty_repository_data \<and> repository_store' = finalize_store shared
                      else (Blob_content (Repository_data_blob existing), repository_store') \<in>
                             read_blob (Index_generation_blob expected) (finalize_store shared))"
      and fresh: "\<forall>index uuid. (index, uuid) \<in> fresh_index_metadata existing metas
                    \<longrightarrow> uuid \<notin> chosen_uuids shared"
      and new: "local' = Some (Write_snapshot_metadata snapshot results expected existing metas
                                 (new_metadata_blobs snapshot existing metas))"
      by (auto simp: finalize_read_existing_data_def)
    from existing have at: "repository_data_at (finalize_store shared) expected = Some existing"
      by (auto simp: repository_data_at_def read_blob_def split: if_splits option.splits blob_content.splits)
    have store: "finalize_store shared' = finalize_store shared"
      by (rule finalize_read_existing_data_store[OF read])
    have eq: "finalize_protects local' shared'
       = finalize_protects local shared \<union> snapshot_metadata_blobs snapshot metas"
      using local new store
      by (auto simp: finalize_protects_def finalize_position_footprint_def finalize_results_protects_def
          finalize_expected_protects_def)
    from member eq have "blob_name \<in> finalize_protects local shared \<or> blob_name \<in> snapshot_metadata_blobs snapshot metas"
      by simp
    moreover have "\<forall>index uuid. metas index = Some uuid
                      \<longrightarrow> reuses_index_metadata existing index uuid \<or> uuid \<notin> chosen_uuids shared"
      using fresh by (auto simp: fresh_index_metadata_def)
    ultimately show ?thesis using none local at by blast
    next
      assume "finalize_write_metadata_blob local shared local' shared'"
      from finalize_protects_write_metadata_blob[OF this guarantee] member show ?thesis by simp
    qed
  next
    case (start snapshot expected request_results)
    from start(2) have "local' = Some (Read_existing_data snapshot request_results expected)" "shared' = shared"
      by (simp_all add: finalize_start_def)
    with member have "blob_name \<in> finalize_position_footprint (finalize_store shared)
                         (Read_existing_data snapshot request_results expected)"
      by (simp add: finalize_protects_def)
    with start(1) show ?thesis by blast
  next
    case (send new_data expected)
    from finalize_protects_send_write_index_gen[OF send(2) guarantee] member show ?thesis by blast
  next
    case (publish new_generation)
    from finalize_protects_receive_published[OF publish(2)] member publish(1) show ?thesis by blast
  next
    case (report snapshot new_generation)
    from finalize_protects_report_done[OF report(2)] member show ?thesis by blast
  next
    case (emit cleanup_list)
    from finalize_protects_emit_cleanup_list[OF emit(2)] member show ?thesis by simp
  qed
qed

subsection \<open>The delete\<close>

lemma delete_step_new:
  assumes guarantee: "delete_guarantee local shared"
    and step: "delete_step local shared event local' shared'"
    and member: "blob_name \<in> delete_protects local' shared'"
  shows "blob_name \<in> delete_protects local shared
         \<or> (event = None \<and> (\<exists>index shard uuid. blob_name = Shard_generation_blob index shard uuid
                              \<and> uuid \<notin> chosen_uuids shared))
         \<or> (\<exists>targets expected. event = Some (Delete_requested (Delete_start targets expected))
                \<and> blob_name \<in> delete_expected_protects (delete_store shared) (List_root_blobs targets expected))
         \<or> (\<exists>new_generation. (\<exists>preserved. event = Some (Delete_published (Published new_generation) preserved))
                \<and> blob_name = Index_generation_blob new_generation)"
proof -
  from step[unfolded delete_step_def] consider
      (alone) "event = None"
        "delete_list_root_blobs local shared local' shared'
         \<or> delete_read_old_data local shared local' shared'
         \<or> delete_list_index_containers local shared local' shared'
         \<or> (\<exists>key. delete_list_shard key local shared local' shared'
                  \<or> delete_read_shard_generation key local shared local' shared'
                  \<or> delete_write_shard_generation key local shared local' shared')"
    | (start) targets expected where "event = Some (Delete_requested (Delete_start targets expected))"
        "delete_start targets expected local shared local' shared'"
    | (send) new_data expected where "event = Some (Delete_write_sent (Write_index_gen new_data expected))"
        "delete_send_write_index_gen new_data expected local shared local' shared'"
    | (publish) new_generation preserved where
        "event = Some (Delete_published (Published new_generation) preserved)"
        "delete_receive_published new_generation preserved local shared local' shared'"
    | (report) new_generation shard_gens where
        "event = Some (Delete_reported (Delete_done new_generation shard_gens))"
        "delete_report_done new_generation shard_gens local shared local' shared'"
    | (emit) blobs containers where "event = Some (Removal_emitted (Delete_cleanup_list blobs containers))"
        "delete_emit_removal_list blobs containers local shared local' shared'"
    by blast
  then show ?thesis
  proof cases
    case alone
    from alone(2) show ?thesis
    proof (elim disjE)
      assume "delete_list_root_blobs local shared local' shared'"
      from delete_protects_list_root_blobs[OF this] member show ?thesis by simp
    next
      assume "delete_read_old_data local shared local' shared'"
      from delete_protects_read_old_data[OF this] member show ?thesis by simp
    next
      assume "delete_list_index_containers local shared local' shared'"
      from delete_protects_list_index_containers[OF this] member show ?thesis by simp
    next
      assume "\<exists>key. delete_list_shard key local shared local' shared' \<or> delete_read_shard_generation key local shared local' shared'
              \<or> delete_write_shard_generation key local shared local' shared'"
      then obtain key where "delete_list_shard key local shared local' shared' \<or> delete_read_shard_generation key local shared local' shared'
              \<or> delete_write_shard_generation key local shared local' shared'" by blast
      then show ?thesis
      proof (elim disjE)
        assume "delete_list_shard key local shared local' shared'"
        from subsetD[OF delete_protects_list_shard[OF this] member] show ?thesis by (rule disjI1)
      next
        assume "delete_read_shard_generation key local shared local' shared'"
        from subsetD[OF delete_protects_read_shard_generation[OF this] member] show ?thesis by (rule disjI1)
      next
        assume wsg: "delete_write_shard_generation key local shared local' shared'"
        note F = delete_protects_write_shard_generation[OF wsg guarantee]
        obtain uuid where sub: "delete_protects local' shared'
              \<subseteq> insert (Shard_generation_blob (fst key) (snd key) uuid) (delete_protects local shared)"
          and fresh: "uuid \<notin> chosen_uuids shared" using F by metis
        from subsetD[OF sub member] have "blob_name \<in> insert (Shard_generation_blob (fst key) (snd key) uuid)
            (delete_protects local shared)" .
        then have "blob_name = Shard_generation_blob (fst key) (snd key) uuid \<or> blob_name \<in> delete_protects local shared"
          by simp
        then show ?thesis
        proof (elim disjE)
          assume "blob_name = Shard_generation_blob (fst key) (snd key) uuid"
          with fresh alone(1) show ?thesis by (intro disjI2 disjI1 conjI exI[of _ "fst key"] exI[of _ "snd key"] exI[of _ uuid]) simp_all
        next
          assume "blob_name \<in> delete_protects local shared"
          then show ?thesis by (rule disjI1)
        qed
      qed
    qed
  next
    case (start targets expected)
    from start(2) have "local' = Some (List_root_blobs targets expected)" "shared' = shared"
      by (simp_all add: delete_start_def)
    with member have "blob_name \<in> delete_expected_protects (delete_store shared) (List_root_blobs targets expected)"
      by (simp add: delete_protects_def delete_position_footprint_def)
    with start(1) show ?thesis by blast
  next
    case (send new_data expected)
    from subsetD[OF delete_protects_send_write_index_gen[OF send(2) guarantee] member] show ?thesis by (rule disjI1)
  next
    case (publish new_generation preserved)
    from delete_protects_receive_published[OF publish(2)] member publish(1) show ?thesis by blast
  next
    case (report new_generation shard_gens)
    from subsetD[OF delete_protects_report_done[OF report(2)] member] show ?thesis by (rule disjI1)
  next
    case (emit blobs containers)
    from delete_protects_emit_removal_list[OF emit(2)] member show ?thesis by simp
  qed
qed

subsection \<open>What the expected generation protects is protected by the root\<close>

lemma expected_in_root:
  assumes live: "live_set_base sys"
    and expected: "(system_finalize sys = Some position \<and> finalize_position_expected position = Some expected)
                   \<or> (system_delete sys = Some delete_pos \<and> delete_position_expected delete_pos = Some expected)"
    and member: "blob_name \<in> (case repository_data_at (system_store (system_common sys)) expected of
                                 None \<Rightarrow> {}
                               | Some repository_data \<Rightarrow>
                                   (if expected = empty_repo_gen then {} else {Index_generation_blob expected})
                                   \<union> reachable_blobs (system_store (system_common sys)) repository_data)"
  shows "blob_name \<in> root_protects (system_root sys) (root_view (system_common sys))"
proof -
  from live have clinks: "container_links sys" and links: "snapshot_links sys" by (simp_all add: live_set_base_def)
  from clinks have register: "link_register_safe sys" and expected_safe: "link_expected_safe sys"
    by (simp_all add: container_links_def)
  from links have finalize_slot: "link_finalize_slot sys" and delete_slot: "link_delete_slot sys"
    by (simp_all add: snapshot_links_def)
  note expected_register = expected_is_register_generation[OF finalize_slot delete_slot register expected_safe]
  from expected have eq: "expected = generation (system_metadata (system_common sys))"
    using expected_register by blast
  show ?thesis
  proof (cases "repository_data_at (system_store (system_common sys)) expected")
    case None
    with member show ?thesis by simp
  next
    case (Some repository_data)
    with member have "blob_name = Index_generation_blob expected \<and> expected \<noteq> empty_repo_gen
        \<or> blob_name \<in> reachable_blobs (system_store (system_common sys)) repository_data"
      by (auto split: if_splits)
    then show ?thesis
    proof
      assume "blob_name = Index_generation_blob expected \<and> expected \<noteq> empty_repo_gen"
      then show ?thesis using eq by (auto simp: root_protects_def root_kept_roots_def root_view_def)
    next
      assume "blob_name \<in> reachable_blobs (system_store (system_common sys)) repository_data"
      then show ?thesis using Some eq
        by (auto simp: root_protects_def safe_generation_blobs_def root_view_def)
    qed
  qed
qed

lemma finalize_expected_in_root:
  assumes "live_set_base sys" and "system_finalize sys = Some position"
    and "blob_name \<in> finalize_expected_protects (system_store (system_common sys)) position"
  shows "blob_name \<in> root_protects (system_root sys) (root_view (system_common sys))"
proof (cases "finalize_position_expected position")
  case None
  with assms(3) show ?thesis by (simp add: finalize_expected_protects_def)
next
  case (Some expected)
  with assms(3) have "blob_name \<in> (case repository_data_at (system_store (system_common sys)) expected of
                                 None \<Rightarrow> {}
                               | Some repository_data \<Rightarrow>
                                   (if expected = empty_repo_gen then {} else {Index_generation_blob expected})
                                   \<union> reachable_blobs (system_store (system_common sys)) repository_data)"
    by (simp add: finalize_expected_protects_def)
  from expected_in_root[OF assms(1) _ this] assms(2) Some show ?thesis by blast
qed

lemma delete_expected_in_root:
  assumes "live_set_base sys" and "system_delete sys = Some position"
    and "blob_name \<in> delete_expected_protects (system_store (system_common sys)) position"
  shows "blob_name \<in> root_protects (system_root sys) (root_view (system_common sys))"
proof (cases "delete_position_expected position")
  case None
  with assms(3) show ?thesis by (simp add: delete_expected_protects_def)
next
  case (Some expected)
  with assms(3) have "blob_name \<in> (case repository_data_at (system_store (system_common sys)) expected of
                                 None \<Rightarrow> {}
                               | Some repository_data \<Rightarrow>
                                   (if expected = empty_repo_gen then {} else {Index_generation_blob expected})
                                   \<union> reachable_blobs (system_store (system_common sys)) repository_data)"
    by (simp add: delete_expected_protects_def)
  from expected_in_root[OF assms(1) _ this] assms(2) Some show ?thesis by blast
qed

subsection \<open>A new restore reads blobs the register's data reaches\<close>

lemma restore_new_run_reachable:
  assumes "restorable_data repository_store repository_data snapshot_id"
  shows "restore_run_protects repository_store
            (restore_new_run snapshot_id repository_data include_global_state indices)
         \<subseteq> reachable_blobs repository_store repository_data"
proof
  fix blob_name
  assume member: "blob_name \<in> restore_run_protects repository_store
            (restore_new_run snapshot_id repository_data include_global_state indices)"
  from assms have snapshot_id: "snapshot_id \<in> snapshots repository_data"
    by (simp add: restorable_data_def)
  have refs: "snapshot_references repository_data snapshot_id \<subseteq> referenced_blobs repository_data"
    using snapshot_id by (auto simp: referenced_blobs_def)
  from member have "blob_name \<in> snapshot_references repository_data snapshot_id
      \<or> (\<exists>shard_key. (shard_key \<in> snapshot_shards repository_data snapshot_id)
                     \<and> (blob_name = Shard_snapshot_blob (fst shard_key) (snd shard_key) snapshot_id
                        \<or> blob_name \<in> blob_children repository_store
                             (Shard_snapshot_blob (fst shard_key) (snd shard_key) snapshot_id)))"
    by (auto simp: restore_run_protects_def restore_new_run_def restore_master_protects_def Let_def
        restore_index_metadata_blobs_def restore_pending_shard_def restore_shard_keys_def
        restore_shard_protects_def snapshot_references_def split: if_splits)
  then show "blob_name \<in> reachable_blobs repository_store repository_data"
  proof
    assume "blob_name \<in> snapshot_references repository_data snapshot_id"
    with refs show ?thesis by (auto simp: reachable_blobs_def blob_closure_def)
  next
    assume "\<exists>shard_key. shard_key \<in> snapshot_shards repository_data snapshot_id
              \<and> (blob_name = Shard_snapshot_blob (fst shard_key) (snd shard_key) snapshot_id
                 \<or> blob_name \<in> blob_children repository_store
                      (Shard_snapshot_blob (fst shard_key) (snd shard_key) snapshot_id))"
    then obtain shard_key where key: "shard_key \<in> snapshot_shards repository_data snapshot_id"
      and name: "blob_name = Shard_snapshot_blob (fst shard_key) (snd shard_key) snapshot_id
                 \<or> blob_name \<in> blob_children repository_store
                      (Shard_snapshot_blob (fst shard_key) (snd shard_key) snapshot_id)" by blast
    have root: "Shard_snapshot_blob (fst shard_key) (snd shard_key) snapshot_id \<in> referenced_blobs repository_data"
      using key refs by (auto simp: snapshot_references_def)
    with name show ?thesis by (auto simp: reachable_blobs_def blob_closure_def)
  qed
qed


definition either :: "bool \<Rightarrow> bool \<Rightarrow> bool"
  where "either a b = (a \<or> b)"

subsection \<open>The shape of a step by the component that moves\<close>

lemma system_step_shard_cases:
  assumes "system_step participants sys sys'" and "Shard_component \<in> participants"
  shows "(\<exists>shared'. shard_snapshotter_step (system_shard sys) (shard_view (system_common sys)) None
                       (system_shard sys') shared'
                    \<and> system_common sys' = shard_inject shared' (system_common sys)
                    \<and> system_sip sys' = system_sip sys)
         \<or> (\<exists>result shared'. shard_snapshotter_step (system_shard sys) (shard_view (system_common sys))
                              (Some result) (system_shard sys') shared'
                    \<and> system_common sys' = shard_inject shared' (system_common sys))"
  using assms by (cases rule: system_step.cases) auto

lemma system_step_root_cases:
  assumes "system_step participants sys sys'" and "Root_component \<in> participants"
  shows "(\<exists>shared'. root_protocol_step (system_root sys) (root_view (system_common sys)) None
                       (system_root sys') shared'
                    \<and> system_common sys' = root_inject shared' (system_common sys))
         \<or> (\<exists>request. root_protocol_step (system_root sys) (root_view (system_common sys))
                           (Some (Root_requested request)) (system_root sys') (root_view (system_common sys))
                    \<and> system_common sys' = system_common sys
                    \<and> either (finalizer_step (system_finalize sys) (finalize_view (system_common sys))
                          (Some (Root_write_sent request)) (system_finalize sys') (finalize_view (system_common sys)))
                       (delete_step (system_delete sys) (delete_view (system_common sys))
                          (Some (Delete_write_sent request)) (system_delete sys') (delete_view (system_common sys))))
         \<or> (\<exists>result shared'. root_protocol_step (system_root sys) (root_view (system_common sys))
                              (Some (Root_answered result)) (system_root sys') shared'
                    \<and> system_common sys' = root_inject shared' (system_common sys))"
  using assms by (cases rule: system_step.cases) (auto simp: either_def)

lemma system_step_finalize_cases:
  assumes "system_step participants sys sys'" and "Finalize_component \<in> participants"
  shows "(\<exists>shared'. finalizer_step (system_finalize sys) (finalize_view (system_common sys)) None
                       (system_finalize sys') shared'
                    \<and> system_common sys' = finalize_inject shared' (system_common sys)
                    \<and> Root_component \<notin> participants)
         \<or> (\<exists>request. finalizer_step (system_finalize sys) (finalize_view (system_common sys))
                           (Some (Finalize_requested request)) (system_finalize sys')
                           (finalize_view (system_common sys))
                    \<and> system_common sys' = system_common sys \<and> Root_component \<notin> participants
                    \<and> sip_step (system_sip sys) (Some (Send_finalize_request request)) (system_sip sys'))
         \<or> (\<exists>request. finalizer_step (system_finalize sys) (finalize_view (system_common sys))
                           (Some (Root_write_sent request)) (system_finalize sys')
                           (finalize_view (system_common sys))
                    \<and> system_common sys' = system_common sys \<and> Root_component \<in> participants)
         \<or> (\<exists>result shared'. finalizer_step (system_finalize sys) (finalize_view (system_common sys))
                              (Some (Root_published result)) (system_finalize sys')
                              (finalize_view (system_common sys))
                    \<and> root_protocol_step (system_root sys) (root_view (system_common sys))
                          (Some (Root_answered result)) (system_root sys') shared'
                    \<and> system_common sys' = root_inject shared' (system_common sys))
         \<or> (\<exists>response. finalizer_step (system_finalize sys) (finalize_view (system_common sys))
                           (Some (Finalize_reported response)) (system_finalize sys')
                           (finalize_view (system_common sys))
                    \<and> system_common sys' = system_common sys \<and> Root_component \<notin> participants)
         \<or> Removal_component \<in> participants"
  using assms by (cases rule: system_step.cases) auto

lemma system_step_delete_cases:
  assumes "system_step participants sys sys'" and "Delete_component \<in> participants"
  shows "(\<exists>shared'. delete_step (system_delete sys) (delete_view (system_common sys)) None
                       (system_delete sys') shared'
                    \<and> system_common sys' = delete_inject shared' (system_common sys)
                    \<and> Root_component \<notin> participants)
         \<or> (\<exists>request. delete_step (system_delete sys) (delete_view (system_common sys))
                           (Some (Delete_requested request)) (system_delete sys')
                           (delete_view (system_common sys))
                    \<and> system_common sys' = system_common sys \<and> Root_component \<notin> participants)
         \<or> (\<exists>request. delete_step (system_delete sys) (delete_view (system_common sys))
                           (Some (Delete_write_sent request)) (system_delete sys')
                           (delete_view (system_common sys))
                    \<and> system_common sys' = system_common sys \<and> Root_component \<in> participants)
         \<or> (\<exists>result preserved shared'. delete_step (system_delete sys) (delete_view (system_common sys))
                              (Some (Delete_published result preserved)) (system_delete sys')
                              (delete_view (system_common sys))
                    \<and> root_protocol_step (system_root sys) (root_view (system_common sys))
                          (Some (Root_answered result)) (system_root sys') shared'
                    \<and> system_common sys' = root_inject shared' (system_common sys))
         \<or> (\<exists>response. delete_step (system_delete sys) (delete_view (system_common sys))
                           (Some (Delete_reported response)) (system_delete sys')
                           (delete_view (system_common sys))
                    \<and> system_common sys' = system_common sys \<and> Root_component \<notin> participants)
         \<or> Removal_component \<in> participants"
  using assms by (cases rule: system_step.cases) auto

lemma system_step_restore_cases':
  assumes "system_step participants sys sys'" and "Restore_component \<in> participants"
  shows "(\<exists>shared'. restore_step (system_restore sys) (restore_view (system_common sys)) None
                       (system_restore sys') shared'
                    \<and> system_common sys' = restore_inject shared' (system_common sys))
         \<or> (\<exists>marker. restore_step (system_restore sys) (restore_view (system_common sys))
                           (Some (Restore_marker_sent marker)) (system_restore sys') (restore_view (system_common sys))
                    \<and> restore_starts_safe sys (system_restore sys')
                    \<and> Root_component \<notin> participants
                    \<and> system_common sys' = system_common sys)"
  using assms by (cases rule: system_step.cases) auto


subsection \<open>Each footprint after a step\<close>

lemma shard_part:
  assumes reachable: "system_reachable sys" and guarantee: "system_guarantee sys"
    and live: "live_set sys" and live': "live_set sys'"
    and step: "system_step participants sys sys'"
    and member: "blob_name \<in> shard_protects (system_shard sys') (shard_view (system_common sys'))"
  shows "blob_name \<in> system_protected (removal_shared_of sys) \<or> newly_ok sys sys' blob_name"
proof (cases "Shard_component \<in> participants")
  case False
  from shard_protects_unmoved[OF reachable guarantee live step False] member
  have "blob_name \<in> shard_protects (system_shard sys) (shard_view (system_common sys))" by simp
  then show ?thesis by (simp add: system_protected_views)
next
  case True
  from guarantee have shard_g: "shard_guarantee (system_shard sys) (shard_view (system_common sys))"
    by (simp add: system_guarantee_def)
  from system_step_shard_cases[OF step True] show ?thesis
  proof
    assume "\<exists>shared'. shard_snapshotter_step (system_shard sys) (shard_view (system_common sys)) None
                       (system_shard sys') shared'
                    \<and> system_common sys' = shard_inject shared' (system_common sys)
                    \<and> system_sip sys' = system_sip sys"
    then obtain shared' where "shard_snapshotter_step (system_shard sys) (shard_view (system_common sys)) None
                       (system_shard sys') shared'"
      "system_common sys' = shard_inject shared' (system_common sys)" "system_sip sys' = system_sip sys" by blast
    from shard_alone_new[OF guarantee live live' this member]
    show ?thesis by (auto simp: system_protected_views)
  next
    assume "\<exists>result shared'. shard_snapshotter_step (system_shard sys) (shard_view (system_common sys))
                              (Some result) (system_shard sys') shared'
                    \<and> system_common sys' = shard_inject shared' (system_common sys)"
    then obtain result shared' where "shard_snapshotter_step (system_shard sys) (shard_view (system_common sys))
                              (Some result) (system_shard sys') shared'"
      and common: "system_common sys' = shard_inject shared' (system_common sys)" by blast
    then obtain snapshot index shard new where
      "report_shard_result snapshot index shard new (system_shard sys) (shard_view (system_common sys))
         (system_shard sys') shared'" by (auto simp: shard_snapshotter_step_def)
    from shard_protects_report[OF this] have sub: "shard_protects (system_shard sys') shared'
        \<subseteq> shard_protects (system_shard sys) (shard_view (system_common sys))" .
    have "shard_view (system_common sys') = shared'" by (simp add: common shard_view_inject)
    with member sub show ?thesis by (auto simp: system_protected_views)
  qed
qed


lemma finalize_send_new_data:
  assumes guarantee: "finalizer_guarantee local shared"
    and send: "finalize_send_write_index_gen new_data expected local shared local' shared'"
  shows "reachable_blobs (finalize_store shared) new_data \<subseteq> finalize_protects local shared"
proof -
  from send obtain snapshot results existing metas where
    "local' = Some (Finalizer_Contract.Await_publication snapshot expected existing new_data)" "shared' = shared"
    by (auto simp: finalize_send_write_index_gen_def)
  then have "reachable_blobs (finalize_store shared) new_data \<subseteq> finalize_protects local' shared'"
    by (auto simp: finalize_protects_def finalize_position_footprint_def)
  with finalize_protects_send_write_index_gen[OF send guarantee] show ?thesis by blast
qed

lemma delete_send_new_data:
  assumes guarantee: "delete_guarantee local shared"
    and send: "delete_send_write_index_gen new_data expected local shared local' shared'"
  shows "reachable_blobs (delete_store shared) new_data \<subseteq> delete_protects local shared"
proof -
  from send obtain run rewrite_map where
    "local' = Some (Delete_Snapshots_Contract.Await_publication run rewrite_map new_data)" "shared' = shared"
    by (auto simp: delete_send_write_index_gen_def)
  then have "reachable_blobs (delete_store shared) new_data \<subseteq> delete_protects local' shared'"
    by (auto simp: delete_protects_def delete_position_footprint_def)
  with delete_protects_send_write_index_gen[OF send guarantee] show ?thesis by blast
qed

lemma root_part:
  assumes reachable: "system_reachable sys" and guarantee: "system_guarantee sys"
    and live: "live_set sys" and live': "live_set sys'"
    and step: "system_step participants sys sys'"
    and member: "blob_name \<in> root_protects (system_root sys') (root_view (system_common sys'))"
  shows "blob_name \<in> system_protected (removal_shared_of sys) \<or> newly_ok sys sys' blob_name"
proof (cases "Root_component \<in> participants")
  case False
  from root_protects_unmoved[OF reachable guarantee step False] member
  have "blob_name \<in> root_protects (system_root sys) (root_view (system_common sys))" by simp
  then show ?thesis by (simp add: system_protected_views)
next
  case True
  from guarantee have root_g: "root_guarantee (system_root sys) (root_view (system_common sys))"
    and finalize_g: "finalizer_guarantee (system_finalize sys) (finalize_view (system_common sys))"
    and delete_g: "delete_guarantee (system_delete sys) (delete_view (system_common sys))"
    by (simp_all add: system_guarantee_def)
  from system_step_root_cases[OF step True] show ?thesis
  proof (elim disjE exE conjE)
    fix shared'
    assume "root_protocol_step (system_root sys) (root_view (system_common sys)) None (system_root sys') shared'"
      and common: "system_common sys' = root_inject shared' (system_common sys)"
    have view': "root_view (system_common sys') = shared'" by (simp add: common root_view_inject)
    have "blob_name \<in> root_protects (system_root sys') shared'" using member by (simp add: view')
    from subsetD[OF root_step_new[OF root_g \<open>root_protocol_step _ _ None _ _\<close>] this]
    have "blob_name \<in> root_protects (system_root sys) (root_view (system_common sys))" by simp
    then show ?thesis by (simp add: system_protected_views)
  next
    fix request
    assume rstep: "root_protocol_step (system_root sys) (root_view (system_common sys))
                      (Some (Root_requested request)) (system_root sys') (root_view (system_common sys))"
      and common: "system_common sys' = system_common sys"
      and sender: "either (finalizer_step (system_finalize sys) (finalize_view (system_common sys))
                      (Some (Root_write_sent request)) (system_finalize sys') (finalize_view (system_common sys)))
                   (delete_step (system_delete sys) (delete_view (system_common sys))
                      (Some (Delete_write_sent request)) (system_delete sys') (delete_view (system_common sys)))"
    have m: "blob_name \<in> root_protects (system_root sys') (root_view (system_common sys))"
      using member by (simp add: common)
    from subsetD[OF root_step_new[OF root_g rstep] m]
    have "blob_name \<in> root_protects (system_root sys) (root_view (system_common sys))
          \<or> blob_name \<in> (case request of Write_index_gen d e \<Rightarrow> reachable_blobs (system_store (system_common sys)) d)"
      by (cases request) (auto simp: root_view_def)
    then show ?thesis
    proof
      assume "blob_name \<in> root_protects (system_root sys) (root_view (system_common sys))"
      then show ?thesis by (simp add: system_protected_views)
    next
      assume reach: "blob_name \<in> (case request of Write_index_gen d e \<Rightarrow> reachable_blobs (system_store (system_common sys)) d)"
      from sender[unfolded either_def] show ?thesis
      proof
        assume "finalizer_step (system_finalize sys) (finalize_view (system_common sys))
                      (Some (Root_write_sent request)) (system_finalize sys') (finalize_view (system_common sys))"
        then obtain d e where "request = Write_index_gen d e"
          and "finalize_send_write_index_gen d e (system_finalize sys) (finalize_view (system_common sys))
                 (system_finalize sys') (finalize_view (system_common sys))"
          by (cases request) (auto simp: finalizer_step_def)
        from finalize_send_new_data[OF finalize_g this(2)] reach this(1)
        show ?thesis by (auto simp: system_protected_views)
      next
        assume "delete_step (system_delete sys) (delete_view (system_common sys))
                      (Some (Delete_write_sent request)) (system_delete sys') (delete_view (system_common sys))"
        then obtain d e where "request = Write_index_gen d e"
          and "delete_send_write_index_gen d e (system_delete sys) (delete_view (system_common sys))
                 (system_delete sys') (delete_view (system_common sys))"
          by (cases request) (auto simp: delete_step_def)
        from delete_send_new_data[OF delete_g this(2)] reach this(1)
        show ?thesis by (auto simp: system_protected_views)
      qed
    qed
  next
    fix result shared'
    assume rstep: "root_protocol_step (system_root sys) (root_view (system_common sys)) (Some (Root_answered result))
              (system_root sys') shared'"
      and common: "system_common sys' = root_inject shared' (system_common sys)"
    have view': "root_view (system_common sys') = shared'" by (simp add: common root_view_inject)
    have "blob_name \<in> root_protects (system_root sys') shared'" using member by (simp add: view')
    from subsetD[OF root_step_new[OF root_g rstep] this]
    have "blob_name \<in> root_protects (system_root sys) (root_view (system_common sys))" by simp
    then show ?thesis by (simp add: system_protected_views)
  qed
qed


lemma finalize_position_entry:
  assumes "system_guarantee sys" and "link_finalize_slot sys" and "system_finalize sys = Some position"
    and "\<not> finalize_position_emitting position"
  shows "finalize_position_snapshot position \<in> entry_snapshots (system_sip sys)"
proof -
  from assms(2,3,4) obtain expected where slot: "write_task (system_sip sys)
      = Write_finalizing (finalize_position_snapshot position) expected"
    by (auto simp: link_finalize_slot_def)
  from assms(1) have "exclusion (system_sip sys)" by (simp add: system_guarantee_def sip_guarantee_def)
  with slot have "\<exists>entry \<in> set (entries (system_sip sys)). snapshot entry = finalize_position_snapshot position"
    by (auto simp: exclusion_def write_slot_exclusion_def)
  then obtain entry where e: "entry \<in> set (entries (system_sip sys))"
    and s: "snapshot entry = finalize_position_snapshot position" by blast
  show ?thesis unfolding entry_snapshots_def using s by (metis e imageI)
qed

lemma snapshot_shard_blobs_cases:
  assumes "root \<in> snapshot_shard_blobs snapshot_id results"
  obtains (snapshot_blob) index shard where "root = Shard_snapshot_blob index shard snapshot_id"
      "results (index, shard) \<noteq> None"
    | (generation_blob) index shard uuid where "root = Shard_generation_blob index shard uuid"
      "results (index, shard) = Some (Shard_generation uuid)"
  using assms by (auto simp: snapshot_shard_blobs_def)

lemma sip_step_send_finalize_same:
  assumes "sip_step state (Some (Send_finalize_request request)) state'"
  shows "entries state' = entries state"
  using assms by (cases rule: sip_step.cases) auto

lemma finalize_results_gap:
  assumes sstep: "sip_step (system_sip sys) (Some (Send_finalize_request (Finalize_start snapshot_id expected results)))
           (system_sip sys')"
    and store: "system_store (system_common sys') = system_store (system_common sys)"
    and covered: "finalize_results_covered (system_store (system_common sys)) snapshot_id results"
    and member: "blob_name \<in> finalize_results_protects (system_store (system_common sys))
                         (Read_existing_data snapshot_id results expected)"
  shows "newly_ok sys sys' blob_name"
proof -
  from sip_step_send_finalize_entry[OF sstep] obtain entry where entry: "entry \<in> set (entries (system_sip sys))"
    and snap: "snapshot entry = snapshot_id" and results: "results = entry_shard_results entry" by blast
  have entries': "entries (system_sip sys') = entries (system_sip sys)"
    by (rule sip_step_send_finalize_same[OF sstep])
  have held: "\<And>index shard uuid. results (index, shard) = Some (Shard_generation uuid)
      \<Longrightarrow> held_generation sys' index shard uuid \<and> shards entry (index, shard)
            = Some (Snapshots_In_Progress.Shard_success (Shard_generation uuid))"
  proof -
    fix index shard uuid
    assume "results (index, shard) = Some (Shard_generation uuid)"
    with results have succ: "shards entry (index, shard) = Some (Snapshots_In_Progress.Shard_success (Shard_generation uuid))"
      by (auto simp: entry_shard_results_def split: option.splits shard_status.splits)
    with entry entries' show "held_generation sys' index shard uuid \<and> shards entry (index, shard)
            = Some (Snapshots_In_Progress.Shard_success (Shard_generation uuid))"
      by (auto simp: held_generation_def shard_held_def)
  qed
  from member obtain root where root: "root \<in> snapshot_shard_blobs snapshot_id results"
    and "blob_name = root \<or> blob_name \<in> blob_children (system_store (system_common sys)) root"
    by (auto simp: finalize_results_protects_def blob_closure_def)
  then consider (self) "blob_name = root" | (child) "blob_name \<in> blob_children (system_store (system_common sys)) root"
    by blast
  then show ?thesis
  proof cases
    case self
    from root show ?thesis
    proof (cases rule: snapshot_shard_blobs_cases)
      case (snapshot_blob index shard)
      with self entry snap show ?thesis
        by (auto simp: newly_ok_def entry_snapshots_def image_def intro!: bexI[of _ entry])
    next
      case (generation_blob index shard uuid)
      from held[OF generation_blob(2)] self generation_blob show ?thesis
        by (auto simp: newly_ok_def generation_blobs_def store)
    qed
  next
    case child
    from root show ?thesis
    proof (cases rule: snapshot_shard_blobs_cases)
      case (snapshot_blob index shard)
      from results snapshot_blob(2) obtain generation where gen: "results (index, shard) = Some generation"
        by auto
      from covered[unfolded finalize_results_covered_def, rule_format, OF gen] obtain uuid where
        generation: "generation = Shard_generation uuid"
        and sub: "blob_children (system_store (system_common sys)) (Shard_snapshot_blob index shard snapshot_id)
                  \<subseteq> blob_children (system_store (system_common sys)) (Shard_generation_blob index shard uuid)"
        by blast
      from child snapshot_blob(1) sub have "blob_name \<in> blob_children (system_store (system_common sys))
          (Shard_generation_blob index shard uuid)" by blast
      with held[of index shard uuid] gen generation show ?thesis
        by (auto simp: newly_ok_def generation_blobs_def store)
    next
      case (generation_blob index shard uuid)
      from held[OF generation_blob(2)] child generation_blob show ?thesis
        by (auto simp: newly_ok_def generation_blobs_def store)
    qed
  qed
qed

lemma finalize_part:
  assumes reachable: "system_reachable sys" and guarantee: "system_guarantee sys"
    and live: "live_set sys" and live': "live_set sys'"
    and step: "system_step participants sys sys'" and not_removal: "Removal_component \<notin> participants"
    and member: "blob_name \<in> finalize_protects (system_finalize sys') (finalize_view (system_common sys'))"
  shows "blob_name \<in> system_protected (removal_shared_of sys) \<or> newly_ok sys sys' blob_name"
proof (cases "Finalize_component \<in> participants")
  case False
  from finalize_protects_unmoved[OF reachable guarantee step False] member
  have "blob_name \<in> finalize_protects (system_finalize sys) (finalize_view (system_common sys))" by simp
  then show ?thesis by (simp add: system_protected_views)
next
  case True
  from guarantee have root_g: "root_guarantee (system_root sys) (root_view (system_common sys))"
    and finalize_g: "finalizer_guarantee (system_finalize sys) (finalize_view (system_common sys))"
    by (simp_all add: system_guarantee_def)
  from live have base: "live_set_base sys" by (simp add: live_set_def)
  from live' have base': "live_set_base sys'" by (simp add: live_set_def)
  from base have links: "snapshot_links sys" by (simp add: live_set_base_def)
  from links have finalize_slot: "link_finalize_slot sys" by (simp add: snapshot_links_def)
  from base' have clinks': "container_links sys'" by (simp add: live_set_base_def)
  from clinks' have register': "link_register_safe sys'" by (simp add: container_links_def)
  have in_finalize: "blob_name \<in> finalize_protects (system_finalize sys) (finalize_view (system_common sys))
                     \<Longrightarrow> blob_name \<in> system_protected (removal_shared_of sys)"
    by (simp add: system_protected_views)
  from system_step_finalize_cases[OF step True] not_removal
  have cases: "(\<exists>shared'. finalizer_step (system_finalize sys) (finalize_view (system_common sys)) None
                       (system_finalize sys') shared'
                    \<and> system_common sys' = finalize_inject shared' (system_common sys)
                    \<and> Root_component \<notin> participants)
         \<or> (\<exists>request. finalizer_step (system_finalize sys) (finalize_view (system_common sys))
                           (Some (Finalize_requested request)) (system_finalize sys')
                           (finalize_view (system_common sys))
                    \<and> system_common sys' = system_common sys \<and> Root_component \<notin> participants
                    \<and> sip_step (system_sip sys) (Some (Send_finalize_request request)) (system_sip sys'))
         \<or> (\<exists>request. finalizer_step (system_finalize sys) (finalize_view (system_common sys))
                           (Some (Root_write_sent request)) (system_finalize sys')
                           (finalize_view (system_common sys))
                    \<and> system_common sys' = system_common sys \<and> Root_component \<in> participants)
         \<or> (\<exists>result shared'. finalizer_step (system_finalize sys) (finalize_view (system_common sys))
                              (Some (Root_published result)) (system_finalize sys')
                              (finalize_view (system_common sys))
                    \<and> root_protocol_step (system_root sys) (root_view (system_common sys))
                          (Some (Root_answered result)) (system_root sys') shared'
                    \<and> system_common sys' = root_inject shared' (system_common sys))
         \<or> (\<exists>response. finalizer_step (system_finalize sys) (finalize_view (system_common sys))
                           (Some (Finalize_reported response)) (system_finalize sys')
                           (finalize_view (system_common sys))
                    \<and> system_common sys' = system_common sys \<and> Root_component \<notin> participants)"
    by blast
  from cases show ?thesis
  proof (elim disjE exE conjE)
    fix shared'
    assume fstep: "finalizer_step (system_finalize sys) (finalize_view (system_common sys)) None
                       (system_finalize sys') shared'"
      and common: "system_common sys' = finalize_inject shared' (system_common sys)"
    have view': "finalize_view (system_common sys') = shared'" by (simp add: common finalize_view_inject)
    from finalize_step_new[OF finalize_g fstep] member view'
    have "blob_name \<in> finalize_protects (system_finalize sys) (finalize_view (system_common sys))
       \<or> (\<exists>snapshot_id results expected existing metas.
                   system_finalize sys = Some (Read_existing_data snapshot_id results expected)
                   \<and> blob_name \<in> snapshot_metadata_blobs snapshot_id metas
                   \<and> repository_data_at (system_store (system_common sys)) expected = Some existing
                   \<and> (\<forall>index uuid. metas index = Some uuid
                         \<longrightarrow> reuses_index_metadata existing index uuid
                             \<or> uuid \<notin> chosen_uuids (system_common sys)))"
      by (auto simp: finalize_view_def)
    then show ?thesis
    proof
      assume "blob_name \<in> finalize_protects (system_finalize sys) (finalize_view (system_common sys))"
      then show ?thesis by (rule disjI1[OF in_finalize])
    next
      assume "\<exists>snapshot_id results expected existing metas.
                   system_finalize sys = Some (Read_existing_data snapshot_id results expected)
                   \<and> blob_name \<in> snapshot_metadata_blobs snapshot_id metas
                   \<and> repository_data_at (system_store (system_common sys)) expected = Some existing
                   \<and> (\<forall>index uuid. metas index = Some uuid
                         \<longrightarrow> reuses_index_metadata existing index uuid
                             \<or> uuid \<notin> chosen_uuids (system_common sys))"
      then obtain snapshot_id results expected existing metas where
        position: "system_finalize sys = Some (Read_existing_data snapshot_id results expected)"
        and named: "blob_name \<in> snapshot_metadata_blobs snapshot_id metas"
        and at: "repository_data_at (system_store (system_common sys)) expected = Some existing"
        and fresh: "\<forall>index uuid. metas index = Some uuid
                      \<longrightarrow> reuses_index_metadata existing index uuid \<or> uuid \<notin> chosen_uuids (system_common sys)"
        by blast
      from finalize_position_entry[OF guarantee finalize_slot position] have
        entry: "snapshot_id \<in> entry_snapshots (system_sip sys)" by simp
      from named have "blob_name = Snapshot_info_blob snapshot_id \<or> blob_name = Global_metadata_blob snapshot_id
          \<or> (\<exists>index uuid. blob_name = Index_metadata_blob index uuid \<and> metas index = Some uuid)"
        by (auto simp: snapshot_metadata_blobs_def)
      then show ?thesis
      proof (elim disjE exE conjE)
        assume "blob_name = Snapshot_info_blob snapshot_id"
        with entry show ?thesis by (auto simp: newly_ok_def)
      next
        assume "blob_name = Global_metadata_blob snapshot_id"
        with entry show ?thesis by (auto simp: newly_ok_def)
      next
        fix index uuid
        assume name: "blob_name = Index_metadata_blob index uuid" and meta: "metas index = Some uuid"
        from fresh meta have "reuses_index_metadata existing index uuid \<or> uuid \<notin> chosen_uuids (system_common sys)"
          by blast
        then show ?thesis
        proof
          assume "reuses_index_metadata existing index uuid"
          then obtain other where "other \<in> snapshots existing"
            and "index_meta_data_generations existing other index = Some uuid"
            by (auto simp: reuses_index_metadata_def)
          then have "blob_name \<in> reachable_blobs (system_store (system_common sys)) existing"
            using name by (auto simp: reachable_blobs_def blob_closure_def referenced_blobs_def
                snapshot_references_def)
          with position at have "blob_name \<in> finalize_protects (system_finalize sys) (finalize_view (system_common sys))"
            by (auto simp: finalize_protects_def finalize_position_footprint_def finalize_expected_protects_def
                finalize_view_def)
          then show ?thesis by (rule disjI1[OF in_finalize])
        next
          assume "uuid \<notin> chosen_uuids (system_common sys)"
          with name show ?thesis by (auto simp: newly_ok_def)
        qed
      qed
    qed
  next
    fix request
    assume fstep: "finalizer_step (system_finalize sys) (finalize_view (system_common sys))
                           (Some (Finalize_requested request)) (system_finalize sys')
                           (finalize_view (system_common sys))"
      and common: "system_common sys' = system_common sys" and not_root: "Root_component \<notin> participants"
      and sstep: "sip_step (system_sip sys) (Some (Send_finalize_request request)) (system_sip sys')"
    from finalize_step_new[OF finalize_g fstep] member common
    have "blob_name \<in> finalize_protects (system_finalize sys) (finalize_view (system_common sys))
         \<or> (\<exists>snapshot_id expected request_results.
               request = Finalize_start snapshot_id expected request_results
               \<and> blob_name \<in> finalize_position_footprint (system_store (system_common sys))
                                    (Read_existing_data snapshot_id request_results expected))"
      by (cases request) auto
    then show ?thesis
    proof
      assume "blob_name \<in> finalize_protects (system_finalize sys) (finalize_view (system_common sys))"
      then show ?thesis by (rule disjI1[OF in_finalize])
    next
      assume "\<exists>snapshot_id expected request_results.
               request = Finalize_start snapshot_id expected request_results
               \<and> blob_name \<in> finalize_position_footprint (system_store (system_common sys))
                                    (Read_existing_data snapshot_id request_results expected)"
      then obtain snapshot_id expected request_results where request: "request = Finalize_start snapshot_id expected request_results"
        and footprint: "blob_name \<in> finalize_position_footprint (system_store (system_common sys))
                                    (Read_existing_data snapshot_id request_results expected)" by blast
      from footprint have "blob_name \<in> finalize_results_protects (system_store (system_common sys))
                                              (Read_existing_data snapshot_id request_results expected)
          \<or> blob_name \<in> finalize_expected_protects (system_store (system_common sys))
                                              (Read_existing_data snapshot_id request_results expected)"
        by (auto simp: finalize_position_footprint_def)
      then show ?thesis
      proof
        assume results_member: "blob_name \<in> finalize_results_protects (system_store (system_common sys))
                                              (Read_existing_data snapshot_id request_results expected)"
        from fstep request have covered: "finalize_results_covered (system_store (system_common sys)) snapshot_id request_results"
          by (auto simp: finalizer_step_def finalize_start_def finalize_view_def)
        from sstep request have sstep': "sip_step (system_sip sys)
            (Some (Send_finalize_request (Finalize_start snapshot_id expected request_results))) (system_sip sys')"
          by simp
        from finalize_results_gap[OF sstep' _ covered results_member] common show ?thesis by simp
      next
        assume "blob_name \<in> finalize_expected_protects (system_store (system_common sys))
                                              (Read_existing_data snapshot_id request_results expected)"
        have eq_store: "system_store (system_common sys') = system_store (system_common sys)" by (simp add: common)
        from fstep have pos': "system_finalize sys' = Some (Read_existing_data snapshot_id request_results expected)"
          using request by (auto simp: finalizer_step_def finalize_start_def)
        from \<open>blob_name \<in> finalize_expected_protects _ _\<close> have "blob_name \<in> finalize_expected_protects
            (system_store (system_common sys')) (Read_existing_data snapshot_id request_results expected)"
          by (simp add: eq_store)
        from finalize_expected_in_root[OF base' pos' this]
        have "blob_name \<in> root_protects (system_root sys') (root_view (system_common sys'))" .
        with root_protects_unmoved[OF reachable guarantee step not_root]
        show ?thesis by (simp add: system_protected_views)
      qed
    qed
  next
    fix request
    assume fstep: "finalizer_step (system_finalize sys) (finalize_view (system_common sys))
                           (Some (Root_write_sent request)) (system_finalize sys')
                           (finalize_view (system_common sys))"
      and common: "system_common sys' = system_common sys"
    from finalize_step_new[OF finalize_g fstep] member[unfolded common]
    show ?thesis by (cases request) (auto simp: system_protected_views)
  next
    fix result shared'
    assume fstep: "finalizer_step (system_finalize sys) (finalize_view (system_common sys))
                              (Some (Root_published result)) (system_finalize sys')
                              (finalize_view (system_common sys))"
      and rstep: "root_protocol_step (system_root sys) (root_view (system_common sys))
                          (Some (Root_answered result)) (system_root sys') shared'"
      and common: "system_common sys' = root_inject shared' (system_common sys)"
    from rstep obtain new where rset: "root_set_safe_generation new (system_root sys) (root_view (system_common sys))
          (system_root sys') shared'" and result': "result = Published new"
      by (auto simp: root_protocol_step_def)
    have store_eq: "root_store shared' = system_store (system_common sys)"
      using rset by (auto simp: root_set_safe_generation_def root_view_def)
    have fview: "finalize_view (system_common sys') = finalize_view (system_common sys)"
      by (simp add: common finalize_view_def root_inject_def store_eq)
    have m': "blob_name \<in> finalize_protects (system_finalize sys') (finalize_view (system_common sys))"
      using member fview by simp
    from finalize_step_new[OF finalize_g fstep m'] result'
    have cases': "blob_name \<in> finalize_protects (system_finalize sys) (finalize_view (system_common sys))
          \<or> blob_name = Index_generation_blob new"
      by auto
    then show ?thesis
    proof
      assume "blob_name \<in> finalize_protects (system_finalize sys) (finalize_view (system_common sys))"
      then show ?thesis by (rule disjI1[OF in_finalize])
    next
      assume name: "blob_name = Index_generation_blob new"
      from fstep result' obtain snapshot_id expected existing new_data cleanup where
        local': "system_finalize sys' = Some (Report_finalized snapshot_id expected existing new_data new cleanup)"
        by (auto simp: finalizer_step_def finalize_receive_published_def)
      from register'[unfolded link_register_safe_def] local'
      have gen: "generation (system_metadata (system_common sys')) = new" by auto
      have view': "root_view (system_common sys') = shared'" by (simp add: common root_view_inject)
      from gen view' have "generation (root_metadata shared') = new" by (metis root_shared.select_convs(2) root_view_def)
      with name have m2: "blob_name \<in> root_protects (system_root sys') shared'"
        by (simp add: root_protects_def root_kept_roots_def)
      from subsetD[OF root_step_new[OF root_g rstep] m2]
      have "blob_name \<in> root_protects (system_root sys) (root_view (system_common sys))" by simp
      then show ?thesis by (simp add: system_protected_views)
    qed
  next
    fix response
    assume fstep: "finalizer_step (system_finalize sys) (finalize_view (system_common sys))
                           (Some (Finalize_reported response)) (system_finalize sys')
                           (finalize_view (system_common sys))"
      and common: "system_common sys' = system_common sys"
    from finalize_step_new[OF finalize_g fstep] member[unfolded common]
    show ?thesis by (cases response) (auto simp: system_protected_views)
  qed
qed


lemma delete_part:
  assumes reachable: "system_reachable sys" and guarantee: "system_guarantee sys"
    and live: "live_set sys" and live': "live_set sys'"
    and step: "system_step participants sys sys'" and not_removal: "Removal_component \<notin> participants"
    and member: "blob_name \<in> delete_protects (system_delete sys') (delete_view (system_common sys'))"
  shows "blob_name \<in> system_protected (removal_shared_of sys) \<or> newly_ok sys sys' blob_name"
proof (cases "Delete_component \<in> participants")
  case False
  from delete_protects_unmoved[OF reachable guarantee step False] member
  have "blob_name \<in> delete_protects (system_delete sys) (delete_view (system_common sys))" by simp
  then show ?thesis by (simp add: system_protected_views)
next
  case True
  from guarantee have root_g: "root_guarantee (system_root sys) (root_view (system_common sys))"
    and delete_g: "delete_guarantee (system_delete sys) (delete_view (system_common sys))"
    by (simp_all add: system_guarantee_def)
  from live' have base': "live_set_base sys'" by (simp add: live_set_def)
  from base' have clinks': "container_links sys'" by (simp add: live_set_base_def)
  from clinks' have register': "link_register_safe sys'" by (simp add: container_links_def)
  have in_delete: "blob_name \<in> delete_protects (system_delete sys) (delete_view (system_common sys))
                     \<Longrightarrow> blob_name \<in> system_protected (removal_shared_of sys)"
    by (simp add: system_protected_views)
  from system_step_delete_cases[OF step True] not_removal
  have cases: "(\<exists>shared'. delete_step (system_delete sys) (delete_view (system_common sys)) None
                       (system_delete sys') shared'
                    \<and> system_common sys' = delete_inject shared' (system_common sys)
                    \<and> Root_component \<notin> participants)
         \<or> (\<exists>request. delete_step (system_delete sys) (delete_view (system_common sys))
                           (Some (Delete_requested request)) (system_delete sys')
                           (delete_view (system_common sys))
                    \<and> system_common sys' = system_common sys \<and> Root_component \<notin> participants)
         \<or> (\<exists>request. delete_step (system_delete sys) (delete_view (system_common sys))
                           (Some (Delete_write_sent request)) (system_delete sys')
                           (delete_view (system_common sys))
                    \<and> system_common sys' = system_common sys \<and> Root_component \<in> participants)
         \<or> (\<exists>result preserved shared'. delete_step (system_delete sys) (delete_view (system_common sys))
                              (Some (Delete_published result preserved)) (system_delete sys')
                              (delete_view (system_common sys))
                    \<and> root_protocol_step (system_root sys) (root_view (system_common sys))
                          (Some (Root_answered result)) (system_root sys') shared'
                    \<and> system_common sys' = root_inject shared' (system_common sys))
         \<or> (\<exists>response. delete_step (system_delete sys) (delete_view (system_common sys))
                           (Some (Delete_reported response)) (system_delete sys')
                           (delete_view (system_common sys))
                    \<and> system_common sys' = system_common sys \<and> Root_component \<notin> participants)"
    by blast
  from cases show ?thesis
  proof (elim disjE exE conjE)
    fix shared'
    assume dstep: "delete_step (system_delete sys) (delete_view (system_common sys)) None
                       (system_delete sys') shared'"
      and common: "system_common sys' = delete_inject shared' (system_common sys)"
    have view': "delete_view (system_common sys') = shared'" by (simp add: common delete_view_inject)
    from delete_step_new[OF delete_g dstep] member view'
    have "blob_name \<in> delete_protects (system_delete sys) (delete_view (system_common sys))
       \<or> (\<exists>index shard uuid. blob_name = Shard_generation_blob index shard uuid
                              \<and> uuid \<notin> chosen_uuids (system_common sys))"
      by (auto simp: delete_view_def)
    then show ?thesis
    proof
      assume "blob_name \<in> delete_protects (system_delete sys) (delete_view (system_common sys))"
      then show ?thesis by (rule disjI1[OF in_delete])
    next
      assume "\<exists>index shard uuid. blob_name = Shard_generation_blob index shard uuid
                              \<and> uuid \<notin> chosen_uuids (system_common sys)"
      then show ?thesis by (auto simp: newly_ok_def)
    qed
  next
    fix request
    assume dstep: "delete_step (system_delete sys) (delete_view (system_common sys))
                           (Some (Delete_requested request)) (system_delete sys')
                           (delete_view (system_common sys))"
      and common: "system_common sys' = system_common sys" and not_root: "Root_component \<notin> participants"
    from delete_step_new[OF delete_g dstep] member common
    have "blob_name \<in> delete_protects (system_delete sys) (delete_view (system_common sys))
         \<or> (\<exists>targets expected. request = Delete_start targets expected
               \<and> blob_name \<in> delete_expected_protects (system_store (system_common sys))
                                    (List_root_blobs targets expected))"
      by (cases request) auto
    then show ?thesis
    proof
      assume "blob_name \<in> delete_protects (system_delete sys) (delete_view (system_common sys))"
      then show ?thesis by (rule disjI1[OF in_delete])
    next
      assume "\<exists>targets expected. request = Delete_start targets expected
               \<and> blob_name \<in> delete_expected_protects (system_store (system_common sys))
                                    (List_root_blobs targets expected)"
      then obtain targets expected where request: "request = Delete_start targets expected"
        and footprint: "blob_name \<in> delete_expected_protects (system_store (system_common sys))
                                    (List_root_blobs targets expected)" by blast
      have eq_store: "system_store (system_common sys') = system_store (system_common sys)" by (simp add: common)
      from dstep have pos': "system_delete sys' = Some (List_root_blobs targets expected)"
        using request by (auto simp: delete_step_def delete_start_def)
      from footprint have "blob_name \<in> delete_expected_protects (system_store (system_common sys'))
          (List_root_blobs targets expected)" by (simp add: eq_store)
      from delete_expected_in_root[OF base' pos' this]
      have "blob_name \<in> root_protects (system_root sys') (root_view (system_common sys'))" .
      with root_protects_unmoved[OF reachable guarantee step not_root]
      show ?thesis by (simp add: system_protected_views)
    qed
  next
    fix request
    assume dstep: "delete_step (system_delete sys) (delete_view (system_common sys))
                           (Some (Delete_write_sent request)) (system_delete sys')
                           (delete_view (system_common sys))"
      and common: "system_common sys' = system_common sys"
    from delete_step_new[OF delete_g dstep] member[unfolded common]
    show ?thesis by (cases request) (auto simp: system_protected_views)
  next
    fix result preserved shared'
    assume dstep: "delete_step (system_delete sys) (delete_view (system_common sys))
                              (Some (Delete_published result preserved)) (system_delete sys')
                              (delete_view (system_common sys))"
      and rstep: "root_protocol_step (system_root sys) (root_view (system_common sys))
                          (Some (Root_answered result)) (system_root sys') shared'"
      and common: "system_common sys' = root_inject shared' (system_common sys)"
    from rstep obtain new where rset: "root_set_safe_generation new (system_root sys) (root_view (system_common sys))
          (system_root sys') shared'" and result': "result = Published new"
      by (auto simp: root_protocol_step_def)
    have store_eq: "root_store shared' = system_store (system_common sys)"
      using rset by (auto simp: root_set_safe_generation_def root_view_def)
    have dview: "delete_view (system_common sys') = delete_view (system_common sys)"
      by (simp add: common delete_view_def root_inject_def store_eq)
    have m': "blob_name \<in> delete_protects (system_delete sys') (delete_view (system_common sys))"
      using member dview by simp
    from delete_step_new[OF delete_g dstep m'] result'
    have cases': "blob_name \<in> delete_protects (system_delete sys) (delete_view (system_common sys))
          \<or> blob_name = Index_generation_blob new"
      by auto
    then show ?thesis
    proof
      assume "blob_name \<in> delete_protects (system_delete sys) (delete_view (system_common sys))"
      then show ?thesis by (rule disjI1[OF in_delete])
    next
      assume name: "blob_name = Index_generation_blob new"
      from dstep result' obtain run rewrite_map new_data where
        local': "system_delete sys' = Some (Report_deleted run rewrite_map new_data new
                    (delete_removals run rewrite_map new_data new preserved))"
        by (auto simp: delete_step_def delete_receive_published_def)
      from register'[unfolded link_register_safe_def] local'
      have gen: "generation (system_metadata (system_common sys')) = new" by auto
      have view': "root_view (system_common sys') = shared'" by (simp add: common root_view_inject)
      from gen view' have "generation (root_metadata shared') = new" by (metis root_shared.select_convs(2) root_view_def)
      with name have m2: "blob_name \<in> root_protects (system_root sys') shared'"
        by (simp add: root_protects_def root_kept_roots_def)
      from subsetD[OF root_step_new[OF root_g rstep] m2]
      have "blob_name \<in> root_protects (system_root sys) (root_view (system_common sys))" by simp
      then show ?thesis by (simp add: system_protected_views)
    qed
  next
    fix response
    assume dstep: "delete_step (system_delete sys) (delete_view (system_common sys))
                           (Some (Delete_reported response)) (system_delete sys')
                           (delete_view (system_common sys))"
      and common: "system_common sys' = system_common sys"
    from delete_step_new[OF delete_g dstep] member[unfolded common]
    show ?thesis by (cases response) (auto simp: system_protected_views)
  qed
qed

lemma restore_part:
  assumes reachable: "system_reachable sys" and guarantee: "system_guarantee sys"
    and live: "live_set sys"
    and step: "system_step participants sys sys'"
    and member: "blob_name \<in> restore_protects (system_restore sys') (restore_view (system_common sys'))"
  shows "blob_name \<in> system_protected (removal_shared_of sys)"
proof (cases "Restore_component \<in> participants")
  case False
  from restore_protects_unmoved[OF reachable guarantee step False] member
  have "blob_name \<in> restore_protects (system_restore sys) (restore_view (system_common sys))" by simp
  then show ?thesis by (simp add: system_protected_views)
next
  case True
  from guarantee have restore_g: "restore_guarantee (system_restore sys) (restore_view (system_common sys))"
    by (simp add: system_guarantee_def)
  from system_step_restore_cases'[OF step True] show ?thesis
  proof
    assume "\<exists>shared'. restore_step (system_restore sys) (restore_view (system_common sys)) None
                       (system_restore sys') shared'
                    \<and> system_common sys' = restore_inject shared' (system_common sys)"
    then obtain shared' where rstep: "restore_step (system_restore sys) (restore_view (system_common sys)) None
                       (system_restore sys') shared'"
      and common: "system_common sys' = restore_inject shared' (system_common sys)" by blast
    from restore_step_shared[OF rstep] have same: "shared' = restore_view (system_common sys)" .
    have view': "restore_view (system_common sys') = restore_view (system_common sys)"
      using same by (simp add: common restore_view_inject)
    have "restore_protects (system_restore sys') (restore_view (system_common sys))
          \<subseteq> restore_protects (system_restore sys) (restore_view (system_common sys))"
      using restore_step_guarantee_and_footprint[OF restore_g rstep] same by simp
    with member view' show ?thesis by (auto simp: system_protected_views)
  next
    assume "\<exists>marker. restore_step (system_restore sys) (restore_view (system_common sys))
                           (Some (Restore_marker_sent marker)) (system_restore sys') (restore_view (system_common sys))
                    \<and> restore_starts_safe sys (system_restore sys')
                    \<and> Root_component \<notin> participants
                    \<and> system_common sys' = system_common sys"
    then obtain marker where rstep: "restore_step (system_restore sys) (restore_view (system_common sys))
                           (Some (Restore_marker_sent marker)) (system_restore sys') (restore_view (system_common sys))"
      and safe: "restore_starts_safe sys (system_restore sys')"
      and not_root: "Root_component \<notin> participants"
      and common: "system_common sys' = system_common sys" by blast
    from rstep show ?thesis
    proof (cases rule: restore_step_cases)
      case (start snapshot_id indices include_global_state expected)
      from start(2)[unfolded restore_start_def] obtain key repository_data where
        none: "restore_runs (system_restore sys) key = None"
        and at: "repository_data_at (restore_store (restore_view (system_common sys))) expected = Some repository_data"
        and restorable: "restorable_data (restore_store (restore_view (system_common sys))) repository_data snapshot_id"
        and local': "system_restore sys' = (system_restore sys)\<lparr>restore_runs := (restore_runs (system_restore sys))
             (key \<mapsto> restore_new_run snapshot_id repository_data include_global_state indices)\<rparr>"
        by blast
      from restore_protects_insert[OF none, of "system_restore sys'" "restore_new_run snapshot_id repository_data include_global_state indices"
          "restore_view (system_common sys)"] local'
      have "restore_protects (system_restore sys') (restore_view (system_common sys))
            \<subseteq> restore_protects (system_restore sys) (restore_view (system_common sys))
              \<union> restore_run_protects (restore_store (restore_view (system_common sys)))
                   (restore_new_run snapshot_id repository_data include_global_state indices)" by simp
      moreover have "restore_view (system_common sys') = restore_view (system_common sys)" by (simp add: common)
      ultimately have "blob_name \<in> restore_protects (system_restore sys) (restore_view (system_common sys))
          \<or> blob_name \<in> reachable_blobs (system_store (system_common sys)) repository_data"
        using member restore_new_run_reachable[OF restorable] by (auto simp: restore_view_def)
      then show ?thesis
      proof
        assume "blob_name \<in> restore_protects (system_restore sys) (restore_view (system_common sys))"
        then show ?thesis by (simp add: system_protected_views)
      next
        assume reach: "blob_name \<in> reachable_blobs (system_store (system_common sys)) repository_data"
        have new_run: "restore_runs (system_restore sys') key
                       = Some (restore_new_run snapshot_id repository_data include_global_state indices)"
          using local' by simp
        from safe[unfolded restore_starts_safe_def, rule_format, OF new_run] none
        have "repository_data_at (system_store (system_common sys)) (safe_generation (system_sip sys))
                = Some repository_data" "generation (system_metadata (system_common sys)) = safe_generation (system_sip sys)"
          by (auto simp: restore_new_run_def)
        with reach have "blob_name \<in> root_protects (system_root sys) (root_view (system_common sys))"
          by (auto simp: root_protects_def safe_generation_blobs_def root_view_def)
        then show ?thesis by (simp add: system_protected_views)
      qed
    next
      case (finish key run)
      have "restore_protects (system_restore sys') (restore_view (system_common sys))
          \<subseteq> restore_protects (system_restore sys) (restore_view (system_common sys))"
        using restore_step_guarantee_and_footprint[OF restore_g rstep] finish(1) by simp
      with member common show ?thesis by (auto simp: system_protected_views)
    next
      case (snapshot_info key) then show ?thesis by simp
    next
      case (global_metadata key) then show ?thesis by simp
    next
      case (index_metadata key index) then show ?thesis by simp
    next
      case (start_shards key) then show ?thesis by simp
    next
      case (shard_snapshot key index shard) then show ?thesis by simp
    next
      case (data_blob key index shard uuid) then show ?thesis by simp
    qed
  qed
qed


subsection \<open>The protected set after a step of the others\<close>

lemma protected_new:
  assumes reachable: "system_reachable sys" and guarantee: "system_guarantee sys"
    and live: "live_set sys" and live': "live_set sys'"
    and step: "system_step participants sys sys'" and not_removal: "Removal_component \<notin> participants"
    and member: "blob_name \<in> system_protected (removal_shared_of sys')"
  shows "blob_name \<in> system_protected (removal_shared_of sys) \<or> newly_ok sys sys' blob_name"
proof -
  from member have "blob_name \<in> marker_blobs (system_store (system_common sys')) (system_markers (system_common sys'))
      \<or> blob_name \<in> shard_protects (system_shard sys') (shard_view (system_common sys'))
      \<or> blob_name \<in> root_protects (system_root sys') (root_view (system_common sys'))
      \<or> blob_name \<in> finalize_protects (system_finalize sys') (finalize_view (system_common sys'))
      \<or> blob_name \<in> delete_protects (system_delete sys') (delete_view (system_common sys'))
      \<or> blob_name \<in> restore_protects (system_restore sys') (restore_view (system_common sys'))"
    by (simp add: system_protected_views)
  then show ?thesis
  proof (elim disjE)
    assume mm: "blob_name \<in> marker_blobs (system_store (system_common sys')) (system_markers (system_common sys'))"
    from live' have "link_markers_exact sys'" by (simp add: live_set_def)
    from marker_blobs_held[OF this mm] show ?thesis by (auto simp: newly_ok_def)
  next
    assume "blob_name \<in> shard_protects (system_shard sys') (shard_view (system_common sys'))"
    from shard_part[OF reachable guarantee live live' step this] show ?thesis .
  next
    assume "blob_name \<in> root_protects (system_root sys') (root_view (system_common sys'))"
    from root_part[OF reachable guarantee live live' step this] show ?thesis .
  next
    assume "blob_name \<in> finalize_protects (system_finalize sys') (finalize_view (system_common sys'))"
    from finalize_part[OF reachable guarantee live live' step not_removal this] show ?thesis .
  next
    assume "blob_name \<in> delete_protects (system_delete sys') (delete_view (system_common sys'))"
    from delete_part[OF reachable guarantee live live' step not_removal this] show ?thesis .
  next
    assume "blob_name \<in> restore_protects (system_restore sys') (restore_view (system_common sys'))"
    from restore_part[OF reachable guarantee live step this] show ?thesis by blast
  qed
qed

lemma removal_listed_blobs_unprotected:
  assumes live: "live_set sys" and others: "others_step Removal_component sys sys'"
  shows "system_removal.rely_removal_listed_blobs_unprotected
             (system_removal sys)
             (removal_shared_of sys)
             (removal_shared_of sys')"
proof -
  from others obtain participants where reachable: "system_reachable sys"
    and guarantee: "system_guarantee sys" and not_removal: "Removal_component \<notin> participants"
    and step: "system_step participants sys sys'" by (auto simp: others_step_def)
  from live_set_step[OF reachable guarantee live step] have live': "live_set sys'" .
  from system_step_frame_locals[OF step] not_removal
  have same: "system_removal sys' = system_removal sys" by simp
  from live have used: "live_used_uuids sys" and fresh: "live_fresh_snapshots sys"
    by (simp_all add: live_set_def live_set_base_def)
  from live' have unlisted': "link_held_unlisted sys'" by (simp add: live_set_def)
  show ?thesis unfolding system_removal.rely_removal_listed_blobs_unprotected_def
  proof (intro allI impI)
    fix key rem_record blob_name
    assume has_record: "removal_records (system_removal sys) key = Some rem_record"
      and listed: "blob_name \<in> removal_blobs_left rem_record"
      and unprotected: "blob_name \<notin> system_protected (removal_shared_of sys)"
    show "blob_name \<notin> system_protected (removal_shared_of sys')"
    proof
      assume "blob_name \<in> system_protected (removal_shared_of sys')"
      from protected_new[OF reachable guarantee live live' step not_removal this] unprotected
      have "newly_ok sys sys' blob_name" by blast
      then show False
      proof -
        from \<open>newly_ok sys sys' blob_name\<close> consider
            (held_case) index shard uuid where "held_generation sys' index shard uuid"
              "blob_name \<in> generation_blobs (system_store (system_common sys')) index shard uuid"
          | (uuid_case) uuid where "blob_uuid blob_name = Some uuid" "uuid \<notin> chosen_uuids (system_common sys)"
          | (snapshot_case) snapshot_id where "blob_derived_snapshot blob_name = Some snapshot_id"
              "snapshot_id \<in> entry_snapshots (system_sip sys) \<or> snapshot_id \<notin> system_created sys"
          unfolding newly_ok_def by blast
        then show False
        proof cases
          case (held_case index shard uuid)
          have "removal_records (system_removal sys') key = Some rem_record" using has_record same by simp
          from unlisted'[unfolded link_held_unlisted_def, rule_format, OF this held_case(1)]
          have "removal_blobs_left rem_record \<inter> generation_blobs (system_store (system_common sys')) index shard uuid = {}" .
          with listed held_case(2) show False by blast
        next
          case (uuid_case uuid)
          with used has_record listed show False
            by (auto simp: live_used_uuids_def removal_record_blobs_def ran_def)
        next
          case (snapshot_case snapshot_id)
          with fresh has_record listed show False
            by (auto simp: live_fresh_snapshots_def removal_record_blobs_def ran_def)
        qed
      qed
    qed
  qed
qed

end

end
