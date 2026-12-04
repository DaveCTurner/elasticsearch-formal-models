theory System_Listed_Footprints
  imports System_Closure
begin

section \<open>The blobs a step of the others may newly protect\<close>

text \<open>
  The proof of @{text obligation_removal_listed_blobs_unprotected} (the last obligation of the
  rely of the removal tails). A blob a tail still has to remove, and that is not protected at the
  state before a step of the other components, is not protected at the state after it. The proof
  is over two states: a blob protected after the step and not before is one of three kinds
  (@{text newly_ok}): a blob of a generation the master holds after the step (the held-generation
  clause lists none), a blob whose uuid the step chose (every uuid on a list was chosen before),
  or a blob named after a snapshot that has an entry at the state before the step or is not created
  (the snapshot-named blobs on a list are named after a snapshot that is created and has no entry).
  This theory has the definition, the footprint of each component after one of its own steps, and
  the facts about the root that the footprints use.
\<close>

subsection \<open>The blobs a step may newly protect\<close>

definition newly_ok :: "system \<Rightarrow> system \<Rightarrow> blob_name \<Rightarrow> bool"
  where "newly_ok sys sys' blob_name =
    ((\<exists>index shard uuid. held_generation sys' index shard uuid
                         \<and> blob_name \<in> generation_blobs
                                           (system_store (system_common sys'))
                                           index
                                           shard
                                           uuid)
     \<or> (\<exists>uuid. blob_uuid blob_name = Some uuid \<and> uuid \<notin> chosen_uuids (system_common sys))
     \<or> (\<exists>snapshot_id. blob_derived_snapshot blob_name = Some snapshot_id
                      \<and> (snapshot_id \<in> entry_snapshots (system_sip sys)
                         \<or> snapshot_id \<notin> system_created sys)))"

lemma snapshot_status_blobs_held:
  assumes "link_snapshot_statuses_exact sys"
    and "blob_name \<in> snapshot_status_blobs (system_store (system_common sys)) (system_snapshot_statuses (system_common sys))"
  shows "\<exists>index shard uuid. held_generation sys index shard uuid
                            \<and> blob_name \<in> generation_blobs
                                              (system_store (system_common sys))
                                              index
                                              shard
                                              uuid"
proof -
  from snapshot_status_blobs_member[OF assms(2)] obtain snapshot_id index shard uuid where
    status: "Init_shard_snapshot_status snapshot_id index shard (Shard_generation uuid) \<in> system_snapshot_statuses (system_common sys)"
    and name: "blob_name = Shard_generation_blob index shard uuid
               \<or> blob_name \<in> blob_children (system_store (system_common sys)) (Shard_generation_blob
                                                                                   index
                                                                                   shard
                                                                                   uuid)"
    by blast
  from assms(1)[unfolded link_snapshot_statuses_exact_def, rule_format, OF status]
  obtain entry where "entry \<in> set (entries (system_sip sys))"
    and "shards entry (index, shard) = Some (Shard_Snapshot_Status.Shard_init (Shard_generation uuid))"
    by blast
  then have "held_generation sys index shard uuid" by (auto simp: held_generation_def shard_held_def)
  moreover from name have "blob_name \<in> generation_blobs
                                           (system_store (system_common sys))
                                           index
                                           shard
                                           uuid"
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
  from assms(2) have g1: "root_guarantee (system_root sys) (root_view (system_common sys))"
    by (simp add: system_guarantee_def)
  from assms(2) have g2: "unresolved_intact (root_store (root_view (system_common sys)))
                            (root_metadata (root_view (system_common sys)))"
    by (simp add: system_guarantee_def root_fault_clauses_def)
  from assms(2) have g3: "inflight_references_present (system_root sys) (root_view (system_common sys))"
    by (simp add: system_guarantee_def root_fault_clauses_def root_inflight_ok_def)
  from root_protects_stable_after_rely[OF root_environment[OF \<open>others_step Root_component sys sys'\<close>] g1 g2 g3]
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
    and step: "shard_snapshotter_step
                   (system_shard sys)
                   (shard_view (system_common sys))
                   None
                   (system_shard sys')
                   shared'"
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
  from step have cases: "start_shard_snapshot
                             (system_shard sys)
                             (shard_view (system_common sys))
                             (system_shard sys')
                             shared'
                         \<or> read_shard_generation_blob
                               (system_shard sys)
                               (shard_view (system_common sys))
                               (system_shard sys')
                               shared'
                         \<or> write_generation_blob
                               (system_shard sys)
                               (shard_view (system_common sys))
                               (system_shard sys')
                               shared'
                         \<or> upload_data_blob
                               (system_shard sys)
                               (shard_view (system_common sys))
                               (system_shard sys')
                               shared'
                         \<or> write_shard_level_snapshot_blob
                               (system_shard sys)
                               (shard_view (system_common sys))
                               (system_shard sys')
                               shared'
                         \<or> start_shard_clone
                               (system_shard sys)
                               (shard_view (system_common sys))
                               (system_shard sys')
                               shared'
                         \<or> write_clone_snapshot_blob
                               (system_shard sys)
                               (shard_view (system_common sys))
                               (system_shard sys')
                               shared'
                         \<or> write_clone_generation_blob
                               (system_shard sys)
                               (shard_view (system_common sys))
                               (system_shard sys')
                               shared'"
    by (simp add: shard_snapshotter_step_def)
  from cases show ?thesis
  proof (elim disjE)
    assume start: "start_shard_snapshot
                       (system_shard sys)
                       (shard_view (system_common sys))
                       (system_shard sys')
                       shared'"
    then obtain snapshot index shard previous where none: "system_shard sys (index, shard) = None"
      and update: "system_shard sys' = (system_shard sys)((index, shard) \<mapsto> shard_start_position
                                                                               snapshot
                                                                               index
                                                                               shard
                                                                               previous)"
      and same: "shared' = shard_view (system_common sys)"
      by (auto simp: start_shard_snapshot_def)
    from member have "blob_name \<in> shard_protects (system_shard sys) shared'
         \<union> record_relied_blobs (shard_store shared') (shard_start_position
                                                          snapshot
                                                          index
                                                          shard
                                                          previous)"
      using shard_protects_insert[where records = "system_shard sys" and key = "(index, shard)"
          and operation = "shard_start_position snapshot index shard previous" and shared = shared', OF none]
        update view'
      by simp
    with same have "blob_name \<in> shard_protects (system_shard sys) (shard_view (system_common sys))
                    \<or> blob_name \<in> record_relied_blobs (shard_store shared') (shard_start_position
                                                                                 snapshot
                                                                                 index
                                                                                 shard
                                                                                 previous)"
      by blast
    then show ?thesis
    proof
      assume "blob_name \<in> shard_protects (system_shard sys) (shard_view (system_common sys))"
      then show ?thesis by blast
    next
      assume relied: "blob_name \<in> record_relied_blobs (shard_store shared') (shard_start_position
                                                                                 snapshot
                                                                                 index
                                                                                 shard
                                                                                 previous)"
      show ?thesis
      proof (cases previous)
        case New_shard_generation
        with relied show ?thesis by (simp add: listed_files_def stored_data_blobs_def)
      next
        case (Shard_generation uuid)
        from live' have init: "link_records_init sys'" by (simp add: live_set_def live_set_held_def)
        have "system_shard sys' (index, shard) = Some (Read_history snapshot index shard uuid)"
          using update Shard_generation by simp
        from init[unfolded link_records_init_def, rule_format, OF this]
        obtain generation_before entry where entry: "entry \<in> set (entries (system_sip sys'))"
          and shards: "shards entry (index, shard) = Some (Shard_Snapshot_Status.Shard_init generation_before)"
          and ok: "record_previous_ok
                       (system_store (system_common sys'))
                       (index, shard)
                       (Read_history snapshot index shard uuid)
                       generation_before"
          by blast
        from ok have "generation_before = Shard_generation uuid" by simp
        with entry shards have "held_generation sys' index shard uuid"
          by (auto simp: held_generation_def shard_held_def)
        moreover from relied Shard_generation have "blob_name \<in> generation_blobs
                                                                    (system_store (system_common sys'))
                                                                    index
                                                                    shard
                                                                    uuid"
          by (simp add: generation_blobs_def store')
        ultimately show ?thesis by (auto simp: newly_ok_def)
      qed
    qed
  next
    assume "read_shard_generation_blob
                (system_shard sys)
                (shard_view (system_common sys))
                (system_shard sys')
                shared'"
    from shard_protects_read_history[OF this shard_g]
    have "blob_name \<in> shard_protects (system_shard sys)
        (shard_view (system_common sys))" by (rule subsetD[OF _ m])
    then show ?thesis by (rule disjI1)
  next
    assume wg: "write_generation_blob
                    (system_shard sys)
                    (shard_view (system_common sys))
                    (system_shard sys')
                    shared'"
    note F = shard_protects_write_generation[OF wg shard_g]
    show ?thesis
    proof -
      obtain index shard new_generation new_files where sub: "shard_protects (system_shard sys') shared'
            \<subseteq> shard_protects (system_shard sys) (shard_view (system_common sys))
              \<union> insert (Shard_generation_blob index shard new_generation) (stored_data_blobs
                                                                               index
                                                                               shard
                                                                               new_files)"
        and fresh1: "new_generation \<notin> chosen_uuids (shard_view (system_common sys))"
        and fresh2: "data_file_uuid ` new_files \<inter> chosen_uuids (shard_view (system_common sys)) = {}"
        using F by metis
      have "blob_name \<in> shard_protects (system_shard sys) (shard_view (system_common sys))
              \<union> insert (Shard_generation_blob index shard new_generation) (stored_data_blobs
                                                                               index
                                                                               shard
                                                                               new_files)"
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
    assume "upload_data_blob
                (system_shard sys)
                (shard_view (system_common sys))
                (system_shard sys')
                shared'"
    from shard_protects_upload_data[OF this shard_g]
    have "blob_name \<in> shard_protects (system_shard sys)
        (shard_view (system_common sys))"
      using shard_protects_upload_data[OF \<open>upload_data_blob (system_shard sys) (shard_view (system_common sys))
        (system_shard sys') shared'\<close> shard_g] m by simp
    then show ?thesis by (rule disjI1)
  next
    assume ws: "write_shard_level_snapshot_blob
                    (system_shard sys)
                    (shard_view (system_common sys))
                    (system_shard sys')
                    shared'"
    note F = shard_protects_write_snapshot_blob[OF ws shard_g]
    show ?thesis
    proof -
      obtain snapshot_id index shard new_generation file_set history where sub: "shard_protects (system_shard sys') shared'
            \<subseteq> shard_protects (system_shard sys) (shard_view (system_common sys))
              \<union> {Shard_snapshot_blob index shard snapshot_id}"
        and has_record: "system_shard sys (index, shard) = Some (Upload_data
                                                                     snapshot_id
                                                                     index
                                                                     shard
                                                                     new_generation
                                                                     file_set
                                                                     {}
                                                                     history)"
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
        from live have init: "link_records_init sys" by (simp add: live_set_def live_set_held_def)
        from init[unfolded link_records_init_def, rule_format, OF has_record]
        obtain generation_before entry where "entry \<in> set (entries (system_sip sys))"
          and "snapshot entry = fst (shard_position_target (Upload_data
                                                                snapshot_id
                                                                index
                                                                shard
                                                                new_generation
                                                                file_set
                                                                {}
                                                                history))"
          by blast
        then have "snapshot_id \<in> entry_snapshots (system_sip sys)" by (auto simp: entry_snapshots_def)
        with name show ?thesis by (auto simp: newly_ok_def)
      qed
    qed
  next
    assume start_clone: "start_shard_clone
                             (system_shard sys)
                             (shard_view (system_common sys))
                             (system_shard sys')
                             shared'"
    then obtain snapshot source index shard previous history files where
      none: "system_shard sys (index, shard) = None"
      and update: "system_shard sys' = (system_shard sys)((index, shard) \<mapsto> Clone_write_snapshot
                                                                               snapshot
                                                                               index
                                                                               shard
                                                                               history
                                                                               files)"
      unfolding start_shard_clone_def by blast
    from start_clone have same: "shared' = shard_view (system_common sys)" by (rule start_shard_clone_shared)
    from m have "blob_name \<in> shard_protects (system_shard sys) shared'
         \<union> record_relied_blobs (shard_store shared') (Clone_write_snapshot
                                                          snapshot
                                                          index
                                                          shard
                                                          history
                                                          files)"
      using shard_protects_insert[where records = "system_shard sys" and key = "(index, shard)"
          and operation = "Clone_write_snapshot snapshot index shard history files" and shared = shared', OF none]
        update
      by simp
    with same have "blob_name \<in> shard_protects (system_shard sys) (shard_view (system_common sys))
                    \<or> blob_name \<in> stored_data_blobs index shard (listed_files history)"
      by simp
    then show ?thesis
    proof
      assume "blob_name \<in> shard_protects (system_shard sys) (shard_view (system_common sys))"
      then show ?thesis by blast
    next
      assume relied: "blob_name \<in> stored_data_blobs index shard (listed_files history)"
      from live' have init: "link_records_init sys'" by (simp add: live_set_def live_set_held_def)
      have "system_shard sys' (index, shard) = Some (Clone_write_snapshot
                                                         snapshot
                                                         index
                                                         shard
                                                         history
                                                         files)"
        using update by simp
      from init[unfolded link_records_init_def, rule_format, OF this]
      obtain generation_before entry where entry: "entry \<in> set (entries (system_sip sys'))"
        and shards: "shards entry (index, shard) = Some (Shard_Snapshot_Status.Shard_init generation_before)"
        and ok: "record_previous_ok
                     (system_store (system_common sys'))
                     (index, shard)
                     (Clone_write_snapshot snapshot index shard history files)
                     generation_before"
        by blast
      from ok have follows: "history_follows
                                 (system_store (system_common sys'))
                                 (index, shard)
                                 history
                                 generation_before"
        by simp
      then show ?thesis
      proof (simp add: history_follows_def, elim disjE conjE exE)
        assume "history = Map.empty"
        with relied show ?thesis by (simp add: listed_files_def stored_data_blobs_def)
      next
        fix previous'
        assume gen: "generation_before = Shard_generation previous'"
          and content: "system_store (system_common sys') (Shard_generation_blob
                                                               index
                                                               shard
                                                               previous')
                        =
                         Some (Shard_generation_content history)"
        with entry shards have "held_generation sys' index shard previous'"
          by (auto simp: held_generation_def shard_held_def)
        moreover from relied content have "blob_name \<in> generation_blobs
                                                           (system_store (system_common sys'))
                                                           index
                                                           shard
                                                           previous'"
          by (auto simp: generation_blobs_def blob_children_def stored_data_blobs_def)
        ultimately show ?thesis by (auto simp: newly_ok_def)
      qed
    qed
  next
    assume wcs: "write_clone_snapshot_blob
                     (system_shard sys)
                     (shard_view (system_common sys))
                     (system_shard sys')
                     shared'"
    note F = shard_protects_write_clone_snapshot_blob[OF wcs shard_g]
    obtain snapshot_id index shard history files where sub: "shard_protects (system_shard sys') shared'
          \<subseteq> shard_protects (system_shard sys) (shard_view (system_common sys))
            \<union> {Shard_snapshot_blob index shard snapshot_id}"
      and has_record: "system_shard sys (index, shard) = Some (Clone_write_snapshot
                                                                   snapshot_id
                                                                   index
                                                                   shard
                                                                   history
                                                                   files)"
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
      from live have init: "link_records_init sys" by (simp add: live_set_def live_set_held_def)
      from init[unfolded link_records_init_def, rule_format, OF has_record]
      obtain generation_before entry where "entry \<in> set (entries (system_sip sys))"
        and "snapshot entry = fst (shard_position_target (Clone_write_snapshot
                                                              snapshot_id
                                                              index
                                                              shard
                                                              history
                                                              files))"
        by blast
      then have "snapshot_id \<in> entry_snapshots (system_sip sys)" by (auto simp: entry_snapshots_def)
      with name show ?thesis by (auto simp: newly_ok_def)
    qed
  next
    assume wcg: "write_clone_generation_blob
                     (system_shard sys)
                     (shard_view (system_common sys))
                     (system_shard sys')
                     shared'"
    note F = shard_protects_write_clone_generation_blob[OF wcg shard_g]
    obtain snapshot_id index shard history files new_generation where sub: "shard_protects (system_shard sys') shared'
          \<subseteq> shard_protects (system_shard sys) (shard_view (system_common sys))
            \<union> {Shard_generation_blob index shard new_generation}"
      and fresh: "new_generation \<notin> chosen_uuids (shard_view (system_common sys))"
      using F by metis
    have "blob_name \<in> shard_protects (system_shard sys) (shard_view (system_common sys))
            \<union> {Shard_generation_blob index shard new_generation}"
      by (rule subsetD[OF sub m])
    then show ?thesis
    proof
      assume "blob_name \<in> shard_protects (system_shard sys) (shard_view (system_common sys))"
      then show ?thesis by (rule disjI1)
    next
      assume "blob_name \<in> {Shard_generation_blob index shard new_generation}"
      with fresh chosen show ?thesis by (auto simp: newly_ok_def)
    qed
  qed
qed

subsection \<open>The root protocol\<close>

lemma root_step_new:
  assumes guarantee: "root_guarantee local shared" and below: "inflight_roots_below local shared"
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
      from root_protects_claim[OF this guarantee below]
      show ?thesis by (simp add: alone(1))
    next
      assume "root_ensure_safe_generation_exists local shared local' shared'"
      from root_protects_ensure_exists[OF this] show ?thesis by (simp add: alone(1))
    next
      assume "root_mark_repo_corrupted local shared local' shared'"
      from root_mark_repo_corrupted_unreachable[OF this guarantee]
      show ?thesis by simp
    next
      assume "root_write_index_blob local shared local' shared'"
      from root_protects_write_root_blob[OF this guarantee]
      show ?thesis by (simp add: alone(1))
    qed
  next
    case (start repository_data expected)
    from root_protects_start[OF start(2)] show ?thesis by (simp add: start(1))
  next
    case (answer new)
    from root_protects_commit[OF answer(2) guarantee below]
    show ?thesis by (simp add: answer(1))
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
        "finalize_read_existing_data local shared local' shared'
         \<or> finalize_write_metadata_blob local shared local' shared'"
    | (start) snapshot expected request_results where
        "event = Some (Finalize_requested (Finalize_start snapshot expected request_results))"
        "finalize_start snapshot expected request_results local shared local' shared'"
    | (send) new_data expected where "event = Some (Root_write_sent (Write_index_gen new_data expected))"
        "finalize_send_write_index_gen new_data expected local shared local' shared'"
    | (publish) new_generation where "event = Some (Root_published (Published new_generation))"
        "finalize_receive_published new_generation local shared local' shared'"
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
                      then existing = empty_repository_data
                           \<and> repository_store' = finalize_store shared
                      else (Blob_content (Repository_data_blob existing), repository_store') \<in>
                             read_blob (Index_generation_blob expected) (finalize_store shared))"
      and fresh: "\<forall>index uuid. (index, uuid) \<in> fresh_index_metadata existing metas
                    \<longrightarrow> uuid \<notin> chosen_uuids shared"
      and new: "local' = Some (Write_snapshot_metadata
                                   snapshot
                                   results
                                   expected
                                   existing
                                   metas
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
    from member eq have "blob_name \<in> finalize_protects local shared
                         \<or> blob_name \<in> snapshot_metadata_blobs snapshot metas"
      by simp
    moreover have "\<forall>index uuid. metas index = Some uuid
                      \<longrightarrow> reuses_index_metadata existing index uuid \<or> uuid \<notin> chosen_uuids shared"
      using fresh by (auto simp: fresh_index_metadata_def)
    ultimately show ?thesis using none local at by blast
    next
      assume "finalize_write_metadata_blob local shared local' shared'"
      from finalize_protects_write_metadata_blob[OF this guarantee] member
      show ?thesis by simp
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
    from finalize_protects_send_write_index_gen[OF send(2) guarantee] member
    show ?thesis by blast
  next
    case (publish new_generation)
    from finalize_protects_receive_published[OF publish(2)] member
    show ?thesis by blast
  next
    case (emit cleanup_list)
    from finalize_protects_emit_cleanup_list[OF emit(2)] member
    show ?thesis by simp
  qed
qed

subsection \<open>The delete\<close>

lemma delete_step_new:
  assumes guarantee: "delete_guarantee local shared"
    and step: "delete_step local shared event local' shared'"
    and member: "blob_name \<in> delete_protects local' shared'"
  shows "blob_name \<in> delete_protects local shared
         \<or> (event = None
            \<and> (\<exists>index shard uuid. blob_name = Shard_generation_blob index shard uuid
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
      from delete_protects_list_root_blobs[OF this] member
      show ?thesis by simp
    next
      assume "delete_read_old_data local shared local' shared'"
      from delete_protects_read_old_data[OF this] member
      show ?thesis by simp
    next
      assume "delete_list_index_containers local shared local' shared'"
      from delete_protects_list_index_containers[OF this] member
      show ?thesis by simp
    next
      assume "\<exists>key. delete_list_shard key local shared local' shared'
                    \<or> delete_read_shard_generation key local shared local' shared'
                    \<or> delete_write_shard_generation key local shared local' shared'"
      then obtain key where "delete_list_shard key local shared local' shared'
                             \<or> delete_read_shard_generation key local shared local' shared'
                             \<or> delete_write_shard_generation key local shared local' shared'" by blast
      then show ?thesis
      proof (elim disjE)
        assume "delete_list_shard key local shared local' shared'"
        from subsetD[OF delete_protects_list_shard[OF this] member]
        show ?thesis by (rule disjI1)
      next
        assume "delete_read_shard_generation key local shared local' shared'"
        from subsetD[OF delete_protects_read_shard_generation[OF this] member]
        show ?thesis by (rule disjI1)
      next
        assume wsg: "delete_write_shard_generation key local shared local' shared'"
        note F = delete_protects_write_shard_generation[OF wsg guarantee]
        obtain uuid where sub: "delete_protects local' shared'
              \<subseteq> insert (Shard_generation_blob (fst key) (snd key) uuid) (delete_protects local shared)"
          and fresh: "uuid \<notin> chosen_uuids shared" using F by metis
        from subsetD[OF sub member] have "blob_name \<in> insert (Shard_generation_blob
                                                                  (fst key)
                                                                  (snd key)
                                                                  uuid)
            (delete_protects local shared)" .
        then have "blob_name = Shard_generation_blob (fst key) (snd key) uuid
                   \<or> blob_name \<in> delete_protects local shared"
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
    from subsetD[OF delete_protects_send_write_index_gen[OF send(2) guarantee] member]
    show ?thesis by (rule disjI1)
  next
    case (publish new_generation preserved)
    from delete_protects_receive_published[OF publish(2)] member publish(1)
    show ?thesis by blast
  next
    case (report new_generation shard_gens)
    from subsetD[OF delete_protects_report_done[OF report(2)] member]
    show ?thesis by (rule disjI1)
  next
    case (emit blobs containers)
    from delete_protects_emit_removal_list[OF emit(2)] member
    show ?thesis by simp
  qed
qed

subsection \<open>What the expected generation protects is protected by the root\<close>

lemma expected_in_root:
  assumes live: "live_set_base sys"
    and expected: "(system_finalize sys = Some position
                    \<and> finalize_position_expected position = Some expected)
                   \<or> (system_delete sys = Some delete_pos
                      \<and> delete_position_expected delete_pos = Some expected)"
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
  note expected_register = expected_is_register_generation[OF register expected_safe]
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
  from expected_in_root[OF assms(1) _ this] assms(2) Some
  show ?thesis by blast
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
  from expected_in_root[OF assms(1) _ this] assms(2) Some
  show ?thesis by blast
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
                                   \<and> (blob_name = Shard_snapshot_blob
                                                      (fst shard_key)
                                                      (snd shard_key)
                                                      snapshot_id
                                      \<or> blob_name \<in> blob_children repository_store
                                           (Shard_snapshot_blob
                                                (fst shard_key)
                                                (snd shard_key)
                                                snapshot_id)))"
    by (auto simp: restore_run_protects_def restore_new_run_def restore_master_protects_def Let_def
        restore_index_metadata_blobs_def restore_pending_shard_def restore_shard_keys_def
        restore_shard_protects_def snapshot_references_def split: if_splits)
  then show "blob_name \<in> reachable_blobs repository_store repository_data"
  proof
    assume "blob_name \<in> snapshot_references repository_data snapshot_id"
    with refs show ?thesis by (auto simp: reachable_blobs_def blob_closure_def)
  next
    assume "\<exists>shard_key. shard_key \<in> snapshot_shards repository_data snapshot_id
                        \<and> (blob_name
                           = Shard_snapshot_blob (fst shard_key) (snd shard_key) snapshot_id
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


lemma restore_marked_run_reachable:
  assumes "restorable_data repository_store (restore_run_data run) (restore_run_snapshot run)"
  shows "restore_run_protects repository_store (restore_marked_run run)
         \<subseteq> reachable_blobs repository_store (restore_run_data run)"
proof -
  have "restore_run_protects repository_store (restore_marked_run run)
        \<subseteq> restore_run_protects repository_store
            (restore_new_run
                 (restore_run_snapshot run)
                 (restore_run_data run)
                 (restore_run_include_global_state run)
                 (restore_run_indices run))"
    by (auto simp: restore_run_protects_def restore_marked_run_def restore_new_run_def
        restore_master_protects_def restore_pending_shard_def restore_shard_keys_def split: if_splits)
  with restore_new_run_reachable[OF assms] show ?thesis by blast
qed


end
