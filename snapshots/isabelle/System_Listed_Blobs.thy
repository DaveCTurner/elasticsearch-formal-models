theory System_Listed_Blobs
  imports System_Listed_Steps
begin

section \<open>The listed blobs of a removal tail are not protected by a step of the others\<close>

text \<open>
  The delete and restore parts of the argument, the protected set after a step of the others
  (@{text protected_new}), and the obligation itself.
\<close>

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
  show ?thesis
  proof (cases "restarted sys sys'")
    case True
    with member show ?thesis by (simp add: restarted_def delete_protects_def)
  next
    case False
    then have not_restart: "\<not> restarted sys sys'" by simp
  show ?thesis
  proof (cases "system_takeover sys sys'")
    case takeover: True
    from takeover member show ?thesis by (simp add: system_takeover_def delete_protects_def)
  next
    case not_takeover: False
  from guarantee have below: "inflight_roots_below (system_root sys) (root_view (system_common sys))"
    by (simp add: system_guarantee_def root_fault_clauses_def root_inflight_ok_def)
  from guarantee have root_g: "root_guarantee (system_root sys) (root_view (system_common sys))"
    and delete_g: "delete_guarantee (system_delete sys) (delete_view (system_common sys))"
    by (simp_all add: system_guarantee_def)
  from live' have base': "live_set_base sys'" by (simp add: live_set_def live_set_held_def)
  from base' have clinks': "container_links sys'" by (simp add: live_set_base_def)
  from clinks' have register': "link_register_safe sys'" by (simp add: container_links_def)
  have in_delete: "blob_name \<in> delete_protects (system_delete sys) (delete_view (system_common sys))
                     \<Longrightarrow> blob_name \<in> system_protected (removal_shared_of sys)"
    by (simp add: system_protected_views)
  from system_step_delete_cases[OF step True not_restart] not_removal not_takeover
  have cases: "(\<exists>shared'. delete_step
                              (system_delete sys)
                              (delete_view (system_common sys))
                              None
                              (system_delete sys')
                              shared'
                          \<and> system_common sys' = delete_inject shared' (system_common sys)
                          \<and> Root_component \<notin> participants)
               \<or> (\<exists>request. delete_step
                                (system_delete sys)
                                (delete_view (system_common sys))
                                (Some (Delete_requested request))
                                (system_delete sys')
                                (delete_view (system_common sys))
                            \<and> system_common sys' = system_common sys
                            \<and> Root_component \<notin> participants)
               \<or> (\<exists>request. delete_step
                                (system_delete sys)
                                (delete_view (system_common sys))
                                (Some (Delete_write_sent request))
                                (system_delete sys')
                                (delete_view (system_common sys))
                            \<and> system_common sys' = system_common sys
                            \<and> Root_component \<in> participants)
               \<or> (\<exists>result preserved shared'. delete_step
                                                 (system_delete sys)
                                                 (delete_view (system_common sys))
                                                 (Some (Delete_published result preserved))
                                                 (system_delete sys')
                                                 (delete_view (system_common sys))
                                             \<and> root_protocol_step
                                                   (system_root sys)
                                                   (root_view (system_common sys))
                                                   (Some (Root_answered result))
                                                   (system_root sys')
                                                   shared'
                                             \<and> system_common sys' = root_inject shared' (system_common sys))
               \<or> (\<exists>response. delete_step
                                 (system_delete sys)
                                 (delete_view (system_common sys))
                                 (Some (Delete_reported response))
                                 (system_delete sys')
                                 (delete_view (system_common sys))
                             \<and> system_common sys' = system_common sys
                             \<and> Root_component \<notin> participants)
               \<or> (\<exists>key shared'. delete_write_shard_generation_failed
                                    key
                                    (system_delete sys)
                                    (delete_view (system_common sys))
                                    (system_delete sys')
                                    shared'
                                \<and> system_common sys' = delete_inject shared' (system_common sys)
                                \<and> Root_component \<notin> participants)
               \<or> (\<exists>preserved. delete_fault_step
                                  (system_delete sys)
                                  (delete_view (system_common sys))
                                  (Some (Delete_published Publish_failed preserved))
                                  (system_delete sys')
                                  (delete_view (system_common sys))
                              \<and> system_common sys' = system_common sys)"
    by blast
  from cases show ?thesis
  proof (elim disjE exE conjE)
    fix shared'
    assume dstep: "delete_step
                       (system_delete sys)
                       (delete_view (system_common sys))
                       None
                       (system_delete sys')
                       shared'"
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
    assume dstep: "delete_step
                       (system_delete sys)
                       (delete_view (system_common sys))
                       (Some (Delete_requested request))
                       (system_delete sys')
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
    assume dstep: "delete_step
                       (system_delete sys)
                       (delete_view (system_common sys))
                       (Some (Delete_write_sent request))
                       (system_delete sys')
                       (delete_view (system_common sys))"
      and common: "system_common sys' = system_common sys"
    from delete_step_new[OF delete_g dstep] member[unfolded common]
    show ?thesis by (cases request) (auto simp: system_protected_views)
  next
    fix result preserved shared'
    assume dstep: "delete_step
                       (system_delete sys)
                       (delete_view (system_common sys))
                       (Some (Delete_published result preserved))
                       (system_delete sys')
                       (delete_view (system_common sys))"
      and rstep: "root_protocol_step
                      (system_root sys)
                      (root_view (system_common sys))
                      (Some (Root_answered result))
                      (system_root sys')
                      shared'"
      and common: "system_common sys' = root_inject shared' (system_common sys)"
    from rstep obtain new where rset: "root_set_safe_generation
                                           new
                                           (system_root sys)
                                           (root_view (system_common sys))
                                           (system_root sys')
                                           shared'" and result': "result = Published new"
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
        local': "system_delete sys' = Some (Report_deleted
                                                run
                                                rewrite_map
                                                new_data
                                                new
                                                (delete_removals
                                                     run
                                                     rewrite_map
                                                     new_data
                                                     new
                                                     preserved))"
        by (auto simp: delete_step_def delete_receive_published_def)
      from root_step_published[OF rstep[unfolded result']]
      have "generation (root_metadata shared') = new" .
      with name have m2: "blob_name \<in> root_protects (system_root sys') shared'"
        by (simp add: root_protects_def root_kept_roots_def)
      from subsetD[OF root_step_new[OF root_g below rstep] m2]
      have "blob_name \<in> root_protects (system_root sys) (root_view (system_common sys))" by simp
      then show ?thesis by (simp add: system_protected_views)
    qed
  next
    fix response
    assume dstep: "delete_step
                       (system_delete sys)
                       (delete_view (system_common sys))
                       (Some (Delete_reported response))
                       (system_delete sys')
                       (delete_view (system_common sys))"
      and common: "system_common sys' = system_common sys"
    from delete_step_new[OF delete_g dstep] member[unfolded common]
    show ?thesis by (cases response) (auto simp: system_protected_views)
  next
    fix key shared'
    assume fstep: "delete_write_shard_generation_failed
                       key
                       (system_delete sys)
                       (delete_view (system_common sys))
                       (system_delete sys')
                       shared'"
    from dc_g3_failed_delete_ends[OF fstep] member
    show ?thesis by (simp add: delete_protects_def)
  next
    fix preserved
    assume fstep: "delete_fault_step
                       (system_delete sys)
                       (delete_view (system_common sys))
                       (Some (Delete_published Publish_failed preserved))
                       (system_delete sys')
                       (delete_view (system_common sys))"
    from delete_fault_step_publish_failed[OF fstep] member
    show ?thesis by (simp add: delete_protects_def)
  qed
  qed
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
  show ?thesis
  proof (cases "restarted sys sys'")
    case True
    with member show ?thesis by (simp add: restarted_def restore_protects_def)
  next
    case False
    then have not_restart: "\<not> restarted sys sys'" by simp
  from system_step_restore_cases'[OF step True not_restart]
  show ?thesis
  proof
    assume "\<exists>shared'. restore_step
                          (system_restore sys)
                          (restore_view (system_common sys))
                          None
                          (system_restore sys')
                          shared'
                      \<and> system_common sys' = restore_inject shared' (system_common sys)"
    then obtain shared' where rstep: "restore_step
                                          (system_restore sys)
                                          (restore_view (system_common sys))
                                          None
                                          (system_restore sys')
                                          shared'"
      and common: "system_common sys' = restore_inject shared' (system_common sys)" by blast
    from restore_step_shared[OF rstep] have same: "shared' = restore_view (system_common sys)" .
    have view': "restore_view (system_common sys') = restore_view (system_common sys)"
      using same by (simp add: common restore_view_inject)
    have "restore_protects (system_restore sys') (restore_view (system_common sys))
          \<subseteq> restore_protects (system_restore sys) (restore_view (system_common sys))"
      using restore_step_guarantee_and_footprint[OF restore_g rstep] same by simp
    with member view' show ?thesis by (auto simp: system_protected_views)
  next
    assume "\<exists>marker. restore_step
                         (system_restore sys)
                         (restore_view (system_common sys))
                         (Some (Restore_marker_sent marker))
                         (system_restore sys')
                         (restore_view (system_common sys))
                     \<and> restore_starts_safe sys (system_restore sys')
                     \<and> Root_component \<notin> participants
                     \<and> system_common sys' = system_common sys"
    then obtain marker where rstep: "restore_step
                                         (system_restore sys)
                                         (restore_view (system_common sys))
                                         (Some (Restore_marker_sent marker))
                                         (system_restore sys')
                                         (restore_view (system_common sys))"
      and safe: "restore_starts_safe sys (system_restore sys')"
      and not_root: "Root_component \<notin> participants"
      and common: "system_common sys' = system_common sys" by blast
    from rstep show ?thesis
    proof (cases rule: restore_step_cases)
      case (start snapshot_id indices include_global_state expected)
      from start(2)[unfolded restore_start_def] obtain key repository_data where
        none: "restore_runs (system_restore sys) key = None"
        and at: "repository_data_at (restore_store (restore_view (system_common sys))) expected = Some repository_data"
        and restorable: "restorable_data
                             (restore_store (restore_view (system_common sys)))
                             repository_data
                             snapshot_id"
        and local': "system_restore sys' = (system_restore sys)\<lparr>restore_runs := (restore_runs (system_restore sys))
             (key \<mapsto> restore_new_run snapshot_id repository_data include_global_state indices)\<rparr>"
        by blast
      from restore_protects_insert[OF none, of "system_restore sys'" "restore_new_run
                                                                          snapshot_id
                                                                          repository_data
                                                                          include_global_state
                                                                          indices"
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
                       = Some (restore_new_run
                                   snapshot_id
                                   repository_data
                                   include_global_state
                                   indices)"
          using local' by simp
        from live have register: "link_register_safe sys"
          by (simp add: live_set_def live_set_held_def live_set_base_def container_links_def)
        from safe[unfolded restore_starts_safe_def, rule_format, OF new_run] none
        have "repository_data_at (system_store (system_common sys)) (safe_generation (system_sip sys))
                = Some repository_data" "generation (system_metadata (system_common sys)) = safe_generation (system_sip sys)"
          using register by (auto simp: restore_new_run_def link_register_safe_def)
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
qed


subsection \<open>The protected set after a step of the others\<close>

lemma protected_new:
  assumes reachable: "system_reachable sys" and guarantee: "system_guarantee sys"
    and live: "live_set sys" and live': "live_set sys'"
    and step: "system_step participants sys sys'" and not_removal: "Removal_component \<notin> participants"
    and member: "blob_name \<in> system_protected (removal_shared_of sys')"
  shows "blob_name \<in> system_protected (removal_shared_of sys) \<or> newly_ok sys sys' blob_name"
proof -
  from member have "blob_name \<in> snapshot_status_blobs (system_store (system_common sys')) (system_snapshot_statuses (system_common sys'))
                    \<or> blob_name \<in> shard_protects (system_shard sys') (shard_view (system_common sys'))
                    \<or> blob_name \<in> root_protects (system_root sys') (root_view (system_common sys'))
                    \<or> blob_name \<in> finalize_protects (system_finalize sys') (finalize_view (system_common sys'))
                    \<or> blob_name \<in> delete_protects (system_delete sys') (delete_view (system_common sys'))
                    \<or> blob_name \<in> restore_protects (system_restore sys') (restore_view (system_common sys'))"
    by (simp add: system_protected_views)
  then show ?thesis
  proof (elim disjE)
    assume mm: "blob_name \<in> snapshot_status_blobs (system_store (system_common sys')) (system_snapshot_statuses (system_common sys'))"
    from live' have "link_snapshot_statuses_exact sys'" by (simp add: live_set_def live_set_held_def)
    from snapshot_status_blobs_held[OF this mm] show ?thesis by (auto simp: newly_ok_def)
  next
    assume "blob_name \<in> shard_protects (system_shard sys') (shard_view (system_common sys'))"
    from shard_part[OF reachable guarantee live live' step this]
    show ?thesis .
  next
    assume "blob_name \<in> root_protects (system_root sys') (root_view (system_common sys'))"
    from root_part[OF reachable guarantee live live' step this]
    show ?thesis .
  next
    assume "blob_name \<in> finalize_protects (system_finalize sys') (finalize_view (system_common sys'))"
    from finalize_part[OF reachable guarantee live live' step not_removal this]
    show ?thesis .
  next
    assume "blob_name \<in> delete_protects (system_delete sys') (delete_view (system_common sys'))"
    from delete_part[OF reachable guarantee live live' step not_removal this]
    show ?thesis .
  next
    assume "blob_name \<in> restore_protects (system_restore sys') (restore_view (system_common sys'))"
    from restore_part[OF reachable guarantee live step this]
    show ?thesis by blast
  qed
qed

lemma obligation_removal_listed_blobs_unprotected:
  assumes live: "live_set sys" and others: "others_step Removal_component sys sys'"
  shows "system_removal.rely_removal_listed_blobs_unprotected
             (system_removal sys)
             (removal_shared_of sys)
             (removal_shared_of sys')"
proof -
  from others obtain participants where reachable: "system_reachable sys"
    and guarantee: "system_guarantee sys" and not_removal: "Removal_component \<notin> participants"
    and step: "system_step participants sys sys'" by (auto simp: others_step_def)
  from live_set_step[OF reachable guarantee live step]
  have live': "live_set sys'" .
  from system_step_frame_locals[OF step] not_removal
  have same: "system_removal sys' = system_removal sys" by simp
  from live have used: "live_used_uuids sys" and fresh: "live_fresh_snapshots sys"
    by (simp_all add: live_set_def live_set_held_def live_set_base_def)
  from live' have unlisted': "link_held_unlisted sys'" by (simp add: live_set_def live_set_held_def)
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
          have "removal_blobs_left rem_record \<inter> generation_blobs
                                                    (system_store (system_common sys'))
                                                    index
                                                    shard
                                                    uuid
                =
                 {}" .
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
