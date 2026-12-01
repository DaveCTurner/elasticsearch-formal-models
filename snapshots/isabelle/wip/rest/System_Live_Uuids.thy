theory System_Live_Uuids
  imports "System_Live_Roots"
begin

section \<open>The UUIDs of the lists are used\<close>

text \<open>
  The UUIDs of the lists in flight are used: the preservation lemmas for the clause live_used_uuids (L1a).
\<close>

text \<open>
  A record has no blob that was not on its list or in one of its containers when the tail listed it,
  and then present. A blob that is present has a used UUID. The lists that a finalize or a delete
  fixes have used UUIDs: the shard generation blobs of the old data, the index metadata blobs that
  the old data named and the shard blobs that were listed (@{const shard_generations_used},
  @{const delete_list_uuids_used}).
\<close>

lemma removal_update_blobs:
  assumes "records key = Some old"
    and "removal_record_blobs new \<subseteq> removal_record_blobs old \<union> extra"
    and "record' \<in> ran (records(key \<mapsto> new))"
  shows "\<exists>record \<in> ran records. removal_record_blobs record' \<subseteq> removal_record_blobs record \<union> extra"
proof -
  from assms(3) obtain other where other: "(records(key \<mapsto> new)) other = Some record'"
    by (auto simp: ran_def)
  show ?thesis
  proof (cases "other = key")
    case True
    with other have "record' = new" by simp
    with assms(1,2) show ?thesis by (auto simp: ran_def)
  next
    case False
    with other show ?thesis by (auto simp: ran_def)
  qed
qed

lemma removal_internal_blobs:
  assumes "system_removal.removal_step local shared None local' shared'"
    and "record' \<in> ran (removal_records local')"
  shows "\<exists>record \<in> ran (removal_records local).
           removal_record_blobs record' \<subseteq> removal_record_blobs record \<union> stored_blobs (removal_store shared)"
  using assms(1)
proof (cases rule: system_removal.removal_step_cases)
  case (remove key removed)
  from remove(2) obtain entry
    where has_entry: "removal_records local key = Some entry"
    and local': "local' = local\<lparr>removal_records := (removal_records local)
                         (key \<mapsto> entry\<lparr>removal_blobs_left := removal_blobs_left entry - {removed}\<rparr>)\<rparr>"
    by (rule system_removal.removal_remove_blob_effect)
  from assms(2) local' have "record' \<in> ran ((removal_records local)
      (key \<mapsto> entry\<lparr>removal_blobs_left := removal_blobs_left entry - {removed}\<rparr>))" by simp
  from removal_update_blobs[OF has_entry _ this] show ?thesis
    by (auto simp: removal_record_blobs_def)
next
  case (list_container key container)
  then obtain entry found repository_store' where has_entry: "removal_records local key = Some entry"
    and listed: "(found, repository_store') \<in> list_blobs_by_prefix
                                                  (\<lambda>blob_name index. blob_index blob_name = Some index)
                                                  container
                                                  (removal_store shared)"
    and local': "local' = local\<lparr>removal_records := (removal_records local)
                         (key \<mapsto> entry\<lparr>
                           removal_blobs_left      := removal_blobs_left entry \<union> found,
                           removal_containers_left := removal_containers_left entry - {container}
                         \<rparr>)\<rparr>"
    by (auto simp: system_removal.removal_list_container_def)
  from listed have "found \<subseteq> stored_blobs (removal_store shared)"
    by (auto simp: list_blobs_by_prefix_def stored_blobs_def)
  from assms(2) local' have "record' \<in> ran ((removal_records local)
      (key \<mapsto> entry\<lparr>
        removal_blobs_left      := removal_blobs_left entry \<union> found,
        removal_containers_left := removal_containers_left entry - {container}
      \<rparr>))" by simp
  from removal_update_blobs[OF has_entry _ this, of "stored_blobs (removal_store shared)"] show ?thesis
    using \<open>found \<subseteq> _\<close> by (auto simp: removal_record_blobs_def)
next
  case (abandon key blobs containers)
  from system_removal.removal_abandon_effect[OF abandon(2)]
  obtain entry
    where has_entry: "removal_records local key = Some entry"
    and local': "local' = local\<lparr>removal_records := (removal_records local)
                         (key \<mapsto> entry\<lparr>
                           removal_blobs_left      := removal_blobs_left entry - blobs,
                           removal_containers_left := removal_containers_left entry - containers
                         \<rparr>)\<rparr>"
    by blast
  from assms(2) local' have "record' \<in> ran ((removal_records local)
      (key \<mapsto> entry\<lparr>
        removal_blobs_left      := removal_blobs_left entry - blobs,
        removal_containers_left := removal_containers_left entry - containers
      \<rparr>))" by simp
  from removal_update_blobs[OF has_entry _ this] show ?thesis
    by (auto simp: removal_record_blobs_def)
next
  case (finish key)
  then obtain entry where has_entry: "removal_records local key = Some entry"
    and local': "local' = local\<lparr>removal_records := (removal_records local)(key := None)\<rparr>"
    by (auto simp: system_removal.removal_finish_record_def)
  from assms(2) local' obtain other where "((removal_records local)(key := None)) other = Some record'"
    by (auto simp: ran_def)
  then have "removal_records local other = Some record'" by (auto split: if_splits)
  then show ?thesis by (auto simp: ran_def)
qed auto

lemma removal_create_blobs:
  assumes "system_removal.removal_create_record blobs containers local shared local' shared'"
    and "record' \<in> ran (removal_records local')"
  shows "removal_record_blobs record' = blobs
         \<or> (\<exists>record \<in> ran (removal_records local). record' = record)"
proof -
  from assms(1) obtain key where
    local': "local' = local\<lparr>
      removal_records  := (removal_records local)
          (key \<mapsto> \<lparr>
            removal_list_blobs      = blobs,
            removal_list_containers = containers,
            removal_blobs_left      = blobs,
            removal_containers_left = containers
          \<rparr>),
      removal_received := insert (blobs, containers) (removal_received local)
    \<rparr>"
    by (auto simp: system_removal.removal_create_record_def)
  from assms(2) local' obtain other where
    "((removal_records local)(key \<mapsto> \<lparr>
      removal_list_blobs      = blobs,
      removal_list_containers = containers,
      removal_blobs_left      = blobs,
      removal_containers_left = containers
    \<rparr>)) other = Some record'"
    by (auto simp: ran_def)
  then show ?thesis by (auto simp: ran_def removal_record_blobs_def split: if_splits)
qed

lemma cleanup_blob_uuid:
  assumes "blob_name \<in> cleanup_old_metadata_blobs expected published existing new_data"
    and "blob_uuid blob_name = Some uuid"
  shows "shard_generations
             existing
             (fst (the (blob_shard blob_name)))
             (snd (the (blob_shard blob_name)))
         =
          Some (Shard_generation uuid)"
  using assms
  by (auto simp: cleanup_old_metadata_blobs_def obsolete_root_blobs_def
      obsolete_shard_generation_blobs_def)

lemma delete_removals_uuid:
  assumes "blob_name \<in> fst (delete_removals run rewrite_map new_data published preserved)"
    and "blob_uuid blob_name = Some uuid"
  shows "blob_name \<in> unreferenced_index_metadata (run_old run) (run_targets run)
                     \<union> rewrite_removal_blobs rewrite_map"
  using assms
  by (cases blob_name)
     (auto simp: delete_removals_def stale_root_blobs_def)

lemma live_used_uuids_step:
  assumes "system_guarantee sys" and "live_used_uuids sys" and "system_step participants sys sys'"
  shows "live_used_uuids sys'"
proof -
  note store = system_step_store[OF assms(1,3)]
  from store(3) have grows: "chosen_uuids (system_common sys) \<subseteq> chosen_uuids (system_common sys')" .
  note present_used = system_guarantee_uuids_used[OF assms(1)]
  have old_ok: "\<And>record blob_name uuid. record \<in> ran (removal_records (system_removal sys)) \<Longrightarrow>
      blob_name \<in> removal_record_blobs record \<Longrightarrow> blob_uuid blob_name = Some uuid \<Longrightarrow>
      uuid \<in> chosen_uuids (system_common sys')"
    using assms(2) grows by (auto simp: live_used_uuids_def)
  have store_ok: "\<And>blob_name uuid. blob_name \<in> stored_blobs (removal_store (removal_shared_of sys)) \<Longrightarrow>
      blob_uuid blob_name = Some uuid \<Longrightarrow> uuid \<in> chosen_uuids (system_common sys')"
    using present_used grows by (auto simp: stored_blobs_def removal_shared_of_def)
  show ?thesis
  proof (cases "Removal_component \<in> participants")
    case False
    with assms(3) have "system_removal sys' = system_removal sys"
      using system_step_frame_locals by auto
    with old_ok show ?thesis by (auto simp: live_used_uuids_def)
  next
    case True
    from assms(3) True show ?thesis
    proof (cases rule: system_step.cases)
      case (removal_alone removal_after shared_after)
      from removal_alone have rstep: "system_removal.removal_step
                                          (system_removal sys)
                                          (removal_shared_of sys)
                                          None
                                          removal_after
                                          shared_after"
        and new: "sys' = sys\<lparr>
          system_removal := removal_after,
          system_common  := removal_inject shared_after (system_common sys)
        \<rparr>"
        by blast+
      show ?thesis
        unfolding live_used_uuids_def
      proof (intro ballI allI impI)
        fix record' blob_name uuid
        assume in_ran: "record' \<in> ran (removal_records (system_removal sys'))"
          and member: "blob_name \<in> removal_record_blobs record'"
          and named: "blob_uuid blob_name = Some uuid"
        from in_ran new have "record' \<in> ran (removal_records removal_after)" by simp
        from removal_internal_blobs[OF rstep this] member
        obtain old_record where
          "old_record \<in> ran (removal_records (system_removal sys))"
          and "blob_name \<in> removal_record_blobs old_record
                 \<union> stored_blobs (removal_store (removal_shared_of sys))"
          by blast
        with old_ok store_ok named show "uuid \<in> chosen_uuids (system_common sys')" by blast
      qed
    next
      case (finalize_list request finalize_after removal_after)
      from finalize_list have fstep: "finalizer_step
                                          (system_finalize sys)
                                          (finalize_view (system_common sys))
                                          (Some (Cleanup_emitted request))
                                          finalize_after
                                          (finalize_view (system_common sys))"
        and rstep: "system_removal.removal_step
                        (system_removal sys)
                        (removal_shared_of sys)
                        (Some (Finalize_list_received request))
                        removal_after
                        (removal_shared_of sys)"
        and new: "sys' = sys\<lparr>system_finalize := finalize_after, system_removal := removal_after\<rparr>"
        by blast+
      from rstep obtain blobs containers where
        request: "request = Cleanup_list blobs"
        and create: "system_removal.removal_create_record
                         blobs
                         containers
                         (system_removal sys)
                         (removal_shared_of sys)
                         removal_after
                         (removal_shared_of sys)"
        by (cases rule: system_removal.removal_step_cases) auto
      from fstep request obtain snapshot_id expected existing new_data published where
        position: "system_finalize sys = Some (Emit_cleanup_list
                                                   snapshot_id
                                                   expected
                                                   existing
                                                   new_data
                                                   published
                                                   blobs)"
        using finalizer_step_cleanup_emitted by blast
      from assms(1) position have
        list: "blobs = cleanup_old_metadata_blobs expected published existing new_data"
        and used: "shard_generations_used (finalize_view (system_common sys)) existing"
        by (auto simp: system_guarantee_def finalizer_guarantee_def)
      have blobs_ok: "\<And>blob_name uuid. blob_name \<in> blobs \<Longrightarrow> blob_uuid blob_name = Some uuid \<Longrightarrow>
          uuid \<in> chosen_uuids (system_common sys')"
      proof -
        fix blob_name uuid
        assume "blob_name \<in> blobs" and "blob_uuid blob_name = Some uuid"
        from cleanup_blob_uuid[OF _ this(2)] \<open>blob_name \<in> blobs\<close> list
        have "shard_generations
                  existing
                  (fst (the (blob_shard blob_name)))
                  (snd (the (blob_shard blob_name)))
              =
               Some (Shard_generation uuid)" by simp
        with used grows show "uuid \<in> chosen_uuids (system_common sys')"
          by (auto simp: shard_generations_used_def finalize_view_def)
      qed
      show ?thesis
        unfolding live_used_uuids_def
      proof (intro ballI allI impI)
        fix record' blob_name uuid
        assume in_ran: "record' \<in> ran (removal_records (system_removal sys'))"
          and member: "blob_name \<in> removal_record_blobs record'"
          and named: "blob_uuid blob_name = Some uuid"
        from in_ran new have "record' \<in> ran (removal_records removal_after)" by simp
        from removal_create_blobs[OF create this] show "uuid \<in> chosen_uuids (system_common sys')"
        proof
          assume "removal_record_blobs record' = blobs"
          with member named blobs_ok show ?thesis by blast
        next
          assume "\<exists>record \<in> ran (removal_records (system_removal sys)). record' = record"
          with member named old_ok show ?thesis by blast
        qed
      qed
    next
      case (delete_list request delete_after removal_after)
      from delete_list have dstep: "delete_step
                                        (system_delete sys)
                                        (delete_view (system_common sys))
                                        (Some (Removal_emitted request))
                                        delete_after
                                        (delete_view (system_common sys))"
        and rstep: "system_removal.removal_step
                        (system_removal sys)
                        (removal_shared_of sys)
                        (Some (Delete_list_received request))
                        removal_after
                        (removal_shared_of sys)"
        and new: "sys' = sys\<lparr>system_delete := delete_after, system_removal := removal_after\<rparr>"
        by blast+
      from rstep obtain blobs containers where
        request: "request = Delete_cleanup_list blobs containers"
        and create: "system_removal.removal_create_record
                         blobs
                         containers
                         (system_removal sys)
                         (removal_shared_of sys)
                         removal_after
                         (removal_shared_of sys)"
        by (cases rule: system_removal.removal_step_cases) auto
      from dstep request obtain run rewrite_map new_data published where
        position: "system_delete sys = Some (Emit_removal_list
                                                 run
                                                 rewrite_map
                                                 new_data
                                                 published
                                                 (blobs, containers))"
        using delete_step_removal_emitted by blast
      from assms(1) position obtain preserved where
        removals: "(blobs, containers)
                   = delete_removals run rewrite_map new_data published preserved"
        and used: "delete_list_uuids_used (delete_view (system_common sys)) run rewrite_map"
        by (auto simp: system_guarantee_def delete_guarantee_def)
      from removals have blobs: "blobs = fst (delete_removals
                                                  run
                                                  rewrite_map
                                                  new_data
                                                  published
                                                  preserved)"
        by (metis fst_conv)
      have blobs_ok: "\<And>blob_name uuid. blob_name \<in> blobs \<Longrightarrow> blob_uuid blob_name = Some uuid \<Longrightarrow>
          uuid \<in> chosen_uuids (system_common sys')"
      proof -
        fix blob_name uuid
        assume "blob_name \<in> blobs" and "blob_uuid blob_name = Some uuid"
        from delete_removals_uuid[OF _ this(2)] \<open>blob_name \<in> blobs\<close> blobs
        have "blob_name \<in> unreferenced_index_metadata (run_old run) (run_targets run)
                           \<union> rewrite_removal_blobs rewrite_map" by simp
        with used \<open>blob_uuid blob_name = Some uuid\<close> grows
        show "uuid \<in> chosen_uuids (system_common sys')"
          by (auto simp: delete_list_uuids_used_def delete_view_def)
      qed
      show ?thesis
        unfolding live_used_uuids_def
      proof (intro ballI allI impI)
        fix record' blob_name uuid
        assume in_ran: "record' \<in> ran (removal_records (system_removal sys'))"
          and member: "blob_name \<in> removal_record_blobs record'"
          and named: "blob_uuid blob_name = Some uuid"
        from in_ran new have "record' \<in> ran (removal_records removal_after)" by simp
        from removal_create_blobs[OF create this] show "uuid \<in> chosen_uuids (system_common sys')"
        proof
          assume "removal_record_blobs record' = blobs"
          with member named blobs_ok show ?thesis by blast
        next
          assume "\<exists>record \<in> ran (removal_records (system_removal sys)). record' = record"
          with member named old_ok show ?thesis by blast
        qed
      qed
    next
      case (repository_cleanup_list old blobs containers removal_after)
      from repository_cleanup_list have rstep: "system_removal.removal_step
                                                    (system_removal sys)
                                                    (removal_shared_of sys)
                                                    (Some (Delete_list_received (Delete_cleanup_list blobs containers)))
                                                    removal_after
                                                    (removal_shared_of sys)"
        and list: "repository_cleanup_removals
                       (system_store (system_common sys))
                       old
                       (safe_generation (system_sip sys))
                       (held_indices (system_sip sys))
                   =
                    (blobs, containers)"
        and new: "sys' = sys\<lparr>system_removal := removal_after\<rparr>"
        by blast+
      from rstep have create: "system_removal.removal_create_record
                                   blobs
                                   containers
                                   (system_removal sys)
                                   (removal_shared_of sys)
                                   removal_after
                                   (removal_shared_of sys)"
        by (cases rule: system_removal.removal_step_cases) auto
      show ?thesis
        unfolding live_used_uuids_def
      proof (intro ballI allI impI)
        fix record' blob_name uuid
        assume in_ran: "record' \<in> ran (removal_records (system_removal sys'))"
          and member: "blob_name \<in> removal_record_blobs record'"
          and named: "blob_uuid blob_name = Some uuid"
        from in_ran new have "record' \<in> ran (removal_records removal_after)" by simp
        from removal_create_blobs[OF create this] show "uuid \<in> chosen_uuids (system_common sys')"
        proof
          assume "removal_record_blobs record' = blobs"
          with member named cleanup_list_blobs(2)[OF list]
          show ?thesis by auto
        next
          assume "\<exists>record \<in> ran (removal_records (system_removal sys)). record' = record"
          with member named old_ok new show ?thesis by auto
        qed
      qed
    qed auto
  qed
qed

end
