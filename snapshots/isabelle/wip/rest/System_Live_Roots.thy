theory System_Live_Roots
  imports "System_Live_Clauses"
begin

section \<open>The lists of the records\<close>

text \<open>
  The lists of the removal records and the root blobs of the lists: the preservation lemmas that feed the clause live_root_blobs (L4).
\<close>

text \<open>
  The list of a record is fixed when it is created and the blobs it has left stay within the list and
  its containers, so the root blobs of a record are those of its list. A step of the tails keeps the
  list of every record it leaves, and a receive adds a record with the list it receives.
\<close>

lemma removal_root_in_list:
  assumes "system_removal.removal_guarantee local shared" and "record \<in> ran (removal_records local)"
    and "Index_generation_blob root_generation \<in> removal_record_blobs record"
  shows "Index_generation_blob root_generation \<in> removal_list_blobs record"
proof -
  from assms(2) obtain key where "removal_records local key = Some record" by (auto simp: ran_def)
  with assms(1) have "system_removal.removal_record_within_list record"
    by (simp add: system_removal.removal_guarantee_def system_removal.removal_records_within_lists_def)
  with assms(3) show ?thesis
    by (auto simp: removal_record_blobs_def system_removal.removal_record_within_list_def
        blobs_in_containers_def)
qed

lemma removal_update_lists:
  assumes "records key = Some old" and "removal_list_blobs new = removal_list_blobs old"
    and "record' \<in> ran (records(key \<mapsto> new))"
  shows "\<exists>record \<in> ran records. removal_list_blobs record' = removal_list_blobs record"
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

lemma removal_internal_lists:
  assumes "system_removal.removal_step local shared None local' shared'"
    and "record' \<in> ran (removal_records local')"
  shows "\<exists>record \<in> ran (removal_records local). removal_list_blobs record' = removal_list_blobs record"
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
  from removal_update_lists[OF has_entry _ this] show ?thesis by simp
next
  case (list_container key container)
  then obtain entry found where has_entry: "removal_records local key = Some entry"
    and local': "local' = local\<lparr>removal_records := (removal_records local)
                         (key \<mapsto> entry\<lparr>
                           removal_blobs_left      := removal_blobs_left entry \<union> found,
                           removal_containers_left := removal_containers_left entry - {container}
                         \<rparr>)\<rparr>"
    by (auto simp: system_removal.removal_list_container_def)
  from assms(2) local' have "record' \<in> ran ((removal_records local)
      (key \<mapsto> entry\<lparr>
        removal_blobs_left      := removal_blobs_left entry \<union> found,
        removal_containers_left := removal_containers_left entry - {container}
      \<rparr>))" by simp
  from removal_update_lists[OF has_entry _ this] show ?thesis by simp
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
  from removal_update_lists[OF has_entry _ this] show ?thesis by simp
next
  case (finish key)
  then obtain entry where local': "local' = local\<lparr>removal_records := (removal_records local)(key := None)\<rparr>"
    by (auto simp: system_removal.removal_finish_record_def)
  from assms(2) local' obtain other where "((removal_records local)(key := None)) other = Some record'"
    by (auto simp: ran_def)
  then have "removal_records local other = Some record'" by (auto split: if_splits)
  then show ?thesis by (auto simp: ran_def)
qed auto

lemma removal_create_lists:
  assumes "system_removal.removal_create_record blobs containers local shared local' shared'"
    and "record' \<in> ran (removal_records local')"
  shows "removal_list_blobs record' = blobs
         \<or> (\<exists>record \<in> ran (removal_records local). removal_list_blobs record' = removal_list_blobs record)"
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
  then show ?thesis by (auto simp: ran_def split: if_splits)
qed

subsection \<open>The root blobs of the lists\<close>

text \<open>
  The root blobs that the finalize names are of generations below the one it published, and the
  delete's too: its removals take no root blob from a rewrite and no index metadata blob is a root.
\<close>

lemma delete_removals_root_below:
  assumes "rewrite_blobs_in_shards rewrite_map"
    and "Index_generation_blob root_generation \<in> fst (delete_removals
                                                          run
                                                          rewrite_map
                                                          new_data
                                                          published
                                                          preserved)"
  shows "root_generation < published"
  using assms
  by (auto simp: delete_removals_def stale_root_blobs_def unreferenced_index_metadata_def
      rewrite_blobs_in_shards_def)

lemma live_root_blobs_step:
  assumes "system_guarantee sys" and "live_publications sys" and "live_root_blobs sys"
    and "system_step participants sys sys'"
  shows "live_root_blobs sys'"
proof -
  from assms(1,4) have mono: "safe_generation (system_sip sys) \<le> safe_generation (system_sip sys')"
    by (rule system_step_safe_generation)
  show ?thesis
  proof (cases "Removal_component \<in> participants")
    case False
    with assms(4) have same: "system_removal sys' = system_removal sys"
      using system_step_frame_locals by auto
    show ?thesis
      unfolding live_root_blobs_def
    proof (intro ballI allI impI)
      fix old_record root_generation
      assume "old_record \<in> ran (removal_records (system_removal sys'))"
        and "Index_generation_blob root_generation \<in> removal_record_blobs old_record"
      with same assms(3) mono show "root_generation < safe_generation (system_sip sys')"
        by (fastforce simp: live_root_blobs_def)
    qed
  next
    case True
    from assms(1) have guarantee: "system_removal.removal_guarantee
                                       (system_removal sys)
                                       (removal_shared_of sys)"
      by (simp add: system_guarantee_def)
    from removal_moved[OF assms(4) True guarantee]
    have guarantee': "system_removal.removal_guarantee (system_removal sys') (removal_shared_of sys')" .
    have lists: "\<And>record root_generation. record \<in> ran (removal_records (system_removal sys)) \<Longrightarrow>
        Index_generation_blob root_generation \<in> removal_list_blobs record \<Longrightarrow>
        root_generation < safe_generation (system_sip sys)"
      using assms(3) by (auto simp: live_root_blobs_def removal_record_blobs_def)
    have lists_new: "(\<And>record'. record' \<in> ran (removal_records (system_removal sys')) \<Longrightarrow>
         (\<exists>record \<in> ran (removal_records (system_removal sys)).
            removal_list_blobs record' = removal_list_blobs record)
         \<or> (\<forall>root_generation.
              Index_generation_blob root_generation \<in> removal_list_blobs record'
              \<longrightarrow> root_generation < safe_generation (system_sip sys'))) \<Longrightarrow>
       live_root_blobs sys'"
    proof -
      assume cases: "\<And>record'. record' \<in> ran (removal_records (system_removal sys')) \<Longrightarrow>
         (\<exists>record \<in> ran (removal_records (system_removal sys)).
            removal_list_blobs record' = removal_list_blobs record)
         \<or> (\<forall>root_generation.
              Index_generation_blob root_generation \<in> removal_list_blobs record'
              \<longrightarrow> root_generation < safe_generation (system_sip sys'))"
      show "live_root_blobs sys'"
        unfolding live_root_blobs_def
      proof (intro ballI allI impI)
        fix record' root_generation
        assume in_ran: "record' \<in> ran (removal_records (system_removal sys'))"
          and root: "Index_generation_blob root_generation \<in> removal_record_blobs record'"
        from removal_root_in_list[OF guarantee' in_ran root]
        have listed: "Index_generation_blob root_generation \<in> removal_list_blobs record'" .
        from cases[OF in_ran] show "root_generation < safe_generation (system_sip sys')"
        proof
          assume "\<exists>record \<in> ran (removal_records (system_removal sys)).
                    removal_list_blobs record' = removal_list_blobs record"
          then obtain old_record where "old_record \<in> ran (removal_records (system_removal sys))"
            "removal_list_blobs record' = removal_list_blobs old_record" by blast
          then have "Index_generation_blob root_generation \<in> removal_list_blobs old_record"
            using listed by simp
          from lists[OF \<open>old_record \<in> _\<close> this] mono
          show ?thesis by simp
        next
          assume "\<forall>root_generation. Index_generation_blob root_generation \<in> removal_list_blobs record'
                    \<longrightarrow> root_generation < safe_generation (system_sip sys')"
          with listed show ?thesis by blast
        qed
      qed
    qed
    from assms(4) True show ?thesis
    proof (cases rule: system_step.cases)
      case (removal_alone removal_after shared_after)
      show ?thesis
      proof (rule lists_new)
        fix record'
        assume "record' \<in> ran (removal_records (system_removal sys'))"
        with removal_alone have "record' \<in> ran (removal_records removal_after)" by simp
        from removal_alone have "system_removal.removal_step
                                     (system_removal sys)
                                     (removal_shared_of sys)
                                     None
                                     removal_after
                                     shared_after"
          by blast
        from removal_internal_lists[OF this \<open>record' \<in> ran (removal_records removal_after)\<close>]
        show
          "(\<exists>record \<in> ran (removal_records (system_removal sys)).
              removal_list_blobs record' = removal_list_blobs record)
           \<or> (\<forall>root_generation.
                Index_generation_blob root_generation \<in> removal_list_blobs record'
                \<longrightarrow> root_generation < safe_generation (system_sip sys'))"
          by blast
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
        "blobs = cleanup_old_metadata_blobs expected published existing new_data"
        by (auto simp: system_guarantee_def finalizer_guarantee_def)
      then have below: "\<And>root_generation. Index_generation_blob root_generation \<in> blobs
                          \<Longrightarrow> root_generation < published"
        using cleanup_old_metadata_blobs_root_below by blast
      from assms(2) position have "published \<le> safe_generation (system_sip sys)"
        by (auto simp: live_publications_def)
      with mono have safe: "published \<le> safe_generation (system_sip sys')" by simp
      show ?thesis
      proof (rule lists_new)
        fix record'
        assume "record' \<in> ran (removal_records (system_removal sys'))"
        with new have "record' \<in> ran (removal_records removal_after)" by simp
        from removal_create_lists[OF create this] show
          "(\<exists>record \<in> ran (removal_records (system_removal sys)).
              removal_list_blobs record' = removal_list_blobs record)
           \<or> (\<forall>root_generation.
                Index_generation_blob root_generation \<in> removal_list_blobs record'
                \<longrightarrow> root_generation < safe_generation (system_sip sys'))"
        proof
          assume "removal_list_blobs record' = blobs"
          then show ?thesis using below safe by (metis less_le_trans)
        next
          assume "\<exists>record \<in> ran (removal_records (system_removal sys)).
                    removal_list_blobs record' = removal_list_blobs record"
          then show ?thesis by blast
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
        and in_shards: "rewrite_blobs_in_shards rewrite_map"
        by (auto simp: system_guarantee_def delete_guarantee_def)
      from removals have "blobs = fst (delete_removals run rewrite_map new_data published preserved)"
        by (metis fst_conv)
      with delete_removals_root_below[OF in_shards]
      have below:
        "\<And>root_generation. Index_generation_blob root_generation \<in> blobs \<Longrightarrow> root_generation < published"
        by blast
      from assms(2) position have "published \<le> safe_generation (system_sip sys)"
        by (auto simp: live_publications_def)
      with mono have safe: "published \<le> safe_generation (system_sip sys')" by simp
      show ?thesis
      proof (rule lists_new)
        fix record'
        assume "record' \<in> ran (removal_records (system_removal sys'))"
        with new have "record' \<in> ran (removal_records removal_after)" by simp
        from removal_create_lists[OF create this] show
          "(\<exists>record \<in> ran (removal_records (system_removal sys)).
              removal_list_blobs record' = removal_list_blobs record)
           \<or> (\<forall>root_generation.
                Index_generation_blob root_generation \<in> removal_list_blobs record'
                \<longrightarrow> root_generation < safe_generation (system_sip sys'))"
        proof
          assume "removal_list_blobs record' = blobs"
          then show ?thesis using below safe by (metis less_le_trans)
        next
          assume "\<exists>record \<in> ran (removal_records (system_removal sys)).
                    removal_list_blobs record' = removal_list_blobs record"
          then show ?thesis by blast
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
      proof (rule lists_new)
        fix record'
        assume "record' \<in> ran (removal_records (system_removal sys'))"
        with new have "record' \<in> ran (removal_records removal_after)" by simp
        from removal_create_lists[OF create this] show
          "(\<exists>record \<in> ran (removal_records (system_removal sys)).
              removal_list_blobs record' = removal_list_blobs record)
           \<or> (\<forall>root_generation.
                Index_generation_blob root_generation \<in> removal_list_blobs record'
                \<longrightarrow> root_generation < safe_generation (system_sip sys'))"
        proof
          assume "removal_list_blobs record' = blobs"
          then show ?thesis using cleanup_list_blobs(4)[OF list] new by auto
        next
          assume "\<exists>record \<in> ran (removal_records (system_removal sys)).
                    removal_list_blobs record' = removal_list_blobs record"
          then show ?thesis by blast
        qed
      qed
    qed auto
  qed
qed

end
