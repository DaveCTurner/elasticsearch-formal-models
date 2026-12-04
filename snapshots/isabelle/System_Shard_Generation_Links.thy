theory System_Shard_Generation_Links
  imports System_Shard_Copy
begin

section \<open>The links of the finalize and of the copy are preserved\<close>

text \<open>
  The links of the finalize and of the copy are preserved by every step, and the live set.
\<close>

lemma link_finalize_step:
  assumes "system_guarantee sys" and "link_finalize_slot sys" and "link_expected_safe sys"
    and "link_finalize_results sys" and "link_finalize_data sys" and "link_shard_copy sys"
    and "system_step participants sys sys'"
  shows "link_finalize_results sys' \<and> link_finalize_data sys'"
proof -
  from assms(1) have excl: "exclusion (system_sip sys)" and distinct: "distinct_snapshots (system_sip sys)"
    by (simp_all add: system_guarantee_def sip_guarantee_def)
  from assms(1) have fin_g: "finalizer_guarantee (system_finalize sys) (finalize_view (system_common sys))"
    by (simp add: system_guarantee_def)
  have task: "\<And>position. system_finalize sys = Some position \<Longrightarrow> \<not> finalize_position_emitting position
      \<Longrightarrow> \<exists>expected. write_task (system_sip sys)
                      = Write_finalizing (finalize_position_snapshot position) expected"
    using assms(2) by (auto simp: link_finalize_slot_def)
  have held: "\<And>event sip_after entry.
      sip_step (system_sip sys) event sip_after
      \<Longrightarrow> \<forall>snapshot_id reported.
            event \<noteq> Some (Receive_finalize_response (Finalize_done snapshot_id reported))
      \<Longrightarrow> \<forall>snapshot_id. event \<noteq> Some (Receive_finalize_response (Finalize_failed snapshot_id))
      \<Longrightarrow> (\<exists>snapshot_id expected. write_task (system_sip sys) = Write_finalizing snapshot_id expected)
      \<Longrightarrow> entry \<in> set (entries (system_sip sys)) \<Longrightarrow> completed entry
      \<Longrightarrow> (\<exists>kept \<in> set (entries sip_after). snapshot kept = snapshot entry
                                          \<and> shards kept = shards entry)
        \<and> repository_shard_generations sip_after = repository_shard_generations (system_sip sys)"
  proof -
    fix event sip_after entry
    assume sip: "sip_step (system_sip sys) event sip_after"
      and nf: "\<forall>snapshot_id reported.
                 event \<noteq> Some (Receive_finalize_response (Finalize_done snapshot_id reported))"
      and nfail: "\<forall>snapshot_id. event \<noteq> Some (Receive_finalize_response (Finalize_failed snapshot_id))"
      and "\<exists>snapshot_id expected. write_task (system_sip sys) = Write_finalizing snapshot_id expected"
      and member: "entry \<in> set (entries (system_sip sys))" and finished: "completed entry"
    then obtain snapshot_id expected where
      slot: "write_task (system_sip sys) = Write_finalizing snapshot_id expected" by blast
    from sip_step_finalizing_keeps_entry[OF sip excl slot member finished] nf nfail
    have kept: "write_task sip_after = write_task (system_sip sys)
                \<and> (\<exists>kept \<in> set (entries sip_after). snapshot kept = snapshot entry
                                                    \<and> shards kept = shards entry)"
      by blast
    show "(\<exists>kept \<in> set (entries sip_after). snapshot kept = snapshot entry
                                            \<and> shards kept = shards entry)
          \<and> repository_shard_generations sip_after = repository_shard_generations (system_sip sys)"
    proof (cases "\<exists>reported shards. event = Some (Receive_delete_published reported shards)")
      case True
      then obtain reported shards where "event = Some (Receive_delete_published reported shards)" by blast
      with sip_step_delete_published_copy sip kept slot
      show ?thesis by fastforce
    next
      case False
      then have nd: "\<forall>reported shards. event \<noteq> Some (Receive_delete_published reported shards)" by blast
      from sip_step_copy_stays[OF sip nf nd nfail] kept
      show ?thesis by blast
    qed
  qed
  have keep: "\<And>event sip_after sys''.
      sip_step (system_sip sys) event sip_after
      \<Longrightarrow> \<forall>snapshot_id reported.
            event \<noteq> Some (Receive_finalize_response (Finalize_done snapshot_id reported))
      \<Longrightarrow> \<forall>snapshot_id. event \<noteq> Some (Receive_finalize_response (Finalize_failed snapshot_id))
      \<Longrightarrow> system_sip sys'' = sip_after \<Longrightarrow> system_finalize sys'' = system_finalize sys
      \<Longrightarrow> system_handed sys \<subseteq> system_handed sys''
      \<Longrightarrow> link_finalize_results sys'' \<and> link_finalize_data sys''"
  proof -
    fix event sip_after and sys'' :: system
    assume sip: "sip_step (system_sip sys) event sip_after"
      and nf: "\<forall>snapshot_id reported.
                 event \<noteq> Some (Receive_finalize_response (Finalize_done snapshot_id reported))"
      and nfail: "\<forall>snapshot_id. event \<noteq> Some (Receive_finalize_response (Finalize_failed snapshot_id))"
      and s1: "system_sip sys'' = sip_after" and s2: "system_finalize sys'' = system_finalize sys"
      and s3: "system_handed sys \<subseteq> system_handed sys''"
    have c1: "link_finalize_results sys''"
      unfolding link_finalize_results_def
    proof (intro allI impI)
      fix position snapshot_id results
      assume pos: "system_finalize sys'' = Some position"
        and res: "finalize_position_results position = Some (snapshot_id, results)"
      from pos s2 have old: "system_finalize sys = Some position" by simp
      from res have "\<not> finalize_position_emitting position" by (cases position) auto
      from task[OF old this] obtain expected where slot: "\<exists>snapshot_id expected.
          write_task (system_sip sys) = Write_finalizing snapshot_id expected" by blast
      from assms(4) old res obtain entry where
        entry: "entry \<in> set (entries (system_sip sys))" "snapshot entry = snapshot_id"
        "completed entry" "entry_shard_results entry = results"
        by (auto simp: link_finalize_results_def)
      from held[OF sip nf nfail slot entry(1,3)] s1
      obtain kept where
        kept: "kept \<in> set (entries (system_sip sys''))" "snapshot kept = snapshot entry"
        "shards kept = shards entry" by blast
      have "completed kept" using entry(3) kept(3) by (simp add: completed_def)
      moreover have "entry_shard_results kept = results"
      proof -
        have "entry_shard_results kept = entry_shard_results entry"
          by (rule ext) (simp add: entry_shard_results_def kept(3))
        with entry(4) show ?thesis by simp
      qed
      ultimately show "\<exists>entry \<in> set (entries (system_sip sys'')).
          snapshot entry = snapshot_id \<and> completed entry \<and> entry_shard_results entry = results"
        using kept(1,2) entry(2) by blast
    qed
    have c2: "link_finalize_data sys''"
      unfolding link_finalize_data_def
    proof (intro conjI allI impI)
      fix snapshot_id results expected existing metas outstanding
      assume "system_finalize sys'' = Some (Write_snapshot_metadata
                                                snapshot_id
                                                results
                                                expected
                                                existing
                                                metas
                                                outstanding)"
      with s2 have old: "system_finalize sys = Some (Write_snapshot_metadata
                                                         snapshot_id
                                                         results
                                                         expected
                                                         existing
                                                         metas
                                                         outstanding)"
        by simp
      from link_finalize_data_write[OF assms(5) old]
      show "snapshot_id \<in> snapshots existing \<Longrightarrow> results_listed existing results" by blast
    next
      fix snapshot_id expected existing new_data
      assume pos: "system_finalize sys'' = Some (Finalizer_Contract.Await_publication
                                                     snapshot_id
                                                     expected
                                                     existing
                                                     new_data)"
      with s2 have old: "system_finalize sys = Some (Finalizer_Contract.Await_publication
                                                         snapshot_id
                                                         expected
                                                         existing
                                                         new_data)" by simp
      from link_finalize_data_await[OF assms(5) old]
      have "finalize_data_from_entry (system_sip sys) snapshot_id existing new_data" .
      then obtain entry where entry: "entry \<in> set (entries (system_sip sys))" "snapshot entry = snapshot_id"
        "completed entry"
        "\<forall>key. delete_done_shard_generations new_data key =
           (case shards entry key of
              Some (Shard_Snapshot_Status.Shard_success success) \<Rightarrow> success
            | _ \<Rightarrow> delete_done_shard_generations existing key)"
        "snapshot_id \<in> snapshots existing \<longrightarrow> results_listed existing (entry_shard_results entry)"
        "\<exists>metas. new_data
                 = finalize_add_snapshot snapshot_id (entry_shard_results entry) metas existing"
        by (auto simp: finalize_data_from_entry_def)
      from task[OF old] have slot: "\<exists>snapshot_id expected.
          write_task (system_sip sys) = Write_finalizing snapshot_id expected" by auto
      from held[OF sip nf nfail slot entry(1,3)] s1
      obtain kept where
        kept: "kept \<in> set (entries (system_sip sys''))" "snapshot kept = snapshot entry"
        "shards kept = shards entry"
        and copy_fun: "repository_shard_generations (system_sip sys'')
                     = repository_shard_generations (system_sip sys)" by auto
      have kept_completed: "completed kept" using entry(3) kept(3) by (simp add: completed_def)
      have kept_results: "entry_shard_results kept = entry_shard_results entry"
        by (rule ext) (simp add: entry_shard_results_def kept(3))
      show "finalize_data_from_entry (system_sip sys'') snapshot_id existing new_data"
        unfolding finalize_data_from_entry_def
      proof (rule bexI[of _ kept])
        show "snapshot kept = snapshot_id
              \<and> completed kept
              \<and> (\<forall>key. delete_done_shard_generations new_data key =
                     (case shards kept key of
                        Some (Shard_Snapshot_Status.Shard_success success) \<Rightarrow> success
                      | _ \<Rightarrow> delete_done_shard_generations existing key))
              \<and> (snapshot_id \<in> snapshots existing
                  \<longrightarrow> results_listed existing (entry_shard_results kept))
              \<and> (\<exists>metas. new_data
                         = finalize_add_snapshot
                               snapshot_id
                               (entry_shard_results kept)
                               metas
                               existing)"
          using entry kept kept_completed kept_results by (simp add: kept(3))
      next
        show "kept \<in> set (entries (system_sip sys''))" by (rule kept(1))
      qed
      show "finalize_copy_agrees sys'' existing"
        by (rule finalize_copy_agrees_frame[OF copy_fun s3 link_finalize_data_copy[OF assms(5) old]])
    qed
    from c1 c2 show "link_finalize_results sys'' \<and> link_finalize_data sys''" by blast
  qed
  from system_step_handed_grows[OF assms(7)] have grows: "system_handed sys \<subseteq> system_handed sys'" .
  have frame: "system_sip sys' = system_sip sys \<Longrightarrow> system_finalize sys' = system_finalize sys \<Longrightarrow>
      link_finalize_results sys' \<and> link_finalize_data sys'"
    using link_finalize_frame[OF _ _ grows assms(4,5)] by blast
  from assms(7) show ?thesis
  proof (cases rule: system_step.cases)
    case (sip_alone event sip_after)
    from sip_local_event_cases[OF sip_alone(3)] have nf: "\<forall>snapshot_id reported.
                event \<noteq> Some (Receive_finalize_response (Finalize_done snapshot_id reported))"
      by simp
    from sip_alone have "system_sip sys' = sip_after" "system_finalize sys' = system_finalize sys" by auto
    with grows keep[OF sip_alone(2) nf conjunct1[OF sip_local_event_no_failure[OF sip_alone(3)]]]
    show ?thesis by blast
  next
    case (publish_snapshot_statuses snapshot_status_entry snapshot_status_index snapshot_status_shard snapshot_status_previous)
    then show ?thesis using frame by auto
  next
    case (shard_alone shard_after shared_after)
    then show ?thesis using frame by auto
  next
    case (root_alone root_after shared_after)
    then show ?thesis using frame by auto
  next
    case (root_fault_alone root_after shared_after)
    then show ?thesis using frame by auto
  next
    case (finalize_alone finalize_after shared_after)
    from finalize_alone(2) have step: "finalizer_step
                                           (system_finalize sys)
                                           (finalize_view (system_common sys))
                                           None
                                           finalize_after
                                           shared_after" by simp
    from finalize_alone have sipeq: "system_sip sys' = system_sip sys"
      and fineq: "system_finalize sys' = finalize_after" by auto
    from step have "finalize_read_existing_data
                        (system_finalize sys)
                        (finalize_view (system_common sys))
                        finalize_after
                        shared_after
                    \<or> finalize_write_metadata_blob
                          (system_finalize sys)
                          (finalize_view (system_common sys))
                          finalize_after
                          shared_after"
      unfolding finalizer_step_def by auto
    then show ?thesis
    proof
      assume read: "finalize_read_existing_data
                        (system_finalize sys)
                        (finalize_view (system_common sys))
                        finalize_after
                        shared_after"
      then obtain snapshot_id results expected where
        pos: "system_finalize sys = Some (Read_existing_data snapshot_id results expected)"
        unfolding finalize_read_existing_data_def by blast
      from finalize_read_existing_listed[OF read pos]
      obtain existing metas outstanding where
        new: "finalize_after = Some (Write_snapshot_metadata
                                         snapshot_id
                                         results
                                         expected
                                         existing
                                         metas
                                         outstanding)"
        and listed: "snapshot_id \<in> snapshots existing \<longrightarrow> results_listed existing results"
        by blast
      from assms(4) pos have c1: "\<exists>entry \<in> set (entries (system_sip sys)). snapshot entry = snapshot_id
                                                                           \<and> completed entry
                                                                           \<and> entry_shard_results entry = results"
        by (auto simp: link_finalize_results_def)
      show ?thesis
        unfolding link_finalize_results_def link_finalize_data_def
        using sipeq fineq new listed c1 assms(4,5)
        by (auto simp: finalize_data_from_entry_def link_finalize_results_def)
    next
      assume slot: "finalize_write_metadata_blob
                        (system_finalize sys)
                        (finalize_view (system_common sys))
                        finalize_after
                        shared_after"
      then obtain snapshot_id results expected existing metas outstanding outstanding' where
        pos: "system_finalize sys = Some (Write_snapshot_metadata
                                              snapshot_id
                                              results
                                              expected
                                              existing
                                              metas
                                              outstanding)"
        and new: "finalize_after = Some (Write_snapshot_metadata
                                             snapshot_id
                                             results
                                             expected
                                             existing
                                             metas
                                             outstanding')"
        unfolding finalize_write_metadata_blob_def by blast
      show ?thesis
        unfolding link_finalize_results_def link_finalize_data_def
        using sipeq fineq new pos assms(4,5)
        by (auto simp: finalize_data_from_entry_def link_finalize_results_def link_finalize_data_def)
    qed
  next
    case (delete_alone delete_after shared_after)
    then show ?thesis using frame by auto
  next
    case (removal_alone removal_after shared_after)
    then show ?thesis using frame by auto
  next
    case (repository_cleanup_list old blobs containers removal_after)
    then show ?thesis using frame by auto
  next
    case (restore_alone restore_after shared_after)
    then show ?thesis using frame by auto
  next
    case (shard_result result shard_after shared_after sip_after)
    from shard_result have "system_sip sys' = sip_after" "system_finalize sys' = system_finalize sys"
      by auto
    with grows keep[OF shard_result(3)] show ?thesis by blast
  next
    case (finalize_request request sip_after finalize_after)
    obtain snapshot_id expected request_results where
      request: "request = Finalize_start snapshot_id expected request_results" by (cases request)
    from sip_step_send_finalize_completed[OF finalize_request(2)[unfolded request]]
    obtain entry where entries: "entries sip_after = entries (system_sip sys)"
      and entry: "entry \<in> set (entries (system_sip sys))" "snapshot entry = snapshot_id" "completed entry"
        "request_results = entry_shard_results entry" by blast
    from finalize_request(3)[unfolded request] have "finalize_after =
        Some (Read_existing_data snapshot_id request_results expected)"
      using finalizer_step_shape by blast
    with finalize_request entries entry show ?thesis
      by (auto simp: link_finalize_results_def link_finalize_data_def)
  next
    case (root_request_finalize request finalize_after root_after)
    from finalizer_step_shape[OF root_request_finalize(2)]
    obtain snapshot_id results expected existing metas
      new_data where
      pos: "system_finalize sys = Some (Write_snapshot_metadata
                                            snapshot_id
                                            results
                                            expected
                                            existing
                                            metas
                                            {})"
      and data: "new_data = finalize_add_snapshot snapshot_id results metas existing"
      and new: "finalize_after = Some (Finalizer_Contract.Await_publication
                                           snapshot_id
                                           expected
                                           existing
                                           new_data)"
      using root_request_finalize(2) by auto
    from link_finalize_data_write[OF assms(5) pos]
    have listed: "snapshot_id \<in> snapshots existing \<longrightarrow> results_listed existing results" .
    from assms(4) pos obtain entry where entry: "entry \<in> set (entries (system_sip sys))"
      "snapshot entry = snapshot_id" "completed entry" "entry_shard_results entry = results"
      by (auto simp: link_finalize_results_def)
    from fin_g pos have ok: "finalize_position_ok (finalize_view (system_common sys))
                                (Write_snapshot_metadata
                                     snapshot_id
                                     results
                                     expected
                                     existing
                                     metas
                                     {})"
      by (simp add: finalizer_guarantee_def)
    then have at: "repository_data_at (system_store (system_common sys)) expected = Some existing" by simp
    from assms(3) pos have safe: "expected = safe_generation (system_sip sys)"
      by (auto simp: link_expected_safe_def)
    from assms(6) obtain data0 where at0: "repository_data_at (system_store (system_common sys))
                                              (safe_generation (system_sip sys)) = Some data0"
      and copy: "\<forall>index shard. repository_shard_generations (system_sip sys) (index, shard)
                    = delete_done_shard_generations data0 (index, shard)
                               \<or> ((index, shard), repository_shard_generations (system_sip sys) (index, shard))
                                   \<in> system_handed sys"
      by (auto simp: link_shard_copy_def)
    from at at0 safe have "data0 = existing" by simp
    with copy have agrees: "finalize_copy_agrees sys existing" by (simp add: finalize_copy_agrees_def)
    have agrees': "finalize_copy_agrees sys' existing"
      by (rule finalize_copy_agrees_frame[OF _ grows agrees]) (simp add: root_request_finalize)
    have gens: "\<forall>key :: index_id \<times> nat. delete_done_shard_generations new_data key =
        (case shards entry key of
           Some (Shard_Snapshot_Status.Shard_success success) \<Rightarrow> success
         | _ \<Rightarrow> delete_done_shard_generations existing key)"
    proof
      fix key :: "index_id \<times> nat"
      obtain index shard where key: "key = (index, shard)" by (cases key)
      show "delete_done_shard_generations new_data key =
        (case shards entry key of
           Some (Shard_Snapshot_Status.Shard_success success) \<Rightarrow> success
         | _ \<Rightarrow> delete_done_shard_generations existing key)"
      proof (cases "snapshot_id \<in> snapshots existing")
        case True
        with data have same: "new_data = existing" by (simp add: finalize_add_snapshot_def)
        from True listed have "results_listed existing results" by blast
        then show ?thesis
          using entry(4) key same
          by (cases "shards entry key")
             (auto simp: entry_shard_results_def results_listed_delete_done
               split: option.splits Shard_Snapshot_Status.shard_snapshot_status.splits)
      next
        case False
        with data have new_data: "new_data = add_snapshot snapshot_id results metas existing"
          by (simp add: finalize_add_snapshot_def)
        then show ?thesis
          using entry(4) key
          by (cases "shards entry key")
             (auto simp: entry_shard_results_def delete_done_shard_generations_def add_snapshot_def
               split: option.splits Shard_Snapshot_Status.shard_snapshot_status.splits)
      qed
    qed
    from root_request_finalize have "system_sip sys' = system_sip sys" by simp
    moreover from root_request_finalize new have fineq: "system_finalize sys' = finalize_after" by simp
    ultimately show ?thesis
      using new entry gens data listed
      using agrees'
      by (auto simp: link_finalize_results_def link_finalize_data_def finalize_data_from_entry_def)
  next
    case (root_publish_finalize new_generation root_after shared_after snapshot_id expected existing new_data
        finalize_after sip_after)
    from root_publish_finalize have fineq: "system_finalize sys' = finalize_after" by auto
    from finalizer_step_shape[OF root_publish_finalize(4)] root_publish_finalize(3)
    obtain cleanup_list where
      new: "finalize_after = Some (Emit_cleanup_list
                                       snapshot_id
                                       expected
                                       existing
                                       new_data
                                       new_generation
                                       cleanup_list)"
      by auto
    with fineq show ?thesis
      by (auto simp: link_finalize_results_def link_finalize_data_def)
  next
    case (delete_request request sip_after delete_after)
    obtain targets expected where request: "request = Delete_start targets expected" by (cases request)
    from delete_request have "system_sip sys' = sip_after" "system_finalize sys' = system_finalize sys"
      by auto
    with grows keep[OF delete_request(2)[unfolded request]]
    show ?thesis by blast
  next
    case (root_request_delete request delete_after root_after)
    then show ?thesis using frame by auto
  next
    case (root_publish_delete publish_generation root_after shared_after publish_run publish_rewrite publish_data delete_after publish_sip)
    from root_publish_delete have "system_sip sys' = publish_sip" "system_finalize sys' = system_finalize sys"
      by auto
    with grows keep[OF root_publish_delete(5)] show ?thesis by blast
  next
    case (delete_report reported_generation reported_shards delete_after sip_after)
    from delete_report have "system_sip sys' = sip_after" "system_finalize sys' = system_finalize sys"
      by auto
    with grows keep[OF delete_report(3)] show ?thesis by blast
  next
    case (finalize_list request finalize_after removal_after)
    from finalizer_step_shape[OF finalize_list(2)]
    have "finalize_after = None"
      using finalize_list(2) by auto
    with finalize_list show ?thesis
      by (auto simp: link_finalize_results_def link_finalize_data_def)
  next
    case (delete_list request delete_after removal_after)
    then show ?thesis using frame by auto
  next
    case (restore_marker marker restore_after sip_after)
    from restore_marker have "system_sip sys' = sip_after" "system_finalize sys' = system_finalize sys"
      by auto
    with grows keep[OF restore_marker(3)] show ?thesis by blast
  next
    case (finalize_write_failed failed_id finalize_after shared_after sip_after)
    from finalizer_fault_step_failure_ends[OF finalize_write_failed(2)] finalize_write_failed(4)
    show ?thesis by (simp add: link_finalize_results_def link_finalize_data_def)
  next
    case (root_fail_answer_finalize root_after snapshot_j expected_j existing_j new_j finalize_after sip_after)
    from finalizer_fault_step_publish_failed[OF root_fail_answer_finalize(4)] root_fail_answer_finalize(6)
    show ?thesis by (simp add: link_finalize_results_def link_finalize_data_def)
  next
    case (delete_write_failed key delete_after shared_after sip_after)
    from delete_write_failed have "system_sip sys' = sip_after" "system_finalize sys' = system_finalize sys"
      by auto
    with grows keep[OF delete_write_failed(3)] show ?thesis by blast
    next
      case (root_fail_answer_delete root_after run rewrite_map new_data delete_after sip_after)
      from root_fail_answer_delete have "system_sip sys' = sip_after" "system_finalize sys' = system_finalize sys"
        by auto
      with grows keep[OF root_fail_answer_delete(5)]
      show ?thesis by blast
  next
    case (root_resolve_adopt candidate repository_data root_after shared_after sip_after)
    from root_resolve_adopt have "system_sip sys' = sip_after" "system_finalize sys' = system_finalize sys"
      by auto
    with grows keep[OF root_resolve_adopt(3)]
    show ?thesis by blast
  next
    case master_takeover
    then show ?thesis by (auto simp: link_finalize_results_def link_finalize_data_def system_takeover_def)
    next
    case full_cluster_restart
    then show ?thesis by (auto simp: link_finalize_results_def link_finalize_data_def system_takeover_def)
  qed
qed

lemma link_shard_copy_of:
  assumes "repository_data_at (system_store (system_common sys)) (safe_generation (system_sip sys)) = Some data"
    and "\<And>index shard. repository_shard_generations (system_sip sys) (index, shard)
            = delete_done_shard_generations data (index, shard)
                       \<or> ((index, shard), repository_shard_generations (system_sip sys) (index, shard))
                           \<in> system_handed sys"
  shows "link_shard_copy sys"
  using assms unfolding link_shard_copy_def by blast

lemma link_shard_copy_step:
  assumes "system_guarantee sys" and "live_root_blobs sys" and "link_shard_copy sys"
    and "link_finalize_data sys" and "link_expected_safe sys" and "system_step participants sys sys'"
    and unresolved: "link_unresolved_roots sys"
  shows "link_shard_copy sys'"
proof -
  from assms(3) obtain repository_data where
    at: "repository_data_at (system_store (system_common sys)) (safe_generation (system_sip sys))
           = Some repository_data"
    and copy: "\<And>index shard. repository_shard_generations (system_sip sys) (index, shard)
                 = delete_done_shard_generations repository_data (index, shard)
                             \<or> ((index, shard), repository_shard_generations (system_sip sys) (index, shard))
                                 \<in> system_handed sys"
    by (auto simp: link_shard_copy_def)
  from system_step_handed_grows[OF assms(6)] have grows: "system_handed sys \<subseteq> system_handed sys'" .
  have at_same: "safe_generation (system_sip sys') = safe_generation (system_sip sys)
      \<Longrightarrow> repository_data_at (system_store (system_common sys')) (safe_generation (system_sip sys'))
            = Some repository_data"
  proof (cases "safe_generation (system_sip sys) = empty_repo_gen")
    case True
    with at have "repository_data = empty_repository_data" by (simp add: repository_data_at_def)
    with True show "safe_generation (system_sip sys') = safe_generation (system_sip sys) \<Longrightarrow> ?thesis"
      by (simp add: repository_data_at_def)
  next
    case False
    assume same_safe: "safe_generation (system_sip sys') = safe_generation (system_sip sys)"
    from at False have blob: "system_store (system_common sys) (Index_generation_blob (safe_generation (system_sip sys)))
                                = Some (Repository_data_blob repository_data)"
      by (auto simp: repository_data_at_def split: option.splits blob_content.splits)
    from system_step_root_present[OF assms(1,2,6)] blob
    have present: "system_store (system_common sys') (Index_generation_blob (safe_generation (system_sip sys)))
                     \<noteq> None" by simp
    from system_step_store(1)[OF assms(1,6)] blob present
    have "system_store (system_common sys') (Index_generation_blob (safe_generation (system_sip sys)))
            = Some (Repository_data_blob repository_data)" by auto
    with same_safe False show ?thesis by (simp add: repository_data_at_def)
  qed
  from system_step_copy_cases[OF assms(6)] show ?thesis
  proof (elim disjE)
    assume same: "repository_shard_generations (system_sip sys') = repository_shard_generations (system_sip sys)
                  \<and> safe_generation (system_sip sys') = safe_generation (system_sip sys)"
    from at_same same have at': "repository_data_at (system_store (system_common sys'))
                                    (safe_generation (system_sip sys')) = Some repository_data" by simp
    show ?thesis
    proof (rule link_shard_copy_of[OF at'])
      fix index shard
      from copy[of index shard] same
      show "repository_shard_generations (system_sip sys') (index, shard)
              = delete_done_shard_generations repository_data (index, shard)
            \<or> ((index, shard), repository_shard_generations (system_sip sys') (index, shard))
                \<in> system_handed sys'"
        using subsetD[OF grows] by metis
    qed
  next
    assume "\<exists>snapshot_id reported expected existing new_data finalize_after sip_after.
               sip_step
                   (system_sip sys)
                   (Some (Receive_finalize_response (Finalize_done snapshot_id reported)))
                   sip_after
               \<and> system_finalize sys = Some (Finalizer_Contract.Await_publication
                                                 snapshot_id
                                                 expected
                                                 existing
                                                 new_data)
               \<and> \<not> root_failing_operation (root_operation (system_root sys))
               \<and> finalizer_step
                     (system_finalize sys)
                     (finalize_view (system_common sys))
                     (Some (Root_published (Published reported)))
                     finalize_after
                     (finalize_view (system_common sys))
               \<and> system_store (system_common sys') = system_store (system_common sys)
               \<and> system_sip sys' = sip_after"
    then obtain snapshot_id reported expected existing new_data finalize_after sip_after where
      sip: "sip_step
                (system_sip sys)
                (Some (Receive_finalize_response (Finalize_done snapshot_id reported)))
                sip_after"
      and pos: "system_finalize sys = Some (Finalizer_Contract.Await_publication
                                                snapshot_id
                                                expected
                                                existing
                                                new_data)"
      and fin: "finalizer_step
                    (system_finalize sys)
                    (finalize_view (system_common sys))
                    (Some (Root_published (Published reported)))
                    finalize_after
                    (finalize_view (system_common sys))"
      and store: "system_store (system_common sys') = system_store (system_common sys)"
      and sipeq: "system_sip sys' = sip_after"
      by blast
    from finalizer_step_shape[OF fin] pos
    have rec: "empty_repo_gen < reported
               \<and> system_store (system_common sys) (Index_generation_blob reported)
                   = Some (Repository_data_blob new_data)"
      by (auto simp: finalize_view_def)
    then have blob: "system_store (system_common sys) (Index_generation_blob reported)
                       = Some (Repository_data_blob new_data)"
      and above: "empty_repo_gen < reported" by simp_all
    from link_finalize_data_await[OF assms(4) pos]
    have "finalize_data_from_entry (system_sip sys) snapshot_id existing new_data" .
    then obtain entry0 where entry0: "entry0 \<in> set (entries (system_sip sys))" "snapshot entry0 = snapshot_id"
      "\<forall>key. delete_done_shard_generations new_data key =
         (case shards entry0 key of
            Some (Shard_Snapshot_Status.Shard_success success) \<Rightarrow> success
          | _ \<Rightarrow> delete_done_shard_generations existing key)"
      by (auto simp: finalize_data_from_entry_def)
    from sip_step_finalize_done_copy[OF sip] obtain before entry after where
      entries: "entries (system_sip sys) = before @ entry # after" "snapshot entry = snapshot_id"
      and safe: "safe_generation sip_after = reported"
      and copy': "repository_shard_generations sip_after =
         (\<lambda>key. case shards entry key of
                  Some (Shard_Snapshot_Status.Shard_success success) \<Rightarrow> success
                | _ \<Rightarrow> repository_shard_generations (system_sip sys) key)" by blast
    from assms(1) have distinct: "distinct_snapshots (system_sip sys)"
      by (simp add: system_guarantee_def sip_guarantee_def)
    from entries entry0 have "entry0 = entry"
      using distinct_snapshots_same[OF distinct entry0(1)] by auto
    from link_finalize_data_copy[OF assms(4) pos] have agrees: "finalize_copy_agrees sys existing" .
    have at': "repository_data_at (system_store (system_common sys')) (safe_generation (system_sip sys'))
                 = Some new_data"
      using store sipeq safe blob above by (simp add: repository_data_at_def)
    show ?thesis
    proof (rule link_shard_copy_of[OF at'])
      fix index shard
      show "repository_shard_generations (system_sip sys') (index, shard)
              = delete_done_shard_generations new_data (index, shard)
            \<or> ((index, shard), repository_shard_generations (system_sip sys') (index, shard))
                \<in> system_handed sys'"
      proof -
        have e3: "\<And>key. delete_done_shard_generations new_data key =
            (case shards entry key of
               Some (Shard_Snapshot_Status.Shard_success success) \<Rightarrow> success
             | _ \<Rightarrow> delete_done_shard_generations existing key)"
          using spec[OF entry0(3)] \<open>entry0 = entry\<close> by metis
        from copy' sipeq have c3: "repository_shard_generations (system_sip sys') (index, shard) =
            (case shards entry (index, shard) of
               Some (Shard_Snapshot_Status.Shard_success success) \<Rightarrow> success
             | _ \<Rightarrow> repository_shard_generations (system_sip sys) (index, shard))"
          by simp
        show ?thesis
        proof (cases "\<exists>success. shards entry (index, shard)
                          = Some (Shard_Snapshot_Status.Shard_success success)")
          case True
          then obtain success where "shards entry (index, shard)
              = Some (Shard_Snapshot_Status.Shard_success success)" by blast
          with c3 e3[of "(index, shard)"] show ?thesis by simp
        next
          case False
          have notsucc: "(case shards entry (index, shard) of
               Some (Shard_Snapshot_Status.Shard_success success) \<Rightarrow> success
             | _ \<Rightarrow> (fallback :: shard_generation)) = fallback" for fallback
            using False by (auto split: option.splits Shard_Snapshot_Status.shard_snapshot_status.splits)
          from c3 notsucc have k1: "repository_shard_generations (system_sip sys') (index, shard)
              = repository_shard_generations (system_sip sys) (index, shard)" by metis
          from e3[of "(index, shard)"] notsucc have k2: "delete_done_shard_generations new_data (index, shard)
              = delete_done_shard_generations existing (index, shard)" by metis
          from agrees[unfolded finalize_copy_agrees_def]
          have "repository_shard_generations (system_sip sys) (index, shard)
              = delete_done_shard_generations existing (index, shard)
                \<or> ((index, shard), repository_shard_generations (system_sip sys) (index, shard))
                    \<in> system_handed sys" by blast
          then show ?thesis
          proof
            assume "repository_shard_generations (system_sip sys) (index, shard)
                      = delete_done_shard_generations existing (index, shard)"
            with k1 k2 show ?thesis by simp
          next
            assume "((index, shard), repository_shard_generations (system_sip sys) (index, shard))
                      \<in> system_handed sys"
            then have "((index, shard), repository_shard_generations (system_sip sys) (index, shard))
                         \<in> system_handed sys'" by (rule subsetD[OF grows])
            with k1 show ?thesis by simp
          qed
        qed
      qed
    qed
  next
    assume "\<exists>reported run rewrite_map new_data sip_after.
               sip_step
                   (system_sip sys)
                   (Some (Receive_delete_published reported (delete_done_shard_generations new_data)))
                   sip_after
               \<and> system_delete sys = Some (Delete_Snapshots_Contract.Await_publication
                                               run
                                               rewrite_map
                                               new_data)
               \<and> \<not> root_failing_operation (root_operation (system_root sys))
               \<and> empty_repo_gen < reported
               \<and> system_store (system_common sys) (Index_generation_blob reported)
                   = Some (Repository_data_blob new_data)
               \<and> system_store (system_common sys') = system_store (system_common sys)
               \<and> system_sip sys' = sip_after"
    then obtain reported run rewrite_map new_data sip_after where
      sip: "sip_step
                (system_sip sys)
                (Some (Receive_delete_published reported (delete_done_shard_generations new_data)))
                sip_after"
      and above: "empty_repo_gen < reported"
      and blob: "system_store (system_common sys) (Index_generation_blob reported)
                   = Some (Repository_data_blob new_data)"
      and store: "system_store (system_common sys') = system_store (system_common sys)"
      and sipeq: "system_sip sys' = sip_after"
      by blast
    from sip_step_delete_published_copy[OF sip]
    have "repository_shard_generations sip_after = delete_done_shard_generations new_data"
      "safe_generation sip_after = reported" by simp_all
    with store sipeq blob above show ?thesis
      unfolding link_shard_copy_def by (auto simp: repository_data_at_def)
  next
    assume "\<exists>snapshot_id sip_after.
               sip_step
                   (system_sip sys)
                   (Some (Receive_finalize_response (Finalize_failed snapshot_id)))
                   sip_after
               \<and> (\<exists>position. system_finalize sys = Some position
                             \<and> \<not> finalize_position_emitting position)
               \<and> system_sip sys' = sip_after
               \<and> system_handed sys' = system_handed sys \<union> failed_finalize_handed (system_sip sys) snapshot_id"
    then obtain snapshot_id sip_after where
      sip: "sip_step
                (system_sip sys)
                (Some (Receive_finalize_response (Finalize_failed snapshot_id)))
                sip_after"
      and sipeq: "system_sip sys' = sip_after"
      and handed: "system_handed sys' = system_handed sys \<union> failed_finalize_handed (system_sip sys) snapshot_id"
      by blast
    from sip_step_finalize_failed_copy[OF sip] obtain before entry after where
      entries: "entries (system_sip sys) = before @ entry # after" "snapshot entry = snapshot_id"
      and safe: "safe_generation sip_after = safe_generation (system_sip sys)"
      and copy': "repository_shard_generations sip_after =
         (\<lambda>key. case shards entry key of
                  Some (Shard_Snapshot_Status.Shard_success success) \<Rightarrow> success
                | _ \<Rightarrow> repository_shard_generations (system_sip sys) key)" by blast
    from safe sipeq have sameg: "safe_generation (system_sip sys') = safe_generation (system_sip sys)" by simp
    from at_same[OF sameg] have at': "repository_data_at (system_store (system_common sys'))
                                    (safe_generation (system_sip sys')) = Some repository_data" .
    show ?thesis
    proof (rule link_shard_copy_of[OF at'])
      fix index shard
      show "repository_shard_generations (system_sip sys') (index, shard)
              = delete_done_shard_generations repository_data (index, shard)
            \<or> ((index, shard), repository_shard_generations (system_sip sys') (index, shard))
                \<in> system_handed sys'"
      proof (cases "\<exists>success. shards entry (index, shard)
                          = Some (Shard_Snapshot_Status.Shard_success success)")
        case True
        then obtain success where succ: "shards entry (index, shard)
              = Some (Shard_Snapshot_Status.Shard_success success)" by blast
        from copy' sipeq succ have c3: "repository_shard_generations (system_sip sys') (index, shard) = success"
          by simp
        from entries succ have "((index, shard), success) \<in> failed_finalize_handed (system_sip sys) snapshot_id"
          unfolding failed_finalize_handed_def by auto
        with handed c3 show ?thesis by simp
      next
        case False
        have notsucc: "(case shards entry (index, shard) of
               Some (Shard_Snapshot_Status.Shard_success success) \<Rightarrow> success
             | _ \<Rightarrow> (fallback :: shard_generation)) = fallback" for fallback
          using False by (auto split: option.splits Shard_Snapshot_Status.shard_snapshot_status.splits)
        from copy' sipeq notsucc have k1: "repository_shard_generations (system_sip sys') (index, shard)
              = repository_shard_generations (system_sip sys) (index, shard)" by metis
        from copy[of index shard] k1 handed show ?thesis by auto
      qed
    qed
  next
    assume "\<exists>candidate repository_data root_after shared_after sip_after.
               root_fault_step
                   (system_root sys)
                   (root_view (system_common sys))
                   (Some (Root_resolved candidate repository_data))
                   root_after
                   shared_after
               \<and> sip_step (system_sip sys) (Some (Receive_root_resolved candidate)) sip_after
               \<and> system_sip sys' = sip_after
               \<and> system_root sys' = root_after
               \<and> system_common sys' = root_inject shared_after (system_common sys)
               \<and> system_store (system_common sys') = system_store (system_common sys)
               \<and> system_handed sys' = system_handed sys \<union> adopted_handed (system_sip sys) repository_data"
    then obtain candidate adopted root_after shared_after sip_after where
      rstep: "root_fault_step
                  (system_root sys)
                  (root_view (system_common sys))
                  (Some (Root_resolved candidate adopted))
                  root_after
                  shared_after"
      and sip: "sip_step (system_sip sys) (Some (Receive_root_resolved candidate)) sip_after"
      and sipeq: "system_sip sys' = sip_after"
      and common: "system_common sys' = root_inject shared_after (system_common sys)"
      and handed: "system_handed sys' = system_handed sys \<union> adopted_handed (system_sip sys) adopted"
      by blast
    from adoption_register[OF assms(1) unresolved rstep common]
    have reg: "register_data sys' = Some adopted"
      and gen: "generation (system_metadata (system_common sys')) = candidate" by simp_all
    from sip_step_root_resolved[OF sip] sipeq
    have copy': "repository_shard_generations (system_sip sys') = repository_shard_generations (system_sip sys)"
      and safe': "safe_generation (system_sip sys') = candidate" by simp_all
    show ?thesis
    proof (rule link_shard_copy_of)
      from reg gen safe' show "repository_data_at (system_store (system_common sys'))
                                 (safe_generation (system_sip sys')) = Some adopted"
        by (simp add: register_data_def)
      fix index shard
      show "repository_shard_generations (system_sip sys') (index, shard)
              = delete_done_shard_generations adopted (index, shard)
            \<or> ((index, shard), repository_shard_generations (system_sip sys') (index, shard))
                \<in> system_handed sys'"
      proof (cases "repository_shard_generations (system_sip sys) (index, shard)
                      = delete_done_shard_generations adopted (index, shard)")
        case True
        with copy' show ?thesis by simp
      next
        case False
        then have "((index, shard), repository_shard_generations (system_sip sys) (index, shard))
                     \<in> adopted_handed (system_sip sys) adopted"
          by (auto simp: adopted_handed_def)
        with handed copy' show ?thesis by simp
      qed
    qed
  next
    assume rs: "restarted sys sys'"
    note eff = restarted_effects[OF rs]
    from at_same eff(1) have at': "repository_data_at (system_store (system_common sys'))
                                      (safe_generation (system_sip sys')) = Some repository_data"
      by simp
    show ?thesis
    proof (rule link_shard_copy_of[OF at'])
      fix index shard
      show "repository_shard_generations (system_sip sys') (index, shard)
              = delete_done_shard_generations repository_data (index, shard)
            \<or> ((index, shard), repository_shard_generations (system_sip sys') (index, shard))
                \<in> system_handed sys'"
      proof (cases "restart_copy (system_sip sys) (index, shard)
                      = repository_shard_generations (system_sip sys) (index, shard)")
        case True
        with copy[of index shard] eff(4) grows show ?thesis by auto
      next
        case False
        then have "((index, shard), restart_copy (system_sip sys) (index, shard))
                     \<in> restart_handed (system_sip sys)"
          by (auto simp: restart_handed_def)
        with eff(3,4) show ?thesis by auto
      qed
    qed
  qed
qed

subsection \<open>The live set\<close>

text \<open>
  The conjunction of the clauses and the links that every reachable state satisfies. The links of the
  containers (the containers a removal or a delete still has to drop are outside the live indices
  and minted) and of the restores come last.
\<close>

end
