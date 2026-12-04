theory System_Unresolved_Copy
  imports System_Unresolved_Shape
begin

section \<open>The copy and the retained data of the unresolved writes\<close>

text \<open>
  The master's copy of the shard generations and the retained data of a delete keep their relation to the data of a failed write under every step.
\<close>
lemma copy_relation_step:
  assumes guarantee: "system_guarantee sys" and chain: "link_shard_chain sys" and held_ok: "link_held_ok sys"
    and chosen: "link_generations_chosen sys"
    and step: "system_step participants sys sys'"
    and used_old: "old_gen \<in> used_generations sys"
    and hand: "repository_shard_generations (system_sip sys) key \<noteq> old_gen
               \<longrightarrow> generation_extends
                     (system_store (system_common sys))
                     key
                     old_gen
                     (repository_shard_generations (system_sip sys) key)
                 \<and> unheld_generation (system_sip sys) key old_gen"
    and cases: "repository_shard_generations (system_sip sys') key = repository_shard_generations (system_sip sys) key
                \<or> (\<exists>snapshot_id sip_after.
                      sip_step
                          (system_sip sys)
                          (Some (Receive_finalize_response (Finalize_failed snapshot_id)))
                          sip_after
                      \<and> system_sip sys' = sip_after)"
    and differs': "repository_shard_generations (system_sip sys') key \<noteq> old_gen"
  shows "generation_extends
             (system_store (system_common sys'))
             key
             old_gen
             (repository_shard_generations (system_sip sys') key)
         \<and> unheld_generation (system_sip sys') key old_gen"
proof -
  note used_copy = used_copy_generation[OF chosen, of key]
  note stays_old = used_generation_stays[OF guarantee step used_old, of key]
  note stays_copy = used_generation_stays[OF guarantee step used_copy, of key]
  from guarantee have queueing: "queueing (system_sip sys)" and distinct: "distinct_snapshots (system_sip sys)"
    by (simp_all add: system_guarantee_def sip_guarantee_def)
  from chosen have ordered: "success_chain_ordered (system_sip sys)"
    by (simp add: link_generations_chosen_def generations_fresh_def)
  have kept: "repository_shard_generations (system_sip sys') key = repository_shard_generations (system_sip sys) key
              \<Longrightarrow> ?thesis"
  proof -
    assume k1: "repository_shard_generations (system_sip sys') key = repository_shard_generations (system_sip sys) key"
    from differs' k1 hand have e: "generation_extends
                                       (system_store (system_common sys))
                                       key
                                       old_gen
                                       (repository_shard_generations (system_sip sys) key)"
      and u: "unheld_generation (system_sip sys) key old_gen" by simp_all
    from extends_transfer[OF e stays_old stays_copy] k1
    have "generation_extends
              (system_store (system_common sys'))
              key
              old_gen
              (repository_shard_generations (system_sip sys') key)" by simp
    moreover from unheld_generation_step[OF guarantee step u disjI2[OF used_old] differs']
    have "unheld_generation (system_sip sys') key old_gen" .
    ultimately show ?thesis by blast
  qed
  from cases show ?thesis
  proof
    assume "repository_shard_generations (system_sip sys') key = repository_shard_generations (system_sip sys) key"
    then show ?thesis by (rule kept)
  next
    assume "\<exists>snapshot_id sip_after.
               sip_step
                   (system_sip sys)
                   (Some (Receive_finalize_response (Finalize_failed snapshot_id)))
                   sip_after
               \<and> system_sip sys' = sip_after"
    then obtain snapshot_id sip_after where
      sip: "sip_step
                (system_sip sys)
                (Some (Receive_finalize_response (Finalize_failed snapshot_id)))
                sip_after"
      and sipeq: "system_sip sys' = sip_after" by blast
    from sip_step_finalize_failed_copy[OF sip] obtain before entry after where
      entries: "entries (system_sip sys) = before @ entry # after" "snapshot entry = snapshot_id"
      and copy': "repository_shard_generations sip_after =
         (\<lambda>key. case shards entry key of
                  Some (Shard_Snapshot_Status.Shard_success success) \<Rightarrow> success
                | _ \<Rightarrow> repository_shard_generations (system_sip sys) key)" by blast
    from copy' sipeq have c3: "repository_shard_generations (system_sip sys') key =
        (case shards entry key of
           Some (Shard_Snapshot_Status.Shard_success success) \<Rightarrow> success
         | _ \<Rightarrow> repository_shard_generations (system_sip sys) key)" by simp
    have member: "entry \<in> set (entries (system_sip sys))" using entries(1) by simp
    show ?thesis
    proof (cases "\<exists>success. shards entry key = Some (Shard_Snapshot_Status.Shard_success success)")
      case True
      then obtain success where success: "shards entry key = Some (Shard_Snapshot_Status.Shard_success success)" by blast
      with c3 have k1: "repository_shard_generations (system_sip sys') key = success" by simp
      with differs' have differs_success: "success \<noteq> old_gen" by simp
      from chain_entry_extends[OF chain held_ok member success]
      have e_copy: "generation_extends
                        (system_store (system_common sys))
                        key
                        (repository_shard_generations (system_sip sys) key)
                        success"
        and present_copy: "generation_entries
                               (system_store (system_common sys))
                               key
                               (repository_shard_generations (system_sip sys) key) \<noteq> None" by simp_all
      have success_held: "shard_held (system_sip sys) key success"
        unfolding shard_held_def using member success by (intro disjI2 bexI[of _ entry]) simp_all
      from shard_held_present[OF held_ok success_held]
      have present_success: "generation_entries (system_store (system_common sys)) key success \<noteq> None" .
      note stays_success = generation_stays_present[OF guarantee step present_success]
      have e_old: "generation_extends (system_store (system_common sys)) key old_gen success"
      proof (cases "repository_shard_generations (system_sip sys) key = old_gen")
        case True
        with e_copy show ?thesis by simp
      next
        case False
        from hand False have "generation_extends
                                  (system_store (system_common sys))
                                  key
                                  old_gen
                                  (repository_shard_generations (system_sip sys) key)" by simp
        from generation_extends_trans[OF this e_copy present_copy]
        show ?thesis .
      qed
      from extends_transfer[OF e_old stays_old stays_success] k1
      have extends': "generation_extends
                          (system_store (system_common sys'))
                          key
                          old_gen
                          (repository_shard_generations (system_sip sys') key)" by simp
      have unheld': "unheld_generation (system_sip sys') key old_gen"
      proof (cases "repository_shard_generations (system_sip sys) key = old_gen")
        case True
        from sip_failed_finalize_no_old_generation[OF queueing ordered distinct sip member entries(2) success]
          differs_success True
        show ?thesis using sipeq by (simp add: unheld_generation_def)
      next
        case False
        from hand False have u: "unheld_generation (system_sip sys) key old_gen" by simp
        from unheld_generation_step[OF guarantee step u disjI2[OF used_old] differs']
        show ?thesis .
      qed
      from extends' unheld' show ?thesis by blast
    next
      case False
      have notsucc: "\<And>fallback. (case shards entry key of
           Some (Shard_Snapshot_Status.Shard_success success) \<Rightarrow> success | _ \<Rightarrow> (fallback :: shard_generation)) = fallback"
        using False by (auto split: option.splits Shard_Snapshot_Status.shard_snapshot_status.splits)
      from c3 notsucc have "repository_shard_generations (system_sip sys') key
          = repository_shard_generations (system_sip sys) key" by metis
      then show ?thesis by (rule kept)
    qed
  qed
qed

lemma progress_retained:
  assumes "shard_progress_ok shared run key (Shard_rewritten update retained blobs)"
  shows "(\<forall>listing. generation_entries
                        (delete_store shared)
                        key
                        (delete_done_shard_generations (run_old run) key)
                    =
                     Some listing
                   \<longrightarrow> retained \<subseteq>\<^sub>m listing)
         \<and> (\<forall>uuid. update = Updated_shard_generation uuid
                \<longrightarrow> (\<forall>listing. generation_entries (delete_store shared) key (Shard_generation uuid) = Some listing
                          \<longrightarrow> listing = retained))"
proof -
  from assms obtain names where matches: "rewrite_matches
                                              (delete_store shared)
                                              (run_old run)
                                              (run_targets run)
                                              (fst key)
                                              (snd key)
                                              update
                                              retained"
    by auto
  from matches obtain entries where old: "old_shard_entries
                                              (delete_store shared)
                                              (run_old run)
                                              (fst key)
                                              (snd key)
                                              entries"
    and retained: "retained = retain_entries (surviving_names
                                                  (run_old run)
                                                  (run_targets run)
                                                  (fst key)) entries"
    and result: "case update of
            Updated_shard_generation uuid \<Rightarrow> \<not> entries_empty retained
            \<and> delete_store shared (Shard_generation_blob (fst key) (snd key) uuid)
                = Some (Shard_generation_content retained)
          | Deleted_shard_generation \<Rightarrow> entries_empty retained"
    by (auto simp: rewrite_matches_def)
  have subset: "retained \<subseteq>\<^sub>m entries"
    using retained by (auto simp: map_le_def retain_entries_def)
  have first: "\<forall>listing. generation_entries
                             (delete_store shared)
                             key
                             (delete_done_shard_generations (run_old run) key)
                         =
                          Some listing
                   \<longrightarrow> retained \<subseteq>\<^sub>m listing"
  proof (intro allI impI)
    fix listing
    assume listed: "generation_entries
                        (delete_store shared)
                        key
                        (delete_done_shard_generations (run_old run) key)
                    =
                     Some listing"
    from old show "retained \<subseteq>\<^sub>m listing"
    proof (unfold old_shard_entries_def, elim disjE conjE exE)
      assume gen: "shard_generations (run_old run) (fst key) (snd key) = Some New_shard_generation"
        and empty: "entries_empty entries"
      from listed gen have "listing = Map.empty"
        by (simp add: delete_done_shard_generations_def generation_entries_def)
      with empty retained show ?thesis by (auto simp: map_le_def retain_entries_def entries_empty_def)
    next
      fix uuid
      assume gen: "shard_generations (run_old run) (fst key) (snd key) = Some (Shard_generation uuid)"
        and blob: "delete_store shared (Shard_generation_blob (fst key) (snd key) uuid)
                     = Some (Shard_generation_content entries)"
      from listed gen blob have "listing = entries"
        by (simp add: delete_done_shard_generations_def generation_entries_def)
      with subset show ?thesis by simp
    qed
  qed
  have second: "\<forall>uuid. update = Updated_shard_generation uuid
              \<longrightarrow> (\<forall>listing. generation_entries (delete_store shared) key (Shard_generation uuid) = Some listing
                        \<longrightarrow> listing = retained)"
  proof (intro allI impI)
    fix uuid listing
    assume update: "update = Updated_shard_generation uuid"
      and listed: "generation_entries (delete_store shared) key (Shard_generation uuid) = Some listing"
    from result update have "delete_store shared (Shard_generation_blob (fst key) (snd key) uuid)
                               = Some (Shard_generation_content retained)" by simp
    with listed show "listing = retained" by (simp add: generation_entries_def)
  qed
  from first second show ?thesis by blast
qed


lemma link_delete_retained_step:
  assumes guarantee: "system_guarantee sys" and chosen: "link_generations_chosen sys"
    and retained: "link_delete_retained sys" and step: "system_step participants sys sys'"
  shows "link_delete_retained sys'"
  unfolding link_delete_retained_def
proof (intro allI impI)
  fix run rewrite_map new_data key update retained_files blobs
  assume pos': "system_delete sys' = Some (Delete_Snapshots_Contract.Await_publication
                                               run
                                               rewrite_map
                                               new_data)"
    and entry: "rewrite_map key = Some (Shard_rewritten update retained_files blobs)"
  from chosen have distinct: "news_distinct sys" by (simp add: link_generations_chosen_def)
  note grow = used_generations_grow[OF guarantee distinct step]
  show "delete_done_shard_generations (run_old run) key \<in> used_generations sys'
        \<and> (\<forall>listing. generation_entries
                         (system_store (system_common sys'))
                         key
                         (delete_done_shard_generations (run_old run) key)
                     =
                      Some listing
                       \<longrightarrow> retained_files \<subseteq>\<^sub>m listing)
        \<and> (\<forall>uuid. update = Updated_shard_generation uuid
               \<longrightarrow> Shard_generation uuid \<in> used_generations sys'
                 \<and> (\<forall>listing. generation_entries
                                  (system_store (system_common sys'))
                                  key
                                  (Shard_generation uuid)
                              =
                               Some listing
                                \<longrightarrow> listing = retained_files))"
  proof -
    have facts: "delete_done_shard_generations (run_old run) key \<in> used_generations sys
                 \<and> (\<forall>listing. generation_entries
                                  (system_store (system_common sys))
                                  key
                                  (delete_done_shard_generations (run_old run) key)
                              =
                               Some listing
                                \<longrightarrow> retained_files \<subseteq>\<^sub>m listing)
                 \<and> (\<forall>uuid. update = Updated_shard_generation uuid
                        \<longrightarrow> Shard_generation uuid \<in> used_generations sys
                          \<and> (\<forall>listing. generation_entries
                                           (system_store (system_common sys))
                                           key
                                           (Shard_generation uuid)
                                       =
                                        Some listing
                                         \<longrightarrow> listing = retained_files))"
    proof (cases "system_delete sys' = system_delete sys")
      case True
      from retained[unfolded link_delete_retained_def, rule_format, of run rewrite_map new_data key update retained_files blobs]
        True pos' entry
      show ?thesis by simp
    next
      case False
      from system_step_delete_move[OF step False] pos'
      obtain event shared' where dstep: "delete_step
                                             (system_delete sys)
                                             (delete_view (system_common sys))
                                             event
                                             (system_delete sys')
                                             shared'" by auto
      from delete_step_to_await_map[OF dstep pos']
      have position: "system_delete sys = Some (Rewrite_shards run rewrite_map)" .
      from guarantee have "delete_guarantee (system_delete sys) (delete_view (system_common sys))"
        by (simp add: system_guarantee_def)
      from delete_guarantee_position[OF this position] entry
      have progress: "shard_progress_ok
                          (delete_view (system_common sys))
                          run
                          key
                          (Shard_rewritten update retained_files blobs)"
        by (simp only: delete_position_ok.simps)
      from progress_retained[OF progress]
      have p1: "\<forall>listing. generation_entries
                              (system_store (system_common sys))
                              key
                              (delete_done_shard_generations (run_old run) key)
                          =
                           Some listing
                   \<longrightarrow> retained_files \<subseteq>\<^sub>m listing"
        and p2: "\<forall>uuid. update = Updated_shard_generation uuid
              \<longrightarrow> (\<forall>listing. generation_entries
                               (system_store (system_common sys))
                               key
                               (Shard_generation uuid)
                           =
                            Some listing
                        \<longrightarrow> listing = retained_files)"
        by (simp_all add: delete_view_def)
      from chosen position have "data_generations_used (used_generations sys) (run_old run)"
        and rw: "rewrites_used (used_generations sys) rewrite_map"
        by (simp_all add: link_generations_chosen_def delete_generations_used_def)
      then have old_used: "delete_done_shard_generations (run_old run) key \<in> used_generations sys"
        by (cases key) (auto simp: data_generations_used_def delete_done_shard_generations_def
            used_generations_def split: option.splits)
      from rw entry have new_used: "\<forall>uuid. update = Updated_shard_generation uuid
                                      \<longrightarrow> Shard_generation uuid \<in> used_generations sys"
        unfolding rewrites_used_def by blast
      from old_used p1 p2 new_used show ?thesis by blast
    qed
    from facts have old_used: "delete_done_shard_generations (run_old run) key \<in> used_generations sys"
      and p1: "\<forall>listing. generation_entries
                             (system_store (system_common sys))
                             key
                             (delete_done_shard_generations (run_old run) key)
                         =
                          Some listing
                       \<longrightarrow> retained_files \<subseteq>\<^sub>m listing"
      and p2: "\<forall>uuid. update = Updated_shard_generation uuid
               \<longrightarrow> Shard_generation uuid \<in> used_generations sys
                 \<and> (\<forall>listing. generation_entries
                                  (system_store (system_common sys))
                                  key
                                  (Shard_generation uuid)
                              =
                               Some listing
                                \<longrightarrow> listing = retained_files)" by blast+
    note stays_old = used_generation_stays[OF guarantee step old_used, of key]
    show ?thesis
    proof (intro conjI allI impI)
      from old_used grow show "delete_done_shard_generations (run_old run) key \<in> used_generations sys'" by blast
    next
      fix listing
      assume "generation_entries
                  (system_store (system_common sys'))
                  key
                  (delete_done_shard_generations (run_old run) key)
              =
               Some listing"
      with stays_old have "generation_entries
                               (system_store (system_common sys))
                               key
                               (delete_done_shard_generations (run_old run) key)
                           =
                            Some listing"
        by (simp add: generation_stays_def)
      with p1 show "retained_files \<subseteq>\<^sub>m listing" by blast
    next
      fix uuid
      assume update: "update = Updated_shard_generation uuid"
      from p2 update have new_used: "Shard_generation uuid \<in> used_generations sys" by blast
      with grow show "Shard_generation uuid \<in> used_generations sys'" by blast
    next
      fix uuid listing
      assume update: "update = Updated_shard_generation uuid"
        and listed: "generation_entries
                         (system_store (system_common sys'))
                         key
                         (Shard_generation uuid)
                     =
                      Some listing"
      from p2 update have new_used: "Shard_generation uuid \<in> used_generations sys"
        and content: "\<forall>listing. generation_entries
                                    (system_store (system_common sys))
                                    key
                                    (Shard_generation uuid)
                                =
                                 Some listing \<longrightarrow> listing = retained_files" by blast+
      note stays_new = used_generation_stays[OF guarantee step new_used, of key]
      from listed stays_new have "generation_entries
                                      (system_store (system_common sys))
                                      key
                                      (Shard_generation uuid)
                                  =
                                   Some listing" by (simp add: generation_stays_def)
      with content show "listing = retained_files" by blast
    qed
  qed
qed

lemma copy_moves_only_by_failed_finalize:
  assumes step: "system_step participants sys sys'"
    and quiet: "root_resolving_operation (root_operation (system_root sys))"
  shows "repository_shard_generations (system_sip sys') = repository_shard_generations (system_sip sys)
         \<or> (\<exists>snapshot_id sip_after.
               sip_step
                   (system_sip sys)
                   (Some (Receive_finalize_response (Finalize_failed snapshot_id)))
                   sip_after
               \<and> system_sip sys' = sip_after)
         \<or> restarted sys sys'"
  using step
proof (cases rule: system_step.cases)
  case (sip_alone event sip_after)
  from sip_local_event_cases[OF sip_alone(3)] have nf: "\<forall>snapshot_id reported.
              event \<noteq> Some (Receive_finalize_response (Finalize_done snapshot_id reported))"
    and nd: "\<forall>reported shards. event \<noteq> Some (Receive_delete_published reported shards)"
    and nc: "\<forall>reported. event = Some (Cleanup_done reported) \<longrightarrow> reported = safe_generation (system_sip sys)"
    by simp_all
  from sip_step_copy_stays[OF sip_alone(2) nf nd conjunct1[OF sip_local_event_no_failure[OF sip_alone(3)]]] sip_step_safe_stays[OF sip_alone(2) nf nd nc sip_local_event_no_resolution[OF sip_alone(3)]] sip_alone(8)
  show ?thesis by simp
next
  case (shard_result result shard_after shared_after sip_after)
  from sip_step_copy_stays[OF shard_result(3)] sip_step_safe_stays[OF shard_result(3)] shard_result(4)
  show ?thesis by simp
next
  case (root_publish_finalize new_generation root_after shared_after snapshot_id expected existing new_data
      finalize_after sip_after)
  from root_published_commit[OF root_publish_finalize(2)] quiet
  show ?thesis by (auto simp: root_quiet_operation_def root_resolving_operation_def)
next
  case (finalize_request request sip_after finalize_after)
  obtain snapshot_id expected request_results where
    request: "request = Finalize_start snapshot_id expected request_results" by (cases request)
  from sip_step_copy_stays[OF finalize_request(2)[unfolded request]]
    sip_step_safe_stays[OF finalize_request(2)[unfolded request]] finalize_request(4)
  show ?thesis by simp
next
  case (delete_request request sip_after delete_after)
  obtain targets expected where request: "request = Delete_start targets expected" by (cases request)
  from sip_step_copy_stays[OF delete_request(2)[unfolded request]]
    sip_step_safe_stays[OF delete_request(2)[unfolded request]] delete_request(4)
  show ?thesis by simp
next
  case (root_publish_delete publish_generation root_after shared_after publish_run publish_rewrite publish_data
      delete_after publish_sip)
  from root_published_commit[OF root_publish_delete(2)] quiet
  show ?thesis by (auto simp: root_quiet_operation_def root_resolving_operation_def)
next
  case (delete_report reported_generation reported_shards delete_after sip_after)
  from sip_step_copy_stays[OF delete_report(3)] sip_step_safe_stays[OF delete_report(3)] delete_report(4)
  show ?thesis by simp
next
  case (restore_marker marker restore_after sip_after)
  from sip_step_copy_stays[OF restore_marker(3)] sip_step_safe_stays[OF restore_marker(3)]
    restore_marker(5)
  show ?thesis by simp
next
  case (finalize_write_failed snapshot_id finalize_after shared_after sip_after)
  with finalize_write_failed show ?thesis by (intro disjI2 disjI1 exI[of _ snapshot_id] exI[of _ sip_after]) auto
next
  case (root_fail_answer_finalize root_after snapshot_j expected_j existing_j new_j finalize_after sip_after)
  from root_fail_answer_finalize show ?thesis
    by (intro disjI2 disjI1 exI[of _ snapshot_j] exI[of _ sip_after]) auto
next
  case (delete_write_failed key delete_after shared_after sip_after)
  from sip_step_copy_stays[OF delete_write_failed(3)] sip_step_safe_stays[OF delete_write_failed(3)] delete_write_failed(4)
  show ?thesis by simp
next
  case (root_fail_answer_delete root_after run rewrite_map new_data delete_after sip_after)
  from sip_step_copy_stays[OF root_fail_answer_delete(5)] sip_step_safe_stays[OF root_fail_answer_delete(5)] root_fail_answer_delete(6)
  show ?thesis by simp
next
  case (root_resolve_adopt candidate repository_data root_after shared_after sip_after)
  from sip_step_root_resolved[OF root_resolve_adopt(3)] root_resolve_adopt(4)
  show ?thesis by simp
qed (auto split: if_splits simp: restarted_def)

lemma shard_held_chosen:
  assumes guarantee: "system_guarantee sys" and held_ok: "link_held_ok sys"
    and held: "shard_held (system_sip sys) key shard_gen" and gen: "shard_gen = Shard_generation uuid"
  shows "uuid \<in> chosen_uuids (system_common sys)"
proof -
  from shard_held_present[OF held_ok held] gen
  have "system_store (system_common sys) (Shard_generation_blob (fst key) (snd key) uuid) \<noteq> None"
    by (auto simp: generation_entries_def split: option.splits blob_content.splits)
  from system_guarantee_uuids_used[OF guarantee this]
  show ?thesis by simp
qed

lemma delete_step_rewrite_origin:
  assumes "delete_step local shared event local' shared'"
    and "local' = Some (Rewrite_shards run rewrite_map')
         \<or> (\<exists>new_data. local' = Some (Delete_Snapshots_Contract.Await_publication
                                          run
                                          rewrite_map'
                                          new_data))"
    and "rewrite_map' key = Some (Shard_rewritten (Updated_shard_generation uuid) retained blobs)"
  shows "(\<exists>rewrite_map. (local = Some (Rewrite_shards run rewrite_map)
                         \<or> (\<exists>new_data. local = Some (Delete_Snapshots_Contract.Await_publication
                                                         run
                                                         rewrite_map
                                                         new_data)))
                        \<and> rewrite_map key = Some (Shard_rewritten
                                                      (Updated_shard_generation uuid)
                                                      retained
                                                      blobs))
         \<or> uuid \<notin> chosen_uuids shared"
  using assms
  unfolding delete_step_def delete_list_root_blobs_def delete_read_old_data_def
    delete_list_index_containers_def delete_list_shard_def delete_read_shard_generation_def
    delete_write_shard_generation_def delete_start_def delete_send_write_index_gen_def
    delete_receive_published_def delete_report_done_def delete_emit_removal_list_def
  apply (elim disjE exE conjE)
  apply (simp_all add: initial_rewrites_def split: if_splits)
  subgoal premises p
    using arg_cong[where f = "\<lambda>m. m key", OF conjunct2[OF p(2)]] p(1) by (simp split: if_splits)
  subgoal premises p for keya rewrite_map names repository_store'
    using arg_cong[where f = "\<lambda>m. m key", OF p(2)] p(1) by (cases "key = keya") simp_all
  subgoal premises p for keya rewrite_map names entries repository_store'
    using arg_cong[where f = "\<lambda>m. m key", OF p(2)] p(1)
    by (cases "key = keya") (simp_all add: Let_def split: if_splits)
  subgoal premises p for keya rewrite_map names entries new_uuid repository_store'
  proof (cases "key = keya")
    case True
    from arg_cong[where f = "\<lambda>m. m key", OF p(2)] p(1) True have "uuid = new_uuid" by simp
    with p(6) show ?thesis by simp
  next
    case False
    from arg_cong[where f = "\<lambda>m. m key", OF p(2)] p(1) False show ?thesis by simp
  qed
  done

lemma delete_rewrite_used:
  assumes chosen: "link_generations_chosen sys" and retained: "link_delete_retained sys"
    and pos: "system_delete sys = Some (Rewrite_shards run rewrite_map)
              \<or> (\<exists>new_data. system_delete sys
                             = Some (Delete_Snapshots_Contract.Await_publication
                                         run
                                         rewrite_map
                                         new_data))"
    and entry: "rewrite_map key = Some (Shard_rewritten
                                            (Updated_shard_generation uuid)
                                            retained_files
                                            blobs)"
  shows "Shard_generation uuid \<in> used_generations sys"
  using pos
proof
  assume position: "system_delete sys = Some (Rewrite_shards run rewrite_map)"
  from chosen position have "rewrites_used (used_generations sys) rewrite_map"
    by (simp add: link_generations_chosen_def delete_generations_used_def)
  with entry show ?thesis unfolding rewrites_used_def by blast
next
  assume "\<exists>new_data. system_delete sys = Some (Delete_Snapshots_Contract.Await_publication
                                                   run
                                                   rewrite_map
                                                   new_data)"
  then obtain new_data where position: "system_delete sys
       = Some (Delete_Snapshots_Contract.Await_publication run rewrite_map new_data)" by blast
  from retained[unfolded link_delete_retained_def, rule_format, OF position entry] entry
  show ?thesis by blast
qed

end
