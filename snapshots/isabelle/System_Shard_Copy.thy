theory System_Shard_Copy
  imports System_Data_Wellformed
begin

section \<open>The master's copy of the shard generations is the data's at the safe generation\<close>

text \<open>
  The master keeps its own copy of the shard generations of the repository
  (@{const repository_shard_generations}). The links of this theory say that it is the shard
  generations of the repository data at the safe generation. A finalize builds the data it
  publishes from the shard results of the entry it started from, and the master's report of the
  finalize sets the copy from the same entry, so the two agree once the entry is unchanged between
  them. A delete reports the shard generations of the data it published.
\<close>

subsection \<open>Facts about the store and the removals\<close>

lemma intact_snapshot_blob_absent:
  assumes "intact repository_store root_generation"
    and "repository_data_at repository_store root_generation = Some repository_data"
    and "repository_store (Snapshot_info_blob snapshot_id) = None"
  shows "snapshot_id \<notin> snapshots repository_data"
proof
  assume member: "snapshot_id \<in> snapshots repository_data"
  from assms(1,2) have sub: "reachable_blobs repository_store repository_data \<subseteq> present_blobs repository_store"
    by (auto simp: intact_def)
  have "Snapshot_info_blob snapshot_id \<in> reachable_blobs repository_store repository_data"
    using member
    by (auto simp: reachable_blobs_def blob_closure_def referenced_blobs_def snapshot_references_def)
  with sub assms(3) show False by (auto simp: present_blobs_def)
qed

text \<open>A blob that a step removes from the store is named by a record of the removal tails.\<close>

lemma system_step_removed_in_record:
  assumes "system_guarantee sys" and "system_step participants sys sys'"
    and "system_store (system_common sys) blob_name \<noteq> None"
    and "system_store (system_common sys') blob_name = None"
  shows "\<exists>record \<in> ran (removal_records (system_removal sys)). blob_name \<in> removal_record_blobs record"
proof -
  from system_step_store(1)[OF assms(1,2)] assms(3,4)
  have removal: "Removal_component \<in> participants"
    by auto
  from assms(2) removal show ?thesis
  proof (cases rule: system_step.cases)
    case (removal_alone removal_after shared_after)
    from removal_alone have step: "system_removal.removal_step
                                       (system_removal sys)
                                       (removal_shared_of sys)
                                       None
                                       removal_after
                                       shared_after"
      and common: "system_common sys' = removal_inject shared_after (system_common sys)"
      by auto
    from assms(1) have guarantee: "system_removal.removal_guarantee (system_removal sys) (removal_shared_of sys)"
      by (simp add: system_guarantee_def)
    from step show ?thesis
    proof (cases rule: system_removal.removal_step_cases)
      case (create blobs containers)
      then show ?thesis by simp
    next
      case (remove key removed)
      from remove(2) obtain entry where has_entry: "removal_records (system_removal sys) key = Some entry"
        and member: "removed \<in> removal_blobs_left entry"
        and shared': "shared_after = (removal_shared_of sys)\<lparr>removal_store := (removal_store (removal_shared_of sys))(removed := None)\<rparr>"
        by (rule system_removal.removal_remove_blob_effect)
      from assms(3,4) common shared' have "blob_name = removed"
        by (auto simp: removal_inject_def removal_shared_of_def split: if_splits)
      with has_entry member show ?thesis
        by (auto simp: removal_record_blobs_def ran_def intro!: exI[of _ entry])
    next
      case (list_container key container)
      with assms(3,4) common show ?thesis
        by (auto simp: system_removal.removal_list_container_def removal_inject_def removal_shared_of_def
            list_blobs_by_prefix_def)
    next
      case (abandon key blobs containers)
      from system_removal.removal_abandon_effect[OF abandon(2)]
      obtain entry removed
        where has_entry: "removal_records (system_removal sys) key = Some entry"
        and blobs: "blobs \<subseteq> removal_blobs_left entry"
        and removed: "removed \<subseteq> blobs"
        and shared': "shared_after = (removal_shared_of sys)
                        \<lparr>removal_store := delete_blobs_effect removed (removal_store (removal_shared_of sys))\<rparr>"
        by blast
      from assms(3,4) common shared' have "blob_name \<in> removed"
        by (auto simp: removal_inject_def removal_shared_of_def delete_blobs_effect_def split: if_splits)
      with has_entry blobs removed show ?thesis
        by (auto simp: removal_record_blobs_def ran_def intro!: exI[of _ entry])
    next
      case (finish key)
      with assms(3,4) common show ?thesis
        by (auto simp: system_removal.removal_finish_record_def removal_inject_def removal_shared_of_def)
    qed
  qed (use assms(3,4) in auto)
qed

text \<open>
  The root blob of the safe generation, or any above it, is never removed: the removals only name
  root blobs below the safe generation.
\<close>

lemma system_step_root_present:
  assumes "system_guarantee sys" and "live_root_blobs sys" and "system_step participants sys sys'"
    and "system_store (system_common sys) (Index_generation_blob root_generation) \<noteq> None"
    and "safe_generation (system_sip sys) \<le> root_generation"
  shows "system_store (system_common sys') (Index_generation_blob root_generation) \<noteq> None"
proof (rule ccontr)
  assume "\<not> system_store (system_common sys') (Index_generation_blob root_generation) \<noteq> None"
  then have none: "system_store (system_common sys') (Index_generation_blob root_generation) = None" by simp
  from system_step_removed_in_record[OF assms(1,3,4) none]
  obtain listed where
    listed: "listed \<in> ran (removal_records (system_removal sys))"
    and member: "Index_generation_blob root_generation \<in> removal_record_blobs listed" by blast
  from assms(2) listed member have "root_generation < safe_generation (system_sip sys)"
    by (auto simp: live_root_blobs_def)
  with assms(5) show False by simp
qed

subsection \<open>What a step of the master does to its copy\<close>

lemma sip_step_copy_stays:
  assumes "sip_step state event state'"
    and "\<forall>snapshot_id reported. event \<noteq> Some (Receive_finalize_response (Finalize_done snapshot_id reported))"
    and "\<forall>reported shards. event \<noteq> Some (Receive_delete_published reported shards)"
    and "\<forall>snapshot_id. event \<noteq> Some (Receive_finalize_response (Finalize_failed snapshot_id))"
  shows "repository_shard_generations state' = repository_shard_generations state"
  using assms by (cases rule: sip_step.cases) (auto simp: finish_delete_state_def fail_delete_state_def Let_def)

lemma sip_step_safe_stays:
  assumes "sip_step state event state'"
    and "\<forall>snapshot_id reported. event \<noteq> Some (Receive_finalize_response (Finalize_done snapshot_id reported))"
    and "\<forall>reported shards. event \<noteq> Some (Receive_delete_published reported shards)"
    and "\<forall>reported. event = Some (Cleanup_done reported) \<longrightarrow> reported = safe_generation state"
    and "\<forall>reported. event \<noteq> Some (Receive_root_resolved reported)"
  shows "safe_generation state' = safe_generation state"
  using sip_step_safe_cases[OF assms(1)]
proof (elim disjE)
  assume "safe_generation state' = safe_generation state"
  then show ?thesis .
next
  assume "\<exists>snapshot_id reported. event = Some (Receive_finalize_response (Finalize_done snapshot_id reported))
                                 \<and> safe_generation state' = reported"
  with assms(2) show ?thesis by blast
next
  assume "\<exists>reported shard_gens. event = Some (Receive_delete_published reported shard_gens)
                                \<and> safe_generation state' = reported"
  with assms(3) show ?thesis by blast
next
  assume "\<exists>reported. event = Some (Cleanup_done reported) \<and> safe_generation state' = reported"
  with assms(4) show ?thesis by blast
next
  assume "\<exists>reported. event = Some (Receive_root_resolved reported)
                     \<and> safe_generation state' = reported"
  with assms(5) show ?thesis by blast
qed

lemma sip_local_event_cases:
  assumes "sip_local_event state event"
  shows "(\<forall>snapshot_id reported.
            event \<noteq> Some (Receive_finalize_response (Finalize_done snapshot_id reported)))
         \<and> (\<forall>reported shards. event \<noteq> Some (Receive_delete_published reported shards))
         \<and> (\<forall>reported. event = Some (Cleanup_done reported) \<longrightarrow> reported = safe_generation state)"
proof (cases event)
  case None
  then show ?thesis by simp
next
  case (Some sip_event)
  with assms show ?thesis by (cases sip_event) (auto simp: sip_local_event_def)
qed

lemma sip_local_event_no_resolution:
  assumes "sip_local_event state event"
  shows "\<forall>reported. event \<noteq> Some (Receive_root_resolved reported)"
  using assms by (auto simp: sip_local_event_def)

lemma sip_step_finalize_done_copy:
  assumes "sip_step
               state
               (Some (Receive_finalize_response (Finalize_done snapshot_id reported)))
               state'"
  shows "\<exists>before entry after. entries state = before @ entry # after
                              \<and> snapshot entry = snapshot_id
                              \<and> completed entry
                              \<and> safe_generation state' = reported
                              \<and> write_task state' = Write_choosing
                              \<and> repository_shard_generations state' =
                                  (\<lambda>key. case shards entry key of
                                           Some (Shard_Snapshot_Status.Shard_success success) \<Rightarrow> success
                                         | _ \<Rightarrow> repository_shard_generations state key)"
  using assms by (cases rule: sip_step.cases) (auto simp: finalize_snapshot_state_def Let_def)

lemma sip_step_finalize_failed_copy:
  assumes "sip_step state (Some (Receive_finalize_response (Finalize_failed snapshot_id))) state'"
  shows "\<exists>before entry after. entries state = before @ entry # after
                              \<and> snapshot entry = snapshot_id
                              \<and> safe_generation state' = safe_generation state
                              \<and> repository_shard_generations state' =
                                  (\<lambda>key. case shards entry key of
                                           Some (Shard_Snapshot_Status.Shard_success success) \<Rightarrow> success
                                         | _ \<Rightarrow> repository_shard_generations state key)"
  using assms by (cases rule: sip_step.cases) (auto simp: finalize_snapshot_state_def Let_def)

lemma sip_step_delete_published_copy:
  assumes "sip_step state (Some (Receive_delete_published reported reported_shards)) state'"
  shows "repository_shard_generations state' = reported_shards
         \<and> write_task state' = Write_deleting reported
         \<and> safe_generation state' = reported"
  using assms by (cases rule: sip_step.cases) (auto simp: publish_delete_state_def Let_def)

lemma sip_step_send_finalize_completed:
  assumes "sip_step
               state
               (Some (Send_finalize_request (Finalize_start snapshot_id expected request_results)))
               state'"
  shows "entries state' = entries state
         \<and> (\<exists>entry \<in> set (entries state). snapshot entry = snapshot_id
                                          \<and> completed entry
                                          \<and> request_results = entry_shard_results entry)"
  using assms by (cases rule: sip_step.cases) auto

text \<open>
  A step changes the master's copy or its safe generation only by the report of the finalize or of
  the delete, which leave the shared state as it was.
\<close>

lemma delete_step_published_data:
  assumes "delete_step
               local
               shared
               (Some (Delete_published (Published reported) preserved))
               local'
               shared'"
  shows "\<exists>run rewrite_map new_data.
           local = Some (Delete_Snapshots_Contract.Await_publication run rewrite_map new_data)
           \<and> empty_repo_gen < reported
           \<and> delete_store shared (Index_generation_blob reported) = Some (Repository_data_blob new_data)"
  using assms
  unfolding delete_step_def delete_list_root_blobs_def delete_read_old_data_def
    delete_list_index_containers_def delete_list_shard_def delete_read_shard_generation_def
    delete_write_shard_generation_def delete_start_def delete_send_write_index_gen_def
    delete_receive_published_def delete_report_done_def delete_emit_removal_list_def
  by (elim disjE exE conjE) auto

text \<open>What the restart does to the copy, the safe generation, the store and the handed-over generations.\<close>

lemma restarted_effects:
  assumes "restarted sys sys'"
  shows "safe_generation (system_sip sys') = safe_generation (system_sip sys)"
    and "system_store (system_common sys') = system_store (system_common sys)"
    and "system_handed sys' = system_handed sys \<union> restart_handed (system_sip sys)"
    and "repository_shard_generations (system_sip sys') = restart_copy (system_sip sys)"
    and "entries (system_sip sys') = []"
  using assms by (simp_all add: restarted_def)

lemma system_step_copy_cases:
  assumes "system_step participants sys sys'"
  shows "(repository_shard_generations (system_sip sys') = repository_shard_generations (system_sip sys)
          \<and> safe_generation (system_sip sys') = safe_generation (system_sip sys))
         \<or> (\<exists>snapshot_id reported expected existing new_data finalize_after sip_after.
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
               \<and> system_sip sys' = sip_after)
         \<or> (\<exists>reported run rewrite_map new_data sip_after.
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
               \<and> system_sip sys' = sip_after)
         \<or> (\<exists>snapshot_id sip_after.
               sip_step
                   (system_sip sys)
                   (Some (Receive_finalize_response (Finalize_failed snapshot_id)))
                   sip_after
               \<and> (\<exists>position. system_finalize sys = Some position
                             \<and> \<not> finalize_position_emitting position)
               \<and> system_sip sys' = sip_after
               \<and> system_handed sys' = system_handed sys \<union> failed_finalize_handed (system_sip sys) snapshot_id)
         \<or> (\<exists>candidate repository_data root_after shared_after sip_after.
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
               \<and> system_handed sys' = system_handed sys \<union> adopted_handed (system_sip sys) repository_data)
         \<or> restarted sys sys'"
  using assms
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
  have "root_store shared_after = system_store (system_common sys)"
    using root_answered_keeps_store[OF root_publish_finalize(2)] by (simp add: root_view_def)
  with root_publish_finalize root_published_not_failing[OF root_publish_finalize(2)]
  show ?thesis
    by (intro disjI2 disjI1 exI[of _ snapshot_id] exI[of _ new_generation] exI[of _ expected] exI[of _ existing]
        exI[of _ new_data] exI[of _ finalize_after] exI[of _ sip_after]) (auto simp: root_inject_def)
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
  from delete_step_published_data[OF root_publish_delete(4)] root_publish_delete(3)
  have blob: "delete_store (delete_view (system_common sys)) (Index_generation_blob publish_generation)
                = Some (Repository_data_blob publish_data)"
    and above: "empty_repo_gen < publish_generation" by auto
  have "root_store shared_after = system_store (system_common sys)"
    using root_answered_keeps_store[OF root_publish_delete(2)] by (simp add: root_view_def)
  with root_publish_delete blob above root_published_not_failing[OF root_publish_delete(2)]
  show ?thesis
    by (intro disjI2 disjI2 disjI1 exI[of _ publish_generation] exI[of _ publish_run] exI[of _ publish_rewrite]
        exI[of _ publish_data] exI[of _ publish_sip]) (auto simp: root_inject_def delete_view_def)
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
  from finalizer_fault_step_failure_writing[OF finalize_write_failed(2)]
  obtain results expected existing metas outstanding where
    "system_finalize sys = Some (Write_snapshot_metadata
                                     snapshot_id
                                     results
                                     expected
                                     existing
                                     metas
                                     outstanding)"
    by blast
  with finalize_write_failed show ?thesis
    by (intro disjI2 disjI2 disjI2 disjI1 exI[of _ snapshot_id] exI[of _ sip_after]) auto
next
  case (root_fail_answer_finalize root_after snapshot_j expected_j existing_j new_j finalize_after sip_after)
  from root_fail_answer_finalize show ?thesis
    by (intro disjI2 disjI2 disjI2 disjI1 exI[of _ snapshot_j] exI[of _ sip_after]) auto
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
  have "root_store shared_after = system_store (system_common sys)"
    using root_adopt_step_store[OF root_fault_step_adopt[OF root_resolve_adopt(2)]] by (simp add: root_view_def)
  with root_resolve_adopt show ?thesis
    by (intro disjI2 disjI2 disjI2 disjI2 disjI1 exI[of _ candidate] exI[of _ repository_data]
        exI[of _ root_after] exI[of _ shared_after] exI[of _ sip_after]) (auto simp: root_inject_def)
next
  case full_cluster_restart
  then show ?thesis by (simp add: restarted_def)
qed auto

lemma system_step_handed_grows:
  assumes "system_step participants sys sys'"
  shows "system_handed sys \<subseteq> system_handed sys'"
  using assms by (cases rule: system_step.cases) auto

text \<open>The same, for a step that is not a restart.\<close>

lemma system_step_copy_cases_other:
  assumes "system_step participants sys sys'" and "\<not> restarted sys sys'"
  shows "(repository_shard_generations (system_sip sys') = repository_shard_generations (system_sip sys)
          \<and> safe_generation (system_sip sys') = safe_generation (system_sip sys))
         \<or> (\<exists>snapshot_id reported expected existing new_data finalize_after sip_after.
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
               \<and> system_sip sys' = sip_after)
         \<or> (\<exists>reported run rewrite_map new_data sip_after.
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
               \<and> system_sip sys' = sip_after)
         \<or> (\<exists>snapshot_id sip_after.
               sip_step
                   (system_sip sys)
                   (Some (Receive_finalize_response (Finalize_failed snapshot_id)))
                   sip_after
               \<and> (\<exists>position. system_finalize sys = Some position
                             \<and> \<not> finalize_position_emitting position)
               \<and> system_sip sys' = sip_after
               \<and> system_handed sys' = system_handed sys \<union> failed_finalize_handed (system_sip sys) snapshot_id)
         \<or> (\<exists>candidate repository_data root_after shared_after sip_after.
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
               \<and> system_handed sys' = system_handed sys \<union> adopted_handed (system_sip sys) repository_data)"
  using system_step_copy_cases[OF assms(1)] assms(2) by blast

subsection \<open>The shard generations of the data a finalize builds\<close>

text \<open>
  The finalize in flight has the snapshot's entry. While it holds the results (reading the existing
  data and writing the metadata) the entry is completed and its successful generations are the
  results. The data it builds at the end of the metadata writes has, for each shard, the generation
  of the entry where the entry has a success and the master's copy elsewhere (the existing data's
  generation, which is the master's copy).
\<close>

definition link_finalize_results :: "system \<Rightarrow> bool"
  where "link_finalize_results sys =
    (\<forall>position snapshot_id results. system_finalize sys = Some position
       \<longrightarrow> finalize_position_results position = Some (snapshot_id, results)
       \<longrightarrow> (\<exists>entry \<in> set (entries (system_sip sys)).
              snapshot entry = snapshot_id \<and> completed entry \<and> entry_shard_results entry = results))"

definition finalize_data_from_entry ::
  "sip_state \<Rightarrow> snapshot_id \<Rightarrow> repository_data \<Rightarrow> repository_data \<Rightarrow> bool"
  where "finalize_data_from_entry state snapshot_id existing new_data =
    (\<exists>entry \<in> set (entries state).
       snapshot entry = snapshot_id
       \<and> completed entry
       \<and> (\<forall>key. delete_done_shard_generations new_data key =
              (case shards entry key of
                 Some (Shard_Snapshot_Status.Shard_success success) \<Rightarrow> success
               | _ \<Rightarrow> delete_done_shard_generations existing key))
       \<and> (snapshot_id \<in> snapshots existing \<longrightarrow> results_listed existing (entry_shard_results entry))
       \<and> (\<exists>metas. new_data
                  = finalize_add_snapshot snapshot_id (entry_shard_results entry) metas existing))"

lemma results_listed_delete_done:
  "results_listed existing results =
     (\<forall>key shard_gen. results key = Some shard_gen
        \<longrightarrow> delete_done_shard_generations existing key = shard_gen)"
  by (simp add: results_listed_def delete_done_shard_generations_def)

text \<open>
  The listing of a shard shard_gen blob, as the shard_gen the master holds names it: the empty
  map for a shard with no shard_gen yet, else the content of the blob (none if the blob is absent).
\<close>

definition generation_entries ::
  "repository_blob_store \<Rightarrow> index_id \<times> shard_id \<Rightarrow> shard_generation \<Rightarrow> shard_snapshot_files option"
  where "generation_entries store key shard_gen =
    (case shard_gen of
       New_shard_generation \<Rightarrow> Some Map.empty
     | Shard_generation uuid \<Rightarrow>
         (case store (Shard_generation_blob (fst key) (snd key) uuid) of
            Some (Shard_generation_content listing) \<Rightarrow> Some listing
          | _ \<Rightarrow> None))"

text \<open>
  The shard_gen blob @{text later} lists everything the shard_gen blob @{text earlier} lists, each
  entry unchanged: the later shard snapshot was built on the history of the earlier one.
\<close>

definition generation_extends ::
  "repository_blob_store \<Rightarrow> index_id \<times> shard_id \<Rightarrow> shard_generation \<Rightarrow> shard_generation \<Rightarrow> bool"
  where "generation_extends store key earlier later =
    (\<forall>listing_earlier listing_later.
       generation_entries store key earlier = Some listing_earlier
       \<longrightarrow> generation_entries store key later = Some listing_later
       \<longrightarrow> listing_earlier \<subseteq>\<^sub>m listing_later)"

definition generation_stays ::
  "repository_blob_store \<Rightarrow> repository_blob_store \<Rightarrow> index_id \<times> shard_id \<Rightarrow> shard_generation \<Rightarrow> bool"
  where "generation_stays store store' key shard_gen =
    (\<forall>listing. generation_entries store' key shard_gen = Some listing
       \<longrightarrow> generation_entries store key shard_gen = Some listing)"

text \<open>
  The existing data that a finalize read is the data at the safe generation, so the master's copy of
  the shard generations is its generation or a handed-over one.
\<close>

definition finalize_copy_agrees :: "system \<Rightarrow> repository_data \<Rightarrow> bool"
  where "finalize_copy_agrees sys existing =
    (\<forall>index shard. repository_shard_generations (system_sip sys) (index, shard)
        = delete_done_shard_generations existing (index, shard)
                   \<or> ((index, shard), repository_shard_generations (system_sip sys) (index, shard))
                       \<in> system_handed sys)"

definition link_finalize_data :: "system \<Rightarrow> bool"
  where "link_finalize_data sys =
    ((\<forall>snapshot_id results expected existing metas outstanding.
        system_finalize sys = Some (Write_snapshot_metadata
                                        snapshot_id
                                        results
                                        expected
                                        existing
                                        metas
                                        outstanding)
        \<longrightarrow> snapshot_id \<in> snapshots existing \<longrightarrow> results_listed existing results)
     \<and> (\<forall>snapshot_id expected existing new_data.
          system_finalize sys = Some (Finalizer_Contract.Await_publication
                                          snapshot_id
                                          expected
                                          existing
                                          new_data)
          \<longrightarrow> finalize_data_from_entry (system_sip sys) snapshot_id existing new_data
            \<and> finalize_copy_agrees sys existing))"

definition link_shard_copy :: "system \<Rightarrow> bool"
  where "link_shard_copy sys =
    (\<exists>repository_data.
       repository_data_at (system_store (system_common sys)) (safe_generation (system_sip sys))
         = Some repository_data
       \<and> (\<forall>index shard. repository_shard_generations (system_sip sys) (index, shard)
              = delete_done_shard_generations repository_data (index, shard)
                        \<or> ((index, shard), repository_shard_generations (system_sip sys) (index, shard))
                            \<in> system_handed sys))"

lemma link_finalize_results_initial:
  assumes "system_initial sys"
  shows "link_finalize_results sys"
  using assms by (simp add: link_finalize_results_def system_initial_def finalizer_initial_def)

lemma link_finalize_data_initial:
  assumes "system_initial sys"
  shows "link_finalize_data sys"
  using assms by (simp add: link_finalize_data_def system_initial_def finalizer_initial_def)

lemma link_shard_copy_initial:
  assumes "system_initial sys"
  shows "link_shard_copy sys"
  using assms
  by (simp add: link_shard_copy_def system_initial_def sip_initial_def initial_sip_state_def
      repository_data_at_def delete_done_shard_generations_def empty_repository_data_def)

lemma finalize_copy_agrees_frame:
  assumes "repository_shard_generations (system_sip sys') = repository_shard_generations (system_sip sys)"
    and "system_handed sys \<subseteq> system_handed sys'"
    and "finalize_copy_agrees sys existing"
  shows "finalize_copy_agrees sys' existing"
  using assms(3) subsetD[OF assms(2)] unfolding finalize_copy_agrees_def assms(1) by metis

lemma link_finalize_frame:
  assumes "system_sip sys' = system_sip sys" and "system_finalize sys' = system_finalize sys"
    and "system_handed sys \<subseteq> system_handed sys'"
    and "link_finalize_results sys" and "link_finalize_data sys"
  shows "link_finalize_results sys' \<and> link_finalize_data sys'"
proof -
  have "link_finalize_results sys' = link_finalize_results sys"
    by (simp add: link_finalize_results_def assms(1,2))
  moreover have "link_finalize_data sys'"
    using assms(5) finalize_copy_agrees_frame[OF arg_cong[OF assms(1)] assms(3)]
    unfolding link_finalize_data_def assms(1,2) by blast
  ultimately show ?thesis using assms(4) by simp
qed

lemma link_finalize_data_write:
  assumes "link_finalize_data sys"
    and "system_finalize sys = Some (Write_snapshot_metadata
                                         snapshot_id
                                         results
                                         expected
                                         existing
                                         metas
                                         outstanding)"
  shows "snapshot_id \<in> snapshots existing \<longrightarrow> results_listed existing results"
  using assms unfolding link_finalize_data_def by blast

lemma link_finalize_data_await:
  assumes "link_finalize_data sys"
    and "system_finalize sys = Some (Finalizer_Contract.Await_publication
                                         snapshot_id
                                         expected
                                         existing
                                         new_data)"
  shows "finalize_data_from_entry (system_sip sys) snapshot_id existing new_data"
  using assms unfolding link_finalize_data_def by blast

lemma link_finalize_data_copy:
  assumes "link_finalize_data sys"
    and "system_finalize sys = Some (Finalizer_Contract.Await_publication
                                         snapshot_id
                                         expected
                                         existing
                                         new_data)"
  shows "finalize_copy_agrees sys existing"
  using assms unfolding link_finalize_data_def by blast

lemma finalize_read_existing_listed:
  assumes "finalize_read_existing_data local shared local' shared'"
    and "local = Some (Read_existing_data snapshot_id results expected)"
  shows "\<exists>existing metas outstanding.
           local' = Some (Write_snapshot_metadata
                              snapshot_id
                              results
                              expected
                              existing
                              metas
                              outstanding)
           \<and> (snapshot_id \<in> snapshots existing \<longrightarrow> results_listed existing results)"
proof -
  from assms(1) obtain snapshot0 results0 expected0 existing metas repository_store' where
    pos: "local = Some (Read_existing_data snapshot0 results0 expected0)"
    and listed: "snapshot0 \<in> snapshots existing \<longrightarrow> results_listed existing results0"
    and local': "local' = Some (Write_snapshot_metadata
                                    snapshot0
                                    results0
                                    expected0
                                    existing
                                    metas
                                    (new_metadata_blobs snapshot0 existing metas))"
    unfolding finalize_read_existing_data_def by blast
  from pos assms(2) have eqs: "snapshot0 = snapshot_id" "results0 = results" "expected0 = expected" by simp_all
  with local' listed show ?thesis by blast
qed

end
