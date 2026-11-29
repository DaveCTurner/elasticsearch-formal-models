theory System_Shard_Generation_Links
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
    and "\<forall>reported shards. event \<noteq> Some (Receive_delete_done reported shards)"
  shows "repository_shard_generations state' = repository_shard_generations state"
  using assms by (cases rule: sip_step.cases) auto

lemma sip_step_safe_stays:
  assumes "sip_step state event state'"
    and "\<forall>snapshot_id reported. event \<noteq> Some (Receive_finalize_response (Finalize_done snapshot_id reported))"
    and "\<forall>reported shards. event \<noteq> Some (Receive_delete_done reported shards)"
    and "\<forall>reported. event = Some (Cleanup_done reported) \<longrightarrow> reported = safe_generation state"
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
  assume "\<exists>reported shard_gens. event = Some (Receive_delete_done reported shard_gens)
                                \<and> safe_generation state' = reported"
  with assms(3) show ?thesis by blast
next
  assume "\<exists>reported. event = Some (Cleanup_done reported) \<and> safe_generation state' = reported"
  with assms(4) show ?thesis by blast
qed

lemma sip_local_event_cases:
  assumes "sip_local_event state event"
  shows "(\<forall>snapshot_id reported.
            event \<noteq> Some (Receive_finalize_response (Finalize_done snapshot_id reported)))
         \<and> (\<forall>reported shards. event \<noteq> Some (Receive_delete_done reported shards))
         \<and> (\<forall>reported. event = Some (Cleanup_done reported) \<longrightarrow> reported = safe_generation state)"
proof (cases event)
  case None
  then show ?thesis by simp
next
  case (Some sip_event)
  with assms show ?thesis by (cases sip_event) (auto simp: sip_local_event_def)
qed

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
                                           Some (Snapshots_In_Progress.Shard_success success) \<Rightarrow> success
                                         | _ \<Rightarrow> repository_shard_generations state key)"
  using assms by (cases rule: sip_step.cases) (auto simp: finalize_snapshot_state_def Let_def)

lemma sip_step_delete_done_copy:
  assumes "sip_step state (Some (Receive_delete_done reported reported_shards)) state'"
  shows "repository_shard_generations state' = reported_shards
         \<and> write_task state' = Write_choosing
         \<and> safe_generation state' = reported"
  using assms by (cases rule: sip_step.cases) (auto simp: finish_delete_state_def Let_def)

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

lemma delete_step_report_data:
  assumes "delete_step
               local
               shared
               (Some (Delete_reported (Delete_done reported reported_shards)))
               local'
               shared'"
  shows "\<exists>run rewrite_map new_data removals.
           local = Some (Report_deleted run rewrite_map new_data reported removals)
           \<and> reported_shards = delete_done_shard_generations new_data"
  using assms
  unfolding delete_step_def delete_list_root_blobs_def delete_read_old_data_def
    delete_list_index_containers_def delete_list_shard_def delete_read_shard_generation_def
    delete_write_shard_generation_def delete_start_def delete_send_write_index_gen_def
    delete_receive_published_def delete_report_done_def delete_emit_removal_list_def
  by (elim disjE exE conjE) auto

lemma finalizer_step_reported_done:
  assumes "finalizer_step local shared (Some (Finalize_reported response)) local' shared'"
  shows "\<exists>snapshot_id reported. response = Finalize_done snapshot_id reported"
  using assms unfolding finalizer_step_def by auto

text \<open>
  A step changes the master's copy or its safe generation only by the report of the finalize or of
  the delete, which leave the shared state as it was.
\<close>

lemma system_step_copy_cases:
  assumes "system_step participants sys sys'"
  shows "(repository_shard_generations (system_sip sys') = repository_shard_generations (system_sip sys)
          \<and> safe_generation (system_sip sys') = safe_generation (system_sip sys))
         \<or> (\<exists>snapshot_id reported finalize_after sip_after.
               sip_step
                   (system_sip sys)
                   (Some (Receive_finalize_response (Finalize_done snapshot_id reported)))
                   sip_after
               \<and> finalizer_step
                     (system_finalize sys)
                     (finalize_view (system_common sys))
                     (Some (Finalize_reported (Finalize_done snapshot_id reported)))
                     finalize_after
                     (finalize_view (system_common sys))
               \<and> system_common sys' = system_common sys
               \<and> system_sip sys' = sip_after)
         \<or> (\<exists>reported reported_shards delete_after sip_after.
               sip_step
                   (system_sip sys)
                   (Some (Receive_delete_done reported reported_shards))
                   sip_after
               \<and> delete_step
                     (system_delete sys)
                     (delete_view (system_common sys))
                     (Some (Delete_reported (Delete_done reported reported_shards)))
                     delete_after
                     (delete_view (system_common sys))
               \<and> system_common sys' = system_common sys
               \<and> system_sip sys' = sip_after)"
  using assms
proof (cases rule: system_step.cases)
  case (sip_alone event sip_after)
  from sip_local_event_cases[OF sip_alone(3)] have nf: "\<forall>snapshot_id reported.
              event \<noteq> Some (Receive_finalize_response (Finalize_done snapshot_id reported))"
    and nd: "\<forall>reported shards. event \<noteq> Some (Receive_delete_done reported shards)"
    and nc: "\<forall>reported. event = Some (Cleanup_done reported) \<longrightarrow> reported = safe_generation (system_sip sys)"
    by simp_all
  from sip_step_copy_stays[OF sip_alone(2) nf nd] sip_step_safe_stays[OF sip_alone(2) nf nd nc] sip_alone(6)
  show ?thesis by simp
next
  case (shard_result result shard_after shared_after sip_after)
  from sip_step_copy_stays[OF shard_result(3)] sip_step_safe_stays[OF shard_result(3)] shard_result(4)
  show ?thesis by simp
next
  case (finalize_request request sip_after finalize_after)
  obtain snapshot_id expected request_results where
    request: "request = Finalize_start snapshot_id expected request_results" by (cases request)
  from sip_step_copy_stays[OF finalize_request(2)[unfolded request]]
    sip_step_safe_stays[OF finalize_request(2)[unfolded request]] finalize_request(4)
  show ?thesis by simp
next
  case (finalize_report response finalize_after sip_after)
  obtain snapshot_id reported where "response = Finalize_done snapshot_id reported"
    using finalizer_step_reported_done[OF finalize_report(2)] by blast
  with finalize_report show ?thesis by auto
next
  case (delete_request request sip_after delete_after)
  obtain targets expected where request: "request = Delete_start targets expected" by (cases request)
  from sip_step_copy_stays[OF delete_request(2)[unfolded request]]
    sip_step_safe_stays[OF delete_request(2)[unfolded request]] delete_request(4)
  show ?thesis by simp
next
  case (delete_report reported_generation reported_shards delete_after sip_after)
  with delete_report show ?thesis by auto
next
  case (restore_marker marker restore_after sip_after)
  from sip_step_copy_stays[OF restore_marker(3)] sip_step_safe_stays[OF restore_marker(3)]
    restore_marker(5)
  show ?thesis by simp
qed auto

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

definition finalize_data_from_entry :: "sip_state \<Rightarrow> snapshot_id \<Rightarrow> repository_data \<Rightarrow> bool"
  where "finalize_data_from_entry state snapshot_id new_data =
    (\<exists>entry \<in> set (entries state).
       snapshot entry = snapshot_id
       \<and> completed entry
       \<and> (\<forall>key. delete_done_shard_generations new_data key =
              (case shards entry key of
                 Some (Snapshots_In_Progress.Shard_success success) \<Rightarrow> success
               | _ \<Rightarrow> repository_shard_generations state key)))"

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
        \<longrightarrow> snapshot_id \<notin> snapshots existing)
     \<and> (\<forall>snapshot_id expected existing new_data.
          system_finalize sys = Some (Finalizer_Contract.Await_publication
                                          snapshot_id
                                          expected
                                          existing
                                          new_data)
          \<longrightarrow> finalize_data_from_entry (system_sip sys) snapshot_id new_data)
     \<and> (\<forall>snapshot_id expected existing new_data published cleanup_list.
          system_finalize sys = Some (Report_finalized
                                          snapshot_id
                                          expected
                                          existing
                                          new_data
                                          published
                                          cleanup_list)
          \<longrightarrow> finalize_data_from_entry (system_sip sys) snapshot_id new_data))"

definition link_shard_copy :: "system \<Rightarrow> bool"
  where "link_shard_copy sys =
    (\<exists>repository_data.
       repository_data_at (system_store (system_common sys)) (safe_generation (system_sip sys))
         = Some repository_data
       \<and> (\<forall>index shard. repository_shard_generations (system_sip sys) (index, shard)
              = delete_done_shard_generations repository_data (index, shard)))"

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

lemma link_finalize_frame:
  assumes "system_sip sys' = system_sip sys" and "system_finalize sys' = system_finalize sys"
    and "link_finalize_results sys" and "link_finalize_data sys"
  shows "link_finalize_results sys' \<and> link_finalize_data sys'"
proof -
  have "link_finalize_results sys' = link_finalize_results sys"
    and "link_finalize_data sys' = link_finalize_data sys"
    by (simp_all add: link_finalize_results_def link_finalize_data_def assms(1,2))
  with assms(3,4) show ?thesis by simp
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
  shows "snapshot_id \<notin> snapshots existing"
  using assms unfolding link_finalize_data_def by blast

lemma link_finalize_data_await:
  assumes "link_finalize_data sys"
    and "system_finalize sys = Some (Finalizer_Contract.Await_publication
                                         snapshot_id
                                         expected
                                         existing
                                         new_data)"
  shows "finalize_data_from_entry (system_sip sys) snapshot_id new_data"
  using assms unfolding link_finalize_data_def by blast

lemma link_finalize_data_report:
  assumes "link_finalize_data sys"
    and "system_finalize sys = Some (Report_finalized
                                         snapshot_id
                                         expected
                                         existing
                                         new_data
                                         published
                                         cleanup_list)"
  shows "finalize_data_from_entry (system_sip sys) snapshot_id new_data"
  using assms unfolding link_finalize_data_def by blast

lemma finalize_read_existing_not_member:
  assumes "finalize_read_existing_data local shared local' shared'"
    and "local = Some (Read_existing_data snapshot_id results expected)"
    and "finalize_position_ok shared (Read_existing_data snapshot_id results expected)"
  shows "\<exists>existing metas outstanding.
           local' = Some (Write_snapshot_metadata
                              snapshot_id
                              results
                              expected
                              existing
                              metas
                              outstanding)
           \<and> snapshot_id \<notin> snapshots existing"
proof -
  from assms(1) obtain snapshot0 results0 expected0 existing metas repository_store' where
    pos: "local = Some (Read_existing_data snapshot0 results0 expected0)"
    and gen: "(if expected0 = empty_repo_gen
                then existing = empty_repository_data \<and> repository_store' = finalize_store shared
                else (Blob_content (Repository_data_blob existing), repository_store')
                       \<in> read_blob (Index_generation_blob expected0) (finalize_store shared))"
    and local': "local' = Some (Write_snapshot_metadata
                                    snapshot0
                                    results0
                                    expected0
                                    existing
                                    metas
                                    (new_metadata_blobs snapshot0 existing metas))"
    unfolding finalize_read_existing_data_def by blast
  from pos assms(2) have eqs: "snapshot0 = snapshot_id" "results0 = results" "expected0 = expected" by simp_all
  have intact: "intact (finalize_store shared) expected" using assms(3) by simp
  have absent: "finalize_store shared (Snapshot_info_blob snapshot_id) = None" using assms(3) by simp
  have "snapshot_id \<notin> snapshots existing"
  proof (cases "expected = empty_repo_gen")
    case True
    with gen eqs show ?thesis by (simp add: empty_repository_data_def)
  next
    case False
    from intact obtain data where data: "repository_data_at (finalize_store shared) expected = Some data"
      by (auto simp: intact_def)
    from gen False eqs have blob: "finalize_store shared (Index_generation_blob expected)
                                      = Some (Repository_data_blob existing)"
      by (auto simp: read_blob_def split: option.splits)
    with data False have "data = existing" by (auto simp: repository_data_at_def)
    with data have "repository_data_at (finalize_store shared) expected = Some existing" by simp
    from intact_snapshot_blob_absent[OF intact this absent]
    show ?thesis .
  qed
  with local' eqs show ?thesis by blast
qed

subsection \<open>The links of the finalize and of the copy are preserved\<close>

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
      \<Longrightarrow> (\<exists>snapshot_id expected. write_task (system_sip sys) = Write_finalizing snapshot_id expected)
      \<Longrightarrow> entry \<in> set (entries (system_sip sys)) \<Longrightarrow> completed entry
      \<Longrightarrow> entry \<in> set (entries sip_after)
        \<and> repository_shard_generations sip_after = repository_shard_generations (system_sip sys)"
  proof -
    fix event sip_after entry
    assume sip: "sip_step (system_sip sys) event sip_after"
      and nf: "\<forall>snapshot_id reported.
                 event \<noteq> Some (Receive_finalize_response (Finalize_done snapshot_id reported))"
      and "\<exists>snapshot_id expected. write_task (system_sip sys) = Write_finalizing snapshot_id expected"
      and member: "entry \<in> set (entries (system_sip sys))" and finished: "completed entry"
    then obtain snapshot_id expected where
      slot: "write_task (system_sip sys) = Write_finalizing snapshot_id expected" by blast
    from sip_step_finalizing_keeps_entry[OF sip excl slot member finished] nf
    have kept: "write_task sip_after = write_task (system_sip sys) \<and> entry \<in> set (entries sip_after)" by blast
    show "entry \<in> set (entries sip_after)
          \<and> repository_shard_generations sip_after = repository_shard_generations (system_sip sys)"
    proof (cases "\<exists>reported shards. event = Some (Receive_delete_done reported shards)")
      case True
      then obtain reported shards where "event = Some (Receive_delete_done reported shards)" by blast
      with sip_step_delete_done_copy sip kept slot
      show ?thesis by fastforce
    next
      case False
      then have nd: "\<forall>reported shards. event \<noteq> Some (Receive_delete_done reported shards)" by blast
      from sip_step_copy_stays[OF sip nf nd] kept show ?thesis by blast
    qed
  qed
  have keep: "\<And>event sip_after sys''.
      sip_step (system_sip sys) event sip_after
      \<Longrightarrow> \<forall>snapshot_id reported.
            event \<noteq> Some (Receive_finalize_response (Finalize_done snapshot_id reported))
      \<Longrightarrow> system_sip sys'' = sip_after \<Longrightarrow> system_finalize sys'' = system_finalize sys
      \<Longrightarrow> link_finalize_results sys'' \<and> link_finalize_data sys''"
  proof -
    fix event sip_after and sys'' :: system
    assume sip: "sip_step (system_sip sys) event sip_after"
      and nf: "\<forall>snapshot_id reported.
                 event \<noteq> Some (Receive_finalize_response (Finalize_done snapshot_id reported))"
      and s1: "system_sip sys'' = sip_after" and s2: "system_finalize sys'' = system_finalize sys"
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
      from held[OF sip nf slot entry(1,3)] s1 entry
      show "\<exists>entry \<in> set (entries (system_sip sys'')).
          snapshot entry = snapshot_id \<and> completed entry \<and> entry_shard_results entry = results"
        by auto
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
      show "snapshot_id \<notin> snapshots existing" .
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
      have "finalize_data_from_entry (system_sip sys) snapshot_id new_data" .
      then obtain entry where entry: "entry \<in> set (entries (system_sip sys))" "snapshot entry = snapshot_id"
        "completed entry"
        "\<forall>key. delete_done_shard_generations new_data key =
           (case shards entry key of
              Some (Snapshots_In_Progress.Shard_success success) \<Rightarrow> success
            | _ \<Rightarrow> repository_shard_generations (system_sip sys) key)"
        by (auto simp: finalize_data_from_entry_def)
      from task[OF old] have slot: "\<exists>snapshot_id expected.
          write_task (system_sip sys) = Write_finalizing snapshot_id expected" by auto
      from held[OF sip nf slot entry(1,3)] s1
      have member: "entry \<in> set (entries (system_sip sys''))"
        and copy_fun: "repository_shard_generations (system_sip sys'')
                     = repository_shard_generations (system_sip sys)" by auto
      have copy: "\<And>key. repository_shard_generations (system_sip sys'') key
                          = repository_shard_generations (system_sip sys) key"
        by (rule fun_cong[OF copy_fun])
      from member entry show "finalize_data_from_entry (system_sip sys'') snapshot_id new_data"
        by (auto simp: finalize_data_from_entry_def copy intro!: bexI[of _ entry]
            split: option.splits Snapshots_In_Progress.shard_status.splits)
    next
      fix snapshot_id expected existing new_data published cleanup_list
      assume pos: "system_finalize sys'' = Some (Report_finalized
                                                     snapshot_id
                                                     expected
                                                     existing
                                                     new_data
                                                     published
                                                     cleanup_list)"
      with s2 have old: "system_finalize sys = Some (Report_finalized
                                                         snapshot_id
                                                         expected
                                                         existing
                                                         new_data
                                                         published
                                                         cleanup_list)" by simp
      from link_finalize_data_report[OF assms(5) old]
      have "finalize_data_from_entry (system_sip sys) snapshot_id new_data" .
      then obtain entry where entry: "entry \<in> set (entries (system_sip sys))" "snapshot entry = snapshot_id"
        "completed entry"
        "\<forall>key. delete_done_shard_generations new_data key =
           (case shards entry key of
              Some (Snapshots_In_Progress.Shard_success success) \<Rightarrow> success
            | _ \<Rightarrow> repository_shard_generations (system_sip sys) key)"
        by (auto simp: finalize_data_from_entry_def)
      from task[OF old] have slot: "\<exists>snapshot_id expected.
          write_task (system_sip sys) = Write_finalizing snapshot_id expected" by auto
      from held[OF sip nf slot entry(1,3)] s1
      have member: "entry \<in> set (entries (system_sip sys''))"
        and copy_fun: "repository_shard_generations (system_sip sys'')
                     = repository_shard_generations (system_sip sys)" by auto
      have copy: "\<And>key. repository_shard_generations (system_sip sys'') key
                          = repository_shard_generations (system_sip sys) key"
        by (rule fun_cong[OF copy_fun])
      from member entry show "finalize_data_from_entry (system_sip sys'') snapshot_id new_data"
        by (auto simp: finalize_data_from_entry_def copy intro!: bexI[of _ entry]
            split: option.splits Snapshots_In_Progress.shard_status.splits)
    qed
    from c1 c2 show "link_finalize_results sys'' \<and> link_finalize_data sys''" by blast
  qed
  have frame: "system_sip sys' = system_sip sys \<Longrightarrow> system_finalize sys' = system_finalize sys \<Longrightarrow>
      link_finalize_results sys' \<and> link_finalize_data sys'"
    using link_finalize_frame[OF _ _ assms(4,5)] by blast
  from assms(7) show ?thesis
  proof (cases rule: system_step.cases)
    case (sip_alone event sip_after)
    from sip_local_event_cases[OF sip_alone(3)] have nf: "\<forall>snapshot_id reported.
                event \<noteq> Some (Receive_finalize_response (Finalize_done snapshot_id reported))"
      by simp
    from sip_alone have "system_sip sys' = sip_after" "system_finalize sys' = system_finalize sys" by auto
    with keep[OF sip_alone(2) nf] show ?thesis by blast
  next
    case (publish_markers marker_entry marker_index marker_shard marker_previous)
    then show ?thesis using frame by auto
  next
    case (shard_alone shard_after shared_after)
    then show ?thesis using frame by auto
  next
    case (root_alone root_after shared_after)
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
      from fin_g pos have ok: "finalize_position_ok (finalize_view (system_common sys))
                                  (Read_existing_data snapshot_id results expected)"
        by (simp add: finalizer_guarantee_def)
      from finalize_read_existing_not_member[OF read pos ok]
      obtain existing metas outstanding where
        new: "finalize_after = Some (Write_snapshot_metadata
                                         snapshot_id
                                         results
                                         expected
                                         existing
                                         metas
                                         outstanding)"
        and fresh: "snapshot_id \<notin> snapshots existing" by blast
      from assms(4) pos have c1: "\<exists>entry \<in> set (entries (system_sip sys)). snapshot entry = snapshot_id
                                                                           \<and> completed entry
                                                                           \<and> entry_shard_results entry = results"
        by (auto simp: link_finalize_results_def)
      show ?thesis
        unfolding link_finalize_results_def link_finalize_data_def
        using sipeq fineq new fresh c1 assms(4,5)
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
    case (restore_alone restore_after shared_after)
    then show ?thesis using frame by auto
  next
    case (shard_result result shard_after shared_after sip_after)
    from shard_result have "system_sip sys' = sip_after" "system_finalize sys' = system_finalize sys"
      by auto
    with keep[OF shard_result(3)] show ?thesis by blast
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
    have fresh: "snapshot_id \<notin> snapshots existing" .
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
                    = delete_done_shard_generations data0 (index, shard)"
      by (auto simp: link_shard_copy_def)
    from at at0 safe have "data0 = existing" by simp
    with copy have copy': "\<And>index shard. repository_shard_generations (system_sip sys) (index, shard)
                              = delete_done_shard_generations existing (index, shard)" by simp
    have new_data: "new_data = add_snapshot snapshot_id results metas existing"
      using data fresh by (simp add: finalize_add_snapshot_def)
    have gens: "\<forall>key :: index_id \<times> nat. delete_done_shard_generations new_data key =
        (case shards entry key of
           Some (Snapshots_In_Progress.Shard_success success) \<Rightarrow> success
         | _ \<Rightarrow> repository_shard_generations (system_sip sys) key)"
    proof
      fix key :: "index_id \<times> nat"
      obtain index shard where key: "key = (index, shard)" by (cases key)
      have copy_key: "repository_shard_generations (system_sip sys) key
                        = delete_done_shard_generations existing key"
        using copy' key by simp
      show "delete_done_shard_generations new_data key =
        (case shards entry key of
           Some (Snapshots_In_Progress.Shard_success success) \<Rightarrow> success
         | _ \<Rightarrow> repository_shard_generations (system_sip sys) key)"
        using entry(4) copy_key key new_data
        by (cases "shards entry key")
           (auto simp: entry_shard_results_def delete_done_shard_generations_def add_snapshot_def
             split: option.splits Snapshots_In_Progress.shard_status.splits)
    qed
    from root_request_finalize have "system_sip sys' = system_sip sys" by simp
    moreover from root_request_finalize new have fineq: "system_finalize sys' = finalize_after" by simp
    ultimately show ?thesis
      using new entry gens
      by (auto simp: link_finalize_results_def link_finalize_data_def finalize_data_from_entry_def)
  next
    case (root_publish_finalize result root_after shared_after finalize_after)
    from root_publish_finalize have sipeq: "system_sip sys' = system_sip sys"
      and fineq: "system_finalize sys' = finalize_after" by auto
    from finalizer_step_shape[OF root_publish_finalize(3)]
    obtain snapshot_id expected existing new_data
      published where
      pos: "system_finalize sys = Some (Finalizer_Contract.Await_publication
                                            snapshot_id
                                            expected
                                            existing
                                            new_data)"
      and new: "finalize_after = Some (Report_finalized
                                           snapshot_id
                                           expected
                                           existing
                                           new_data
                                           published
                                           (cleanup_old_metadata_blobs
                                                expected
                                                published
                                                existing
                                                new_data))"
      using root_publish_finalize(3) by auto
    from link_finalize_data_await[OF assms(5) pos]
    have "finalize_data_from_entry (system_sip sys) snapshot_id new_data" .
    with sipeq fineq new show ?thesis
      by (auto simp: link_finalize_results_def link_finalize_data_def finalize_data_from_entry_def)
  next
    case (finalize_report response finalize_after sip_after)
    from finalizer_step_shape[OF finalize_report(2)]
    obtain snapshot_id expected existing new_data published
      cleanup_list where
      new: "finalize_after = Some (Emit_cleanup_list
                                       snapshot_id
                                       expected
                                       existing
                                       new_data
                                       published
                                       cleanup_list)"
      using finalize_report(2) by auto
    with finalize_report show ?thesis
      by (auto simp: link_finalize_results_def link_finalize_data_def)
  next
    case (delete_request request sip_after delete_after)
    obtain targets expected where request: "request = Delete_start targets expected" by (cases request)
    from delete_request have "system_sip sys' = sip_after" "system_finalize sys' = system_finalize sys"
      by auto
    with keep[OF delete_request(2)[unfolded request]]
    show ?thesis by blast
  next
    case (root_request_delete request delete_after root_after)
    then show ?thesis using frame by auto
  next
    case (root_publish_delete result root_after shared_after delete_after)
    then show ?thesis using frame by auto
  next
    case (delete_report reported_generation reported_shards delete_after sip_after)
    from delete_report have "system_sip sys' = sip_after" "system_finalize sys' = system_finalize sys"
      by auto
    with keep[OF delete_report(3)] show ?thesis by blast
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
    with keep[OF restore_marker(3)] show ?thesis by blast
  qed
qed

lemma link_shard_copy_step:
  assumes "system_guarantee sys" and "live_root_blobs sys" and "link_shard_copy sys"
    and "link_finalize_data sys" and "system_step participants sys sys'"
  shows "link_shard_copy sys'"
proof -
  from assms(3) obtain repository_data where
    at: "repository_data_at (system_store (system_common sys)) (safe_generation (system_sip sys))
           = Some repository_data"
    and copy: "\<forall>index shard. repository_shard_generations (system_sip sys) (index, shard)
                 = delete_done_shard_generations repository_data (index, shard)"
    by (auto simp: link_shard_copy_def)
  from system_step_copy_cases[OF assms(5)] show ?thesis
  proof (elim disjE)
    assume same: "repository_shard_generations (system_sip sys') = repository_shard_generations (system_sip sys)
                  \<and> safe_generation (system_sip sys') = safe_generation (system_sip sys)"
    show ?thesis
    proof (cases "safe_generation (system_sip sys) = empty_repo_gen")
      case True
      with at have "repository_data = empty_repository_data" by (simp add: repository_data_at_def)
      with True same copy show ?thesis
        unfolding link_shard_copy_def by (auto simp: repository_data_at_def)
    next
      case False
      from at False have blob: "system_store (system_common sys) (Index_generation_blob (safe_generation (system_sip sys)))
                                  = Some (Repository_data_blob repository_data)"
        by (auto simp: repository_data_at_def split: option.splits blob_content.splits)
      from system_step_root_present[OF assms(1,2,5)] blob
      have present: "system_store (system_common sys') (Index_generation_blob (safe_generation (system_sip sys)))
                       \<noteq> None" by simp
      from system_step_store(1)[OF assms(1,5)] blob present
      have "system_store (system_common sys') (Index_generation_blob (safe_generation (system_sip sys)))
              = Some (Repository_data_blob repository_data)" by auto
      with same copy False show ?thesis
        unfolding link_shard_copy_def by (auto simp: repository_data_at_def)
    qed
  next
    assume "\<exists>snapshot_id reported finalize_after sip_after.
               sip_step
                   (system_sip sys)
                   (Some (Receive_finalize_response (Finalize_done snapshot_id reported)))
                   sip_after
               \<and> finalizer_step
                     (system_finalize sys)
                     (finalize_view (system_common sys))
                     (Some (Finalize_reported (Finalize_done snapshot_id reported)))
                     finalize_after
                     (finalize_view (system_common sys))
               \<and> system_common sys' = system_common sys
               \<and> system_sip sys' = sip_after"
    then obtain snapshot_id reported finalize_after sip_after where
      sip: "sip_step
                (system_sip sys)
                (Some (Receive_finalize_response (Finalize_done snapshot_id reported)))
                sip_after"
      and fin: "finalizer_step
                    (system_finalize sys)
                    (finalize_view (system_common sys))
                    (Some (Finalize_reported (Finalize_done snapshot_id reported)))
                    finalize_after
                    (finalize_view (system_common sys))"
      and common: "system_common sys' = system_common sys" and sipeq: "system_sip sys' = sip_after"
      by blast
    from finalizer_step_shape[OF fin] obtain expected existing new_data cleanup_list where
      pos: "system_finalize sys = Some (Report_finalized
                                            snapshot_id
                                            expected
                                            existing
                                            new_data
                                            reported
                                            cleanup_list)"
      using fin by auto
    from assms(1) pos have ok: "finalize_position_ok (finalize_view (system_common sys))
                                   (Report_finalized
                                        snapshot_id
                                        expected
                                        existing
                                        new_data
                                        reported
                                        cleanup_list)"
      by (simp add: system_guarantee_def finalizer_guarantee_def)
    then have blob: "system_store (system_common sys) (Index_generation_blob reported)
                       = Some (Repository_data_blob new_data)"
      and above: "empty_repo_gen < reported" by simp_all
    from link_finalize_data_report[OF assms(4) pos]
    have "finalize_data_from_entry (system_sip sys) snapshot_id new_data" .
    then obtain entry0 where entry0: "entry0 \<in> set (entries (system_sip sys))" "snapshot entry0 = snapshot_id"
      "\<forall>key. delete_done_shard_generations new_data key =
         (case shards entry0 key of
            Some (Snapshots_In_Progress.Shard_success success) \<Rightarrow> success
          | _ \<Rightarrow> repository_shard_generations (system_sip sys) key)"
      by (auto simp: finalize_data_from_entry_def)
    from sip_step_finalize_done_copy[OF sip] obtain before entry after where
      entries: "entries (system_sip sys) = before @ entry # after" "snapshot entry = snapshot_id"
      and safe: "safe_generation sip_after = reported"
      and copy': "repository_shard_generations sip_after =
         (\<lambda>key. case shards entry key of
                  Some (Snapshots_In_Progress.Shard_success success) \<Rightarrow> success
                | _ \<Rightarrow> repository_shard_generations (system_sip sys) key)" by blast
    from assms(1) have distinct: "distinct_snapshots (system_sip sys)"
      by (simp add: system_guarantee_def sip_guarantee_def)
    from entries entry0 have "entry0 = entry"
      using distinct_snapshots_same[OF distinct entry0(1)] by auto
    with entry0(3) copy' have "\<forall>key. repository_shard_generations sip_after key
                                  = delete_done_shard_generations new_data key" by auto
    with common sipeq safe blob above show ?thesis
      unfolding link_shard_copy_def by (auto simp: repository_data_at_def)
  next
    assume "\<exists>reported reported_shards delete_after sip_after.
               sip_step
                   (system_sip sys)
                   (Some (Receive_delete_done reported reported_shards))
                   sip_after
               \<and> delete_step
                     (system_delete sys)
                     (delete_view (system_common sys))
                     (Some (Delete_reported (Delete_done reported reported_shards)))
                     delete_after
                     (delete_view (system_common sys))
               \<and> system_common sys' = system_common sys
               \<and> system_sip sys' = sip_after"
    then obtain reported reported_shards delete_after sip_after where
      sip: "sip_step
                (system_sip sys)
                (Some (Receive_delete_done reported reported_shards))
                sip_after"
      and del: "delete_step
                    (system_delete sys)
                    (delete_view (system_common sys))
                    (Some (Delete_reported (Delete_done reported reported_shards)))
                    delete_after
                    (delete_view (system_common sys))"
      and common: "system_common sys' = system_common sys" and sipeq: "system_sip sys' = sip_after"
      by blast
    from delete_step_report_data[OF del] obtain run rewrite_map new_data removals where
      pos: "system_delete sys = Some (Report_deleted run rewrite_map new_data reported removals)"
      and shards: "reported_shards = delete_done_shard_generations new_data" by blast
    from assms(1) have dg: "delete_guarantee (system_delete sys) (delete_view (system_common sys))"
      by (simp add: system_guarantee_def)
    from dg pos have ok: "delete_position_ok (delete_view (system_common sys))
                                   (Report_deleted run rewrite_map new_data reported removals)"
      unfolding delete_guarantee_def by blast
    have blob0: "delete_store (delete_view (system_common sys)) (Index_generation_blob reported)
                   = Some (Repository_data_blob new_data)"
      and above: "empty_repo_gen < reported"
      using ok[unfolded delete_position_ok.simps] by blast+
    from blob0 have blob: "system_store (system_common sys) (Index_generation_blob reported)
                       = Some (Repository_data_blob new_data)" by (simp add: delete_view_def)
    from sip_step_delete_done_copy[OF sip] have "repository_shard_generations sip_after = reported_shards"
      "safe_generation sip_after = reported" by simp_all
    with common sipeq shards blob above show ?thesis
      unfolding link_shard_copy_def by (auto simp: repository_data_at_def)
  qed
qed

subsection \<open>The live set\<close>

text \<open>
  The conjunction of the clauses and the links that every reachable state satisfies. The links of the
  containers (the containers a removal or a delete still has to drop are outside the live indices
  and minted) and of the restores come last.
\<close>

definition live_set :: "system \<Rightarrow> bool"
  where "live_set sys =
    (live_used_uuids sys
     \<and> live_fresh_snapshots sys
     \<and> dropping_containers sys
     \<and> live_root_blobs sys
     \<and> live_publications sys
     \<and> snapshot_links sys
     \<and> live_delete_listed sys
     \<and> container_links sys
     \<and> link_records_active sys
     \<and> live_minted sys
     \<and> link_store_minted sys
     \<and> link_runs_minted sys
     \<and> link_restores sys
     \<and> link_delete_targets sys
     \<and> link_old_data sys
     \<and> link_restore_rows sys
     \<and> link_shard_blobs sys
     \<and> link_marker_unique sys
     \<and> link_finalize_results sys
     \<and> link_finalize_data sys
     \<and> link_shard_copy sys
     \<and> link_data_wellformed sys)"

lemma live_set_initial:
  assumes "system_initial sys"
  shows "live_set sys"
proof -
  from assms have "removal_records (system_removal sys) = Map.empty"
    by (simp add: system_initial_def system_removal.removal_initial_def)
  then show ?thesis
    by (simp add: live_set_def live_used_uuids_def live_fresh_snapshots_def
        live_root_blobs_def snapshot_links_initial[OF assms] live_delete_listed_initial[OF assms]
        live_publications_initial[OF assms] container_links_initial[OF assms]
        dropping_containers_initial[OF assms] link_records_active_initial[OF assms]
        live_minted_initial[OF assms] link_store_minted_initial[OF assms]
        link_runs_minted_initial[OF assms] link_restores_initial[OF assms]
        link_delete_targets_initial[OF assms] link_old_data_initial[OF assms]
        link_restore_rows_initial[OF assms] link_shard_blobs_initial[OF assms] link_marker_unique_initial[OF assms]
        link_finalize_results_initial[OF assms] link_finalize_data_initial[OF assms]
        link_shard_copy_initial[OF assms] link_data_wellformed_initial[OF assms])
qed



end
