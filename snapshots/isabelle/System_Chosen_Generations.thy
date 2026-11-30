theory System_Chosen_Generations
  imports System_Shard_Generation_Links Snapshots_In_Progress_Held System_Store_Typed
begin

section \<open>The generations of the data, the finalize and the delete have chosen uuids\<close>

text \<open>
  The generations that count as used: the status for a shard that has none, and every generation
  whose uuid some writer has chosen and that is not the new generation of a shard snapshot still in
  flight. A shard snapshot's new generation is chosen when its blob is written, but it is a
  generation of the repository only once the shard reports it.
\<close>

definition data_generations_used :: "shard_generation set \<Rightarrow> repository_data \<Rightarrow> bool"
  where "data_generations_used used repository_data =
    (\<forall>index shard generation. shard_generations repository_data index shard = Some generation
       \<longrightarrow> generation \<in> used)"

lemma data_generations_used_mono:
  "data_generations_used used repository_data \<Longrightarrow> used \<subseteq> used' \<Longrightarrow> data_generations_used used' repository_data"
  unfolding data_generations_used_def by blast

lemma data_generations_used_empty: "data_generations_used used empty_repository_data"
  by (simp add: data_generations_used_def empty_repository_data_def)

definition results_used :: "shard_generation set \<Rightarrow> shard_results \<Rightarrow> bool"
  where "results_used used results = (\<forall>key generation. results key = Some generation \<longrightarrow> generation \<in> used)"

lemma results_used_mono:
  "results_used used results \<Longrightarrow> used \<subseteq> used' \<Longrightarrow> results_used used' results"
  unfolding results_used_def by blast

lemma data_generations_used_add_snapshot:
  assumes "results_used used results" and "data_generations_used used existing"
  shows "data_generations_used used (add_snapshot snapshot_id results metas existing)"
proof (unfold data_generations_used_def, intro allI impI)
  fix index shard generation
  assume gen: "shard_generations (add_snapshot snapshot_id results metas existing) index shard = Some generation"
  show "generation \<in> used"
  proof (cases "results (index, shard)")
    case None
    with gen assms(2) show ?thesis by (auto simp: add_snapshot_def data_generations_used_def)
  next
    case (Some found)
    from assms(1) Some have "found \<in> used" unfolding results_used_def by blast
    with gen Some show ?thesis by (simp add: add_snapshot_def)
  qed
qed

lemma data_generations_used_finalize_add_snapshot:
  assumes "results_used used results" and "data_generations_used used existing"
  shows "data_generations_used used (finalize_add_snapshot snapshot_id results metas existing)"
  using assms by (simp add: finalize_add_snapshot_def data_generations_used_add_snapshot)

lemma data_generations_used_remove_snapshots:
  assumes "data_generations_used used old"
    and "\<forall>key uuid. updates key = Some (Updated_shard_generation uuid) \<longrightarrow> Shard_generation uuid \<in> used"
  shows "data_generations_used used (remove_snapshots removed updates old)"
proof (unfold data_generations_used_def, intro allI impI)
  fix index shard generation
  assume gen: "shard_generations (remove_snapshots removed updates old) index shard = Some generation"
  show "generation \<in> used"
  proof (cases "updates (index, shard)")
    case None
    with gen assms(1) show ?thesis by (auto simp: remove_snapshots_def data_generations_used_def split: if_splits)
  next
    case (Some update)
    show ?thesis
    proof (cases update)
      case (Updated_shard_generation uuid)
      from assms(2) Some Updated_shard_generation have "Shard_generation uuid \<in> used" by blast
      with gen Some Updated_shard_generation show ?thesis by (auto simp: remove_snapshots_def split: if_splits)
    next
      case Deleted_shard_generation
      with gen Some show ?thesis by (auto simp: remove_snapshots_def split: if_splits)
    qed
  qed
qed

subsection \<open>The finalize in flight\<close>

definition finalize_generations_used :: "shard_generation set \<Rightarrow> finalize_local \<Rightarrow> bool"
  where "finalize_generations_used used local =
    (case local of
       None \<Rightarrow> True
     | Some (Read_existing_data snapshot_id results expected) \<Rightarrow> results_used used results
     | Some (Write_snapshot_metadata snapshot_id results expected existing metas outstanding) \<Rightarrow>
         results_used used results
       \<and> data_generations_used used existing
     | Some (Finalizer_Contract.Await_publication snapshot_id expected existing new_data) \<Rightarrow>
         data_generations_used used existing
       \<and> data_generations_used used new_data

     | Some (Emit_cleanup_list snapshot_id expected existing new_data published cleanup_list) \<Rightarrow>
         data_generations_used used existing
       \<and> data_generations_used used new_data)"

lemma finalize_generations_used_mono:
  assumes "finalize_generations_used used local" and "used \<subseteq> used'"
  shows "finalize_generations_used used' local"
  using assms
  unfolding finalize_generations_used_def
  by (auto split: option.splits finalize_position.splits dest: data_generations_used_mono results_used_mono)

lemma finalizer_step_generations_used:
  assumes "finalizer_step local shared event local' shared'"
    and "finalize_generations_used used local"
    and "\<forall>root_generation data. repository_data_at (finalize_store shared) root_generation = Some data
           \<longrightarrow> data_generations_used used data"
    and "\<forall>snapshot_id expected request_results.
           event = Some (Finalize_requested (Finalize_start snapshot_id expected request_results))
           \<longrightarrow> results_used used request_results"
  shows "finalize_generations_used used local'"
  using finalizer_step_shape[OF assms(1)]
proof (elim disjE exE conjE)
  fix snapshot_id expected results
  assume "event = Some (Finalize_requested (Finalize_start snapshot_id expected results))"
    and "local' = Some (Read_existing_data snapshot_id results expected)"
  with assms(4) show ?thesis by (simp add: finalize_generations_used_def)
next
  fix snapshot_id results expected existing metas outstanding
  assume local: "local = Some (Read_existing_data snapshot_id results expected)"
    and local': "local' = Some (Write_snapshot_metadata
                                    snapshot_id
                                    results
                                    expected
                                    existing
                                    metas
                                    outstanding)"
  from finalizer_step_read_existing[OF assms(1) local] local'
  obtain existing' metas' outstanding' where
    "Some (Write_snapshot_metadata snapshot_id results expected existing metas outstanding)
       = Some (Write_snapshot_metadata snapshot_id results expected existing' metas' outstanding')"
    and read: "if expected = empty_repo_gen then existing' = empty_repository_data
               else finalize_store shared (Index_generation_blob expected)
                      = Some (Repository_data_blob existing')"
    by auto
  then have same: "existing = existing'" by simp
  have "data_generations_used used existing'"
  proof (cases "expected = empty_repo_gen")
    case True
    with read show ?thesis by (simp add: data_generations_used_empty)
  next
    case False
    with read have "repository_data_at (finalize_store shared) expected = Some existing'"
      by (simp add: repository_data_at_def)
    with assms(3) show ?thesis by blast
  qed
  with same local local' assms(2) show ?thesis by (simp add: finalize_generations_used_def)
qed (use assms(2) in \<open>auto simp: finalize_generations_used_def intro: data_generations_used_finalize_add_snapshot\<close>)

subsection \<open>The delete in flight\<close>

definition rewrites_used :: "shard_generation set \<Rightarrow> shard_rewrites \<Rightarrow> bool"
  where "rewrites_used used rewrite_map =
    (\<forall>key update retained blobs uuid.
       rewrite_map key = Some (Shard_rewritten update retained blobs)
       \<longrightarrow> update = Updated_shard_generation uuid \<longrightarrow> Shard_generation uuid \<in> used)"

lemma rewrites_used_mono:
  "rewrites_used used rewrite_map \<Longrightarrow> used \<subseteq> used' \<Longrightarrow> rewrites_used used' rewrite_map"
  unfolding rewrites_used_def by blast

lemma rewrites_used_update:
  assumes "rewrites_used used rewrite_map"
    and "\<And>retained blobs uuid. progress
                               = Shard_rewritten (Updated_shard_generation uuid) retained blobs
           \<Longrightarrow> Shard_generation uuid \<in> used"
  shows "rewrites_used used (rewrite_map(key \<mapsto> progress))"
  unfolding rewrites_used_def
proof (intro allI impI)
  fix other update retained blobs uuid
  assume at: "(rewrite_map(key \<mapsto> progress)) other = Some (Shard_rewritten update retained blobs)"
    and update: "update = Updated_shard_generation uuid"
  show "Shard_generation uuid \<in> used"
  proof (cases "other = key")
    case True
    with at update assms(2) show ?thesis by simp
  next
    case False
    with at have "rewrite_map other = Some (Shard_rewritten update retained blobs)" by simp
    with assms(1) update show ?thesis unfolding rewrites_used_def by blast
  qed
qed

lemma rewrites_used_initial: "rewrites_used used (initial_rewrites old targets)"
  by (auto simp: rewrites_used_def initial_rewrites_def split: if_splits)

lemma rewrite_updates_used:
  assumes "rewrites_used used rewrite_map"
  shows "\<forall>key uuid. rewrite_updates rewrite_map key = Some (Updated_shard_generation uuid)
                    \<longrightarrow> Shard_generation uuid \<in> used"
proof (intro allI impI)
  fix key uuid
  assume "rewrite_updates rewrite_map key = Some (Updated_shard_generation uuid)"
  then obtain retained blobs where "rewrite_map key = Some (Shard_rewritten
                                                                (Updated_shard_generation uuid)
                                                                retained
                                                                blobs)"
    by (cases "rewrite_map key") (auto simp: rewrite_updates_def split: shard_progress.splits)
  with assms show "Shard_generation uuid \<in> used" unfolding rewrites_used_def by blast
qed

definition delete_generations_used :: "shard_generation set \<Rightarrow> delete_local \<Rightarrow> bool"
  where "delete_generations_used used local =
    (case local of
       None \<Rightarrow> True
     | Some (List_root_blobs targets expected) \<Rightarrow> True
     | Some (Read_old_data targets expected root_blobs) \<Rightarrow> True
     | Some (List_index_containers targets expected root_blobs old) \<Rightarrow> data_generations_used used old
     | Some (Rewrite_shards run rewrite_map) \<Rightarrow>
         data_generations_used used (run_old run)
       \<and> rewrites_used used rewrite_map
     | Some (Delete_Snapshots_Contract.Await_publication run rewrite_map new_data) \<Rightarrow>
         data_generations_used used new_data
     | Some (Report_deleted run rewrite_map new_data published removals) \<Rightarrow> data_generations_used used new_data
     | Some (Emit_removal_list run rewrite_map new_data published removals) \<Rightarrow> data_generations_used used new_data)"

lemma delete_generations_used_mono:
  assumes "delete_generations_used used local" and "used \<subseteq> used'"
  shows "delete_generations_used used' local"
  using assms unfolding delete_generations_used_def
  by (auto split: option.splits delete_position.splits
      dest: data_generations_used_mono rewrites_used_mono)

lemma delete_step_generations_used:
  assumes "delete_step local shared event local' shared'"
    and "delete_generations_used used local"
    and "\<forall>root_generation data. repository_data_at (delete_store shared) root_generation = Some data
           \<longrightarrow> data_generations_used used data"
    and "\<And>uuid. uuid \<notin> chosen_uuids shared \<Longrightarrow> uuid \<in> chosen_uuids shared' \<Longrightarrow> Shard_generation uuid \<in> used"
  shows "delete_generations_used used local'"
proof -
  have root_blobs: "\<And>targets expected root_blobs old.
      delete_list_root_blobs local shared local' shared' \<Longrightarrow> delete_generations_used used local'"
    by (auto simp: delete_list_root_blobs_def delete_generations_used_def)
  have read_old: "delete_read_old_data local shared local' shared' \<Longrightarrow> delete_generations_used used local'"
    unfolding delete_read_old_data_def
  proof (elim exE conjE)
    fix targets expected root_blobs old repository_store'
    assume "local = Some (Read_old_data targets expected root_blobs)"
      and read: "if expected = empty_repo_gen then old = empty_repository_data
                                                   \<and> repository_store' = delete_store shared
                 else (Blob_content (Repository_data_blob old), repository_store')
                        \<in> read_blob (Index_generation_blob expected) (delete_store shared)"
      and local': "local' = Some (List_index_containers targets expected root_blobs old)"
    have "data_generations_used used old"
    proof (cases "expected = empty_repo_gen")
      case True
      with read show ?thesis by (simp add: data_generations_used_empty)
    next
      case False
      with read have "repository_data_at (delete_store shared) expected = Some old"
        by (auto simp: repository_data_at_def read_blob_def split: option.splits blob_content.splits)
      with assms(3) show ?thesis by blast
    qed
    with local' show "delete_generations_used used local'" by (simp add: delete_generations_used_def)
  qed
  have list_index: "delete_list_index_containers local shared local' shared' \<Longrightarrow> delete_generations_used used local'"
    using assms(2)
    by (auto simp: delete_list_index_containers_def delete_generations_used_def rewrites_used_initial)
  have list_shard: "\<And>key. delete_list_shard key local shared local' shared' \<Longrightarrow> delete_generations_used used local'"
    using assms(2)
    by (auto simp: delete_list_shard_def delete_generations_used_def intro!: rewrites_used_update)
  have read_shard: "\<And>key. delete_read_shard_generation key local shared local' shared' \<Longrightarrow>
      delete_generations_used used local'"
  proof -
    fix key
    assume "delete_read_shard_generation key local shared local' shared'"
    then obtain run rewrite_map progress where
      local: "local = Some (Rewrite_shards run rewrite_map)"
      and local': "local' = Some (Rewrite_shards run (rewrite_map(key \<mapsto> progress)))"
      and progress: "\<And>update retained blobs. progress = Shard_rewritten update retained blobs
                       \<Longrightarrow> update = Deleted_shard_generation"
      unfolding delete_read_shard_generation_def by (auto simp: Let_def split: if_splits)
    from assms(2) local have "data_generations_used used (run_old run)" "rewrites_used used rewrite_map"
      by (simp_all add: delete_generations_used_def)
    moreover have "rewrites_used used (rewrite_map(key \<mapsto> progress))"
      using progress by (intro rewrites_used_update) (auto simp: \<open>rewrites_used used rewrite_map\<close>)
    ultimately show "delete_generations_used used local'" using local' by (simp add: delete_generations_used_def)
  qed
  have write_shard: "\<And>key. delete_write_shard_generation key local shared local' shared' \<Longrightarrow>
      delete_generations_used used local'"
    using assms(2,4)
    by (auto simp: delete_write_shard_generation_def delete_generations_used_def intro!: rewrites_used_update)
  have start: "\<And>targets expected. delete_start targets expected local shared local' shared' \<Longrightarrow>
      delete_generations_used used local'"
    by (auto simp: delete_start_def delete_generations_used_def)
  have send: "\<And>new_data expected. delete_send_write_index_gen
                                      new_data
                                      expected
                                      local
                                      shared
                                      local'
                                      shared' \<Longrightarrow>
      delete_generations_used used local'"
    using assms(2)
    by (auto simp: delete_send_write_index_gen_def delete_generations_used_def
        intro!: data_generations_used_remove_snapshots rewrite_updates_used)
  have published: "\<And>new_generation preserved. delete_receive_published
                                                  new_generation
                                                  preserved
                                                  local
                                                  shared
                                                  local'
                                                  shared'
      \<Longrightarrow> delete_generations_used used local'"
    using assms(2) by (auto simp: delete_receive_published_def delete_generations_used_def)
  have report: "\<And>new_generation shard_gens. delete_report_done
                                                new_generation
                                                shard_gens
                                                local
                                                shared
                                                local'
                                                shared'
      \<Longrightarrow> delete_generations_used used local'"
    using assms(2) by (auto simp: delete_report_done_def delete_generations_used_def)
  have emit: "\<And>blobs containers. delete_emit_removal_list
                                     blobs
                                     containers
                                     local
                                     shared
                                     local'
                                     shared'
      \<Longrightarrow> delete_generations_used used local'"
    by (auto simp: delete_emit_removal_list_def delete_generations_used_def)
  from assms(1) show ?thesis
    unfolding delete_step_def
    by (elim disjE exE conjE)
       (blast intro: root_blobs read_old list_index list_shard read_shard write_shard start send published report emit)+
qed

subsection \<open>The new generations of the shard snapshots in flight\<close>

primrec shard_record_new :: "shard_snapshot \<Rightarrow> uuid set"
  where "shard_record_new (Read_history snapshot_id index shard previous) = {}"
  | "shard_record_new (Write_generation snapshot_id index shard history) = {}"
  | "shard_record_new (Upload_data snapshot_id index shard new files outstanding history) = {new}"
  | "shard_record_new (Report_result snapshot_id index shard new history) = {new}"

definition news_of :: "shard_snapshot option \<Rightarrow> uuid set"
  where "news_of record_option = (case record_option of None \<Rightarrow> {} | Some operation \<Rightarrow> shard_record_new operation)"

definition record_news :: "shard_records \<Rightarrow> uuid set"
  where "record_news records = (\<Union>key. news_of (records key))"

definition used_generations :: "system \<Rightarrow> shard_generation set"
  where "used_generations sys =
    insert New_shard_generation
      {Shard_generation uuid | uuid. uuid \<in> chosen_uuids (system_common sys)
                               \<and> uuid \<notin> record_news (system_shard sys)}"

lemma shard_record_new_chosen:
  "shard_position_uuids operation \<subseteq> chosen \<Longrightarrow> shard_record_new operation \<subseteq> chosen"
  by (cases operation) auto

lemma news_chosen:
  assumes "system_guarantee sys" and "uuid \<in> news_of (system_shard sys key)"
  shows "uuid \<in> chosen_uuids (system_common sys)"
proof -
  from assms(1) have guarantee: "shard_guarantee (system_shard sys) (shard_view (system_common sys))"
    by (simp add: system_guarantee_def)
  from assms(2) obtain operation where operation: "system_shard sys key = Some operation"
    and "uuid \<in> shard_record_new operation" by (auto simp: news_of_def split: option.splits)
  from shard_guarantee_sound[OF guarantee operation]
  have "shard_position_uuids operation \<subseteq> chosen_uuids (shard_view (system_common sys))"
    by (simp add: shard_record_sound_def)
  from shard_record_new_chosen[OF this] \<open>uuid \<in> shard_record_new operation\<close>
  show ?thesis by (auto simp: shard_view_def)
qed

lemma shard_record_new_start [simp]: "shard_record_new (shard_start_position
                                                            snapshot_id
                                                            index
                                                            shard
                                                            previous)
                                      =
                                       {}"
  by (cases previous) simp_all

lemma shard_step_news:
  assumes "shard_snapshotter_step records shared event records' shared'"
  shows "(\<forall>key. records' key = records key
                \<or> (\<forall>uuid \<in> news_of (records' key). uuid \<in> news_of (records key)
                                                   \<or> uuid \<notin> chosen_uuids shared))
         \<and> (\<forall>key other. records' key \<noteq> records key \<longrightarrow> records' other \<noteq> records other \<longrightarrow> key = other)"
  using assms
  unfolding shard_snapshotter_step_def start_shard_snapshot_def read_shard_generation_blob_def
    write_generation_blob_def upload_data_blob_def write_shard_level_snapshot_blob_def report_shard_result_def
  by (elim disjE exE conjE) (auto simp: news_of_def shard_record_new_start split: option.splits)


subsection \<open>What a step does to the master's events and to the used generations\<close>

lemma system_step_sip_generations:
  assumes "system_step participants sys sys'" and "system_sip sys' \<noteq> system_sip sys"
  shows "\<exists>event. sip_step (system_sip sys) event (system_sip sys')
                 \<and> (\<forall>snapshot_id index shard generation.
                      event = Some (Receive_shard_result
                                      (Shard_snapshot_result
                                           snapshot_id
                                           index
                                           shard
                                           (Shard_snapshot_success generation)))
                      \<longrightarrow> (\<exists>uuid history. generation = Shard_generation uuid
                                        \<and> system_shard sys (index, shard) = Some (Report_result
                                                                                      snapshot_id
                                                                                      index
                                                                                      shard
                                                                                      uuid
                                                                                      history)
                                        \<and> system_shard sys' = (system_shard sys)((index, shard) := None)
                                        \<and> chosen_uuids (system_common sys') = chosen_uuids (system_common sys)))
                 \<and> (\<forall>generation new_shard_generations.
                      event = Some (Receive_delete_published generation new_shard_generations)
                      \<longrightarrow> (\<exists>run rewrite_map new_data.
                             system_delete sys = Some (Delete_Snapshots_Contract.Await_publication
                                                           run
                                                           rewrite_map
                                                           new_data)
                             \<and> new_shard_generations = delete_done_shard_generations new_data
                             \<and> \<not> root_failing_operation (root_operation (system_root sys))))
                 \<and> (\<forall>generation new_shard_generations.
                      event = Some (Receive_delete_published generation new_shard_generations)
                      \<longrightarrow> (\<exists>run rewrite_map new_data published removals.
                             system_delete sys' = Some (Report_deleted
                                                            run
                                                            rewrite_map
                                                            new_data
                                                            published
                                                            removals)))"
  using assms
proof (cases rule: system_step.cases)
  case (sip_alone event sip_after)
  then show ?thesis by (auto simp: sip_local_event_def split: option.splits sip_event.splits)
next
  case (shard_result result shard_after shared_after sip_after)
  from shard_result(2) have step: "shard_snapshotter_step
                                       (system_shard sys)
                                       (shard_view (system_common sys))
                                       (Some result)
                                       shard_after
                                       shared_after" by simp
  have "\<forall>snapshot_id index shard generation.
          result = Shard_snapshot_result snapshot_id index shard (Shard_snapshot_success generation)
          \<longrightarrow> (\<exists>uuid history. generation = Shard_generation uuid
                            \<and> system_shard sys (index, shard) = Some (Report_result
                                                                          snapshot_id
                                                                          index
                                                                          shard
                                                                          uuid
                                                                          history)
                            \<and> shard_after = (system_shard sys)((index, shard) := None)
                            \<and> chosen_uuids shared_after = chosen_uuids (system_common sys))"
    using step
    unfolding shard_snapshotter_step_def report_shard_result_def
    by (auto simp: shard_view_def)
  then show ?thesis using shard_result by (auto simp: shard_inject_def)
next
  case (finalize_request request sip_after finalize_after)
  then show ?thesis by auto
next
  case (delete_request request sip_after delete_after)
  then show ?thesis by auto
next
  case (root_publish_delete publish_generation root_after shared_after publish_run publish_rewrite publish_data
      delete_after publish_sip)
  from delete_published_to_report[OF root_publish_delete(4)] root_publish_delete
  show ?thesis using root_published_not_failing[OF root_publish_delete(2)] by auto
qed auto

lemma delete_generations_shape:
  assumes "delete_step
               (system_delete sys)
               (delete_view (system_common sys))
               event
               delete_after
               (delete_view (system_common sys))"
    and "system_delete sys' = delete_after" and "system_shard sys' = system_shard sys"
  shows "system_delete sys' = system_delete sys
         \<or> (\<exists>event shared'.
              delete_step
                  (system_delete sys)
                  (delete_view (system_common sys))
                  event
                  (system_delete sys')
                  shared'
              \<and> (\<forall>uuid. uuid \<in> chosen_uuids shared' \<longrightarrow> uuid \<notin> chosen_uuids (system_common sys)
                       \<longrightarrow> uuid \<in> chosen_uuids (system_common sys'))
              \<and> system_shard sys' = system_shard sys)
         \<or> system_delete sys' = None"
  using assms
  by (intro disjI2[OF disjI1] exI[of _ event] exI[of _ "delete_view (system_common sys)"] conjI)
     (simp_all add: delete_view_def)

lemma system_step_delete_generations:
  assumes "system_step participants sys sys'"
  shows "system_delete sys' = system_delete sys
         \<or> (\<exists>event shared'.
              delete_step
                  (system_delete sys)
                  (delete_view (system_common sys))
                  event
                  (system_delete sys')
                  shared'
              \<and> (\<forall>uuid. uuid \<in> chosen_uuids shared' \<longrightarrow> uuid \<notin> chosen_uuids (system_common sys)
                       \<longrightarrow> uuid \<in> chosen_uuids (system_common sys'))
              \<and> system_shard sys' = system_shard sys)
         \<or> system_delete sys' = None"
  using assms
proof (cases rule: system_step.cases)
  case (delete_alone delete_after shared_after)
  then show ?thesis
    by (intro disjI2[OF disjI1] exI[of _ None] exI[of _ shared_after] conjI)
       (auto simp: delete_inject_def delete_fault_step_def)
next
  case (delete_write_failed key delete_after shared_after sip_after)
  then have "delete_after = None" using dc_g3_failed_delete_ends by blast
  with delete_write_failed show ?thesis by simp
next
  case (root_fail_answer_delete root_after run rewrite_map new_data delete_after sip_after)
  then have "delete_after = None" using delete_fault_step_publish_failed by blast
  with root_fail_answer_delete show ?thesis by simp
next
  case (delete_request request sip_after delete_after)
  then have eq1: "system_delete sys' = delete_after" and eq2: "system_shard sys' = system_shard sys" by simp_all
  show ?thesis by (rule delete_generations_shape[OF delete_request(3) eq1 eq2])
next
  case (root_request_delete request delete_after root_after)
  then have eq1: "system_delete sys' = delete_after" and eq2: "system_shard sys' = system_shard sys" by simp_all
  show ?thesis by (rule delete_generations_shape[OF root_request_delete(2) eq1 eq2])
next
  case (root_publish_delete publish_generation root_after shared_after publish_run publish_rewrite publish_data delete_after publish_sip)
  then have eq1: "system_delete sys' = delete_after" and eq2: "system_shard sys' = system_shard sys" by simp_all
  show ?thesis by (rule delete_generations_shape[OF root_publish_delete(4) eq1 eq2])
next
  case (delete_report reported_generation reported_shards delete_after sip_after)
  then have eq1: "system_delete sys' = delete_after" and eq2: "system_shard sys' = system_shard sys" by simp_all
  show ?thesis by (rule delete_generations_shape[OF delete_report(2) eq1 eq2])
next
  case (delete_list request delete_after removal_after)
  then have eq1: "system_delete sys' = delete_after" and eq2: "system_shard sys' = system_shard sys" by simp_all
  show ?thesis by (rule delete_generations_shape[OF delete_list(2) eq1 eq2])
qed auto

definition news_distinct :: "system \<Rightarrow> bool"
  where "news_distinct sys =
    (\<forall>key other uuid. uuid \<in> news_of (system_shard sys key) \<longrightarrow> uuid \<in> news_of (system_shard sys other)
       \<longrightarrow> key = other)"

lemma system_step_news:
  assumes "system_guarantee sys" and "news_distinct sys" and "system_step participants sys sys'"
  shows "news_distinct sys'"
    and "\<forall>uuid. uuid \<in> record_news (system_shard sys') \<longrightarrow> uuid \<in> record_news (system_shard sys)
                                                         \<or> uuid \<notin> chosen_uuids (system_common sys)"
proof -
  have main: "news_distinct sys'
              \<and> (\<forall>uuid. uuid \<in> record_news (system_shard sys') \<longrightarrow>
uuid \<in> record_news (system_shard sys) \<or> uuid \<notin> chosen_uuids (system_common sys))"proof -
    from system_step_shard_sip[OF assms(3)]
    consider (same) "system_shard sys' = system_shard sys"| (moved) event shard_after shared_after where
          "shard_snapshotter_step
               (system_shard sys)
               (shard_view (system_common sys))
               event
               shard_after
               shared_after""system_shard sys' = shard_after"by blast
    then show ?thesis
    proof cases
      case same with assms(2) show ?thesis by (simp add: news_distinct_def record_news_def)
    next
      case moved
      then obtain event shard_after shared_after where
        step: "shard_snapshotter_step
                   (system_shard sys)
                   (shard_view (system_common sys))
                   event
                   shard_after
                   shared_after"and after: "system_shard sys' = shard_after"by blast
    from shard_step_news[OF step] have changed: "\<forall>key. shard_after key = system_shard sys key
                                                       \<or> (\<forall>uuid \<in> news_of (shard_after key). uuid \<in> news_of (system_shard sys key)
                                                                                             \<or> uuid \<notin> chosen_uuids (system_common sys))"and unique: "\<forall>key other. shard_after key \<noteq> system_shard sys key \<longrightarrow> shard_after other \<noteq> system_shard sys other
                    \<longrightarrow> key = other"by (simp_all add: shard_view_def)
    have origin: "\<And>key uuid. uuid \<in> news_of (shard_after key) \<Longrightarrow>
        uuid \<in> news_of (system_shard sys key)
        \<or> (uuid \<notin> chosen_uuids (system_common sys) \<and> shard_after key \<noteq> system_shard sys key)"using changed by metis
    have "news_distinct sys'"unfolding news_distinct_def after
    proof (intro allI impI)
      fix key other uuid assume first: "uuid \<in> news_of (shard_after key)"and second: "uuid \<in> news_of (shard_after other)"from origin[OF first] origin[OF second] show "key = other"proof (elim disjE conjE)
        assume "uuid \<in> news_of (system_shard sys key)""uuid \<in> news_of (system_shard sys other)"with assms(2) show ?thesis unfolding news_distinct_def by blast
      next
        assume "uuid \<in> news_of (system_shard sys key)""uuid \<notin> chosen_uuids (system_common sys)"with news_chosen[OF assms(1)] show ?thesis by blast
      next
        assume "uuid \<notin> chosen_uuids (system_common sys)""shard_after key \<noteq> system_shard sys key""uuid \<in> news_of (system_shard sys other)"with news_chosen[OF assms(1)] show ?thesis by blast
      next
        assume "uuid \<notin> chosen_uuids (system_common sys)""shard_after key \<noteq> system_shard sys key""uuid \<notin> chosen_uuids (system_common sys)""shard_after other \<noteq> system_shard sys other"with unique show ?thesis by blast
      qed
    qed
    moreover have "\<forall>uuid. uuid \<in> record_news shard_after \<longrightarrow> uuid \<in> record_news (system_shard sys)
                                                           \<or> uuid \<notin> chosen_uuids (system_common sys)"proof (intro allI impI)
      fix uuid
      assume "uuid \<in> record_news shard_after"then obtain key where "uuid \<in> news_of (shard_after key)"unfolding record_news_def by blast
      from origin[OF this] show "uuid \<in> record_news (system_shard sys)
                                 \<or> uuid \<notin> chosen_uuids (system_common sys)"unfolding record_news_def by blast
    qed
    ultimately show ?thesis using after by simp
    qed
  qed
  from main show "news_distinct sys'"by blast
  from main show "\<forall>uuid. uuid \<in> record_news (system_shard sys') \<longrightarrow> uuid \<in> record_news (system_shard sys)
                                                                  \<or> uuid \<notin> chosen_uuids (system_common sys)" by blast
qed

text \<open>
  No step creates or changes the blob of a used generation: a chosen UUID names a blob only through
  a writer that chose it afresh, and a used generation was chosen before.
\<close>

lemma used_generation_stays:
  assumes guarantee: "system_guarantee sys" and step: "system_step participants sys sys'"
    and used: "shard_gen \<in> used_generations sys"
  shows "generation_stays
             (system_store (system_common sys))
             (system_store (system_common sys'))
             key
             shard_gen"
proof (cases shard_gen)
  case New_shard_generation
  then show ?thesis by (simp add: generation_stays_def generation_entries_def)
next
  case (Shard_generation uuid)
  let ?name = "Shard_generation_blob (fst key) (snd key) uuid"
  from used Shard_generation have chosen: "uuid \<in> chosen_uuids (system_common sys)"
    by (auto simp: used_generations_def)
  have "system_store (system_common sys') ?name \<noteq> None \<Longrightarrow> system_store (system_common sys) ?name \<noteq> None"
  proof (rule ccontr)
    assume present': "system_store (system_common sys') ?name \<noteq> None"
      and "\<not> system_store (system_common sys) ?name \<noteq> None"
    then have absent: "system_store (system_common sys) ?name = None" by simp
    from system_step_store(2)[OF guarantee step] absent present'
    have "new_blob_written participants (system_common sys) (system_common sys') ?name" by blast
    with chosen show False by (auto simp: new_blob_written_def is_metadata_blob_def)
  qed
  moreover from system_step_store(1)[OF guarantee step, rule_format, of ?name]
  have "system_store (system_common sys) ?name \<noteq> None
        \<Longrightarrow> system_store (system_common sys') ?name = system_store (system_common sys) ?name
          \<or> system_store (system_common sys') ?name = None" by auto
  ultimately show ?thesis using Shard_generation
    by (auto simp: generation_stays_def generation_entries_def split: option.splits blob_content.splits)
qed

lemma used_generations_grow:
  assumes "system_guarantee sys" and "news_distinct sys" and "system_step participants sys sys'"
  shows "used_generations sys \<subseteq> used_generations sys'"
proof -
  from system_step_store(3)[OF assms(1) assms(3)] have chosen: "chosen_uuids (system_common sys)
        \<subseteq> chosen_uuids (system_common sys')" .
  from system_step_news(2)[OF assms] show ?thesis
    using chosen by (auto simp: used_generations_def)
qed


subsection \<open>The link\<close>

text \<open>
  The generations the entries, the master's copy, the stored data, the finalize and the delete
  hold are used generations, and the successes of each shard are in the order that makes a
  generation reported afresh differ from all of them. The clause on the entries and the master's
  copy is @{const generations_fresh} for the used generations.
\<close>

definition link_generations_chosen :: "system \<Rightarrow> bool"
  where "link_generations_chosen sys =
    (generations_fresh (used_generations sys) (system_sip sys)
     \<and> news_distinct sys
     \<and> (\<forall>root_generation data. repository_data_at (system_store (system_common sys)) root_generation = Some data
          \<longrightarrow> data_generations_used (used_generations sys) data)
     \<and> finalize_generations_used (used_generations sys) (system_finalize sys)
     \<and> delete_generations_used (used_generations sys) (system_delete sys)
     \<and> (\<forall>root_generation data. (root_generation, data) \<in> root_inflight (system_root sys)
          \<longrightarrow> data_generations_used (used_generations sys) data))"

lemma link_generations_chosen_initial:
  assumes "system_initial sys"
  shows "link_generations_chosen sys"
proof -
  from assms have sip: "system_sip sys = initial_sip_state" and records: "system_shard sys = Map.empty"
    and store: "system_store (system_common sys) = Map.empty"
    and "system_finalize sys = None" "system_delete sys = None" "root_inflight (system_root sys) = {}"
    by (simp_all add: system_initial_def sip_initial_def shard_initial_def shard_view_def finalizer_initial_def
        delete_initial_def root_initial_def)
  then show ?thesis
    by (simp add: link_generations_chosen_def generations_fresh_def success_chain_ordered_def generations_used_def
        news_distinct_def news_of_def initial_sip_state_def used_generations_def finalize_generations_used_def
        delete_generations_used_def repository_data_at_def data_generations_used_empty)
qed

lemma link_generations_chosen_step:
  assumes guarantee: "system_guarantee sys" and link: "link_generations_chosen sys"
    and root_data: "link_root_data sys" and step: "system_step participants sys sys'"
  shows "link_generations_chosen sys'"
proof -
  from link have fresh: "generations_fresh (used_generations sys) (system_sip sys)"
    and distinct: "news_distinct sys"
    and stored: "\<forall>root_generation data. repository_data_at (system_store (system_common sys)) root_generation
                    = Some data \<longrightarrow> data_generations_used (used_generations sys) data"
    and finalize: "finalize_generations_used (used_generations sys) (system_finalize sys)"
    and delete: "delete_generations_used (used_generations sys) (system_delete sys)"
    and flight: "\<forall>root_generation data. (root_generation, data) \<in> root_inflight (system_root sys)
                   \<longrightarrow> data_generations_used (used_generations sys) data"
    by (simp_all add: link_generations_chosen_def)
  note grow = used_generations_grow[OF guarantee distinct step]
  note news = system_step_news[OF guarantee distinct step]
  have stored': "\<forall>root_generation data. repository_data_at (system_store (system_common sys)) root_generation
                    = Some data \<longrightarrow> data_generations_used (used_generations sys') data"
    using stored grow data_generations_used_mono by blast
  have sip': "generations_fresh (used_generations sys') (system_sip sys')"
  proof (cases "system_sip sys' = system_sip sys")
    case True
    from generations_fresh_same[OF fresh _ _ grow] True
    show ?thesis by simp
  next
    case False
    from system_step_sip_generations[OF step False]
    obtain event where sip_step: "sip_step (system_sip sys) event (system_sip sys')"
      and reported: "\<forall>snapshot_id index shard generation.
           event = Some (Receive_shard_result
                           (Shard_snapshot_result
                                snapshot_id
                                index
                                shard
                                (Shard_snapshot_success generation)))
           \<longrightarrow> (\<exists>uuid history. generation = Shard_generation uuid
                             \<and> system_shard sys (index, shard) = Some (Report_result
                                                                           snapshot_id
                                                                           index
                                                                           shard
                                                                           uuid
                                                                           history)
                             \<and> system_shard sys' = (system_shard sys)((index, shard) := None)
                             \<and> chosen_uuids (system_common sys') = chosen_uuids (system_common sys))"
      and deleted: "\<forall>generation new_shard_generations.
           event = Some (Receive_delete_published generation new_shard_generations)
           \<longrightarrow> (\<exists>run rewrite_map new_data.
                  system_delete sys = Some (Delete_Snapshots_Contract.Await_publication
                                                run
                                                rewrite_map
                                                new_data)
                  \<and> new_shard_generations = delete_done_shard_generations new_data)"
      by blast
    from guarantee have "queueing (system_sip sys)" "executing_queued (system_sip sys)"
      by (simp_all add: system_guarantee_def sip_guarantee_def)
    moreover have "\<And>snapshot_id index shard generation.
        event = Some (Receive_shard_result
                        (Shard_snapshot_result
                             snapshot_id
                             index
                             shard
                             (Shard_snapshot_success generation)))
        \<Longrightarrow> generation \<notin> used_generations sys \<and> generation \<in> used_generations sys'"
    proof -
      fix snapshot_id index shard generation
      assume event: "event = Some (Receive_shard_result
                        (Shard_snapshot_result
                             snapshot_id
                             index
                             shard
                             (Shard_snapshot_success generation)))"
      from reported event obtain uuid history where generation_eq: "generation = Shard_generation uuid"
        and shard_record: "system_shard sys (index, shard) = Some (Report_result
                                                                       snapshot_id
                                                                       index
                                                                       shard
                                                                       uuid
                                                                       history)"
        and records': "system_shard sys' = (system_shard sys)((index, shard) := None)"
        and chosen': "chosen_uuids (system_common sys') = chosen_uuids (system_common sys)" by blast
      have in_news: "uuid \<in> news_of (system_shard sys (index, shard))" by (simp add: shard_record news_of_def)
      then have chosen: "uuid \<in> chosen_uuids (system_common sys)" by (rule news_chosen[OF guarantee])
      have "generation \<notin> used_generations sys"
        using generation_eq in_news by (auto simp: used_generations_def record_news_def)
      moreover have "uuid \<notin> record_news (system_shard sys')"
      proof
        assume "uuid \<in> record_news (system_shard sys')"
        then obtain key where "uuid \<in> news_of (system_shard sys' key)" unfolding record_news_def by blast
        note key_news = this
        show False
        proof (cases "key = (index, shard)")
          case True
          with key_news records' show ?thesis by (simp add: news_of_def)
        next
          case False
          with key_news records' have "uuid \<in> news_of (system_shard sys key)" by simp
          with in_news distinct False show ?thesis unfolding news_distinct_def by blast
        qed
      qed
      ultimately show "generation \<notin> used_generations sys \<and> generation \<in> used_generations sys'"
        using generation_eq chosen chosen' by (auto simp: used_generations_def)
    qed
    moreover have "\<And>generation new_shard_generations. event = Some (Receive_delete_published generation new_shard_generations)
        \<Longrightarrow> \<forall>key. new_shard_generations key \<in> used_generations sys'"
    proof -
      fix generation new_shard_generations
      assume "event = Some (Receive_delete_published generation new_shard_generations)"
      with deleted obtain run rewrite_map new_data where
        "system_delete sys = Some (Delete_Snapshots_Contract.Await_publication
                                       run
                                       rewrite_map
                                       new_data)"
        and "new_shard_generations = delete_done_shard_generations new_data" by blast
      with delete have "data_generations_used (used_generations sys) new_data"
        by (simp add: delete_generations_used_def)
      from data_generations_used_mono[OF this grow]
      show "\<forall>key. new_shard_generations key \<in> used_generations sys'"
        using \<open>new_shard_generations = delete_done_shard_generations new_data\<close>
        by (auto simp: delete_done_shard_generations_def data_generations_used_def used_generations_def
            split: option.splits)
    qed
    ultimately show ?thesis
      using generations_fresh_step[OF sip_step _ _ fresh grow] by blast
  qed
  have finalize': "finalize_generations_used (used_generations sys') (system_finalize sys')"
    using system_step_finalizer[OF step]
  proof (elim disjE)
    assume "system_finalize sys' = system_finalize sys"
    with finalize_generations_used_mono[OF finalize grow]
    show ?thesis by simp
  next
    assume "\<exists>event shared'.
              finalizer_step
                  (system_finalize sys)
                  (finalize_view (system_common sys))
                  event
                  (system_finalize sys')
                  shared'
              \<and> (\<forall>snapshot_id expected request_results.
                   event = Some (Finalize_requested (Finalize_start
                                                         snapshot_id
                                                         expected
                                                         request_results))
                   \<longrightarrow> (\<exists>entry \<in> set (entries (system_sip sys)). snapshot entry = snapshot_id
                                                               \<and> request_results = entry_shard_results entry))"
    then obtain event shared' where fstep: "finalizer_step
                                                (system_finalize sys)
                                                (finalize_view (system_common sys))
                                                event
                                                (system_finalize sys')
                                                shared'"
      and start: "\<forall>snapshot_id expected request_results.
                   event = Some (Finalize_requested (Finalize_start
                                                         snapshot_id
                                                         expected
                                                         request_results))
                   \<longrightarrow> (\<exists>entry \<in> set (entries (system_sip sys)). snapshot entry = snapshot_id
                                                               \<and> request_results = entry_shard_results entry)"
      by blast
    from fresh have successes: "\<forall>key generation. Shard_Snapshot_Status.Shard_success generation \<in> set (chain key (entries (system_sip sys)))
                                  \<longrightarrow> generation \<in> used_generations sys"
      by (simp add: generations_fresh_def generations_used_def)
    have "\<forall>snapshot_id expected request_results.
            event = Some (Finalize_requested (Finalize_start snapshot_id expected request_results))
            \<longrightarrow> results_used (used_generations sys') request_results"
    proof (intro allI impI)
      fix snapshot_id expected request_results
      assume "event = Some (Finalize_requested (Finalize_start snapshot_id expected request_results))"
      with start obtain entry where entry: "entry \<in> set (entries (system_sip sys))"
        and results: "request_results = entry_shard_results entry" by blast
      show "results_used (used_generations sys') request_results"
        unfolding results_used_def
      proof (intro allI impI)
        fix key generation
        assume "request_results key = Some generation"
        with results have "shards entry key = Some (Shard_Snapshot_Status.Shard_success generation)"
          by (cases "shards entry key") (auto simp: entry_shard_results_def split: Shard_Snapshot_Status.shard_snapshot_status.splits)
        with entry have "Shard_Snapshot_Status.Shard_success generation \<in> set (chain key (entries (system_sip sys)))"
          unfolding chain_members by blast
        with successes grow show "generation \<in> used_generations sys'" by blast
      qed
    qed
    from finalizer_step_generations_used[OF fstep finalize_generations_used_mono[OF finalize grow] _ this]
      stored'
    show ?thesis by (simp add: finalize_view_def)
  next
    assume "system_finalize sys' = None"
    then show ?thesis by (simp add: finalize_generations_used_def)
  qed
  have delete': "delete_generations_used (used_generations sys') (system_delete sys')"
    using system_step_delete_generations[OF step]
  proof (elim disjE)
    assume "system_delete sys' = system_delete sys"
    with delete_generations_used_mono[OF delete grow]
    show ?thesis by simp
  next
    assume "\<exists>event shared'.
              delete_step
                  (system_delete sys)
                  (delete_view (system_common sys))
                  event
                  (system_delete sys')
                  shared'
              \<and> (\<forall>uuid. uuid \<in> chosen_uuids shared' \<longrightarrow> uuid \<notin> chosen_uuids (system_common sys)
                       \<longrightarrow> uuid \<in> chosen_uuids (system_common sys'))
              \<and> system_shard sys' = system_shard sys"
    then obtain event shared' where dstep: "delete_step
                                                (system_delete sys)
                                                (delete_view (system_common sys))
                                                event
                                                (system_delete sys')
                                                shared'"
      and new: "\<forall>uuid. uuid \<in> chosen_uuids shared' \<longrightarrow> uuid \<notin> chosen_uuids (system_common sys)
                       \<longrightarrow> uuid \<in> chosen_uuids (system_common sys')"
      and shard: "system_shard sys' = system_shard sys" by blast
    have "\<And>uuid. uuid \<notin> chosen_uuids (delete_view (system_common sys)) \<Longrightarrow> uuid \<in> chosen_uuids shared'
            \<Longrightarrow> Shard_generation uuid \<in> used_generations sys'"
    proof -
      fix uuid
      assume "uuid \<notin> chosen_uuids (delete_view (system_common sys))" "uuid \<in> chosen_uuids shared'"
      then have "uuid \<in> chosen_uuids (system_common sys')" "uuid \<notin> chosen_uuids (system_common sys)"
        using new by (auto simp: delete_view_def)
      moreover have "uuid \<notin> record_news (system_shard sys')"
        using shard \<open>uuid \<notin> chosen_uuids (system_common sys)\<close> distinct
        unfolding record_news_def by (auto dest: news_chosen[OF guarantee])
      ultimately show "Shard_generation uuid \<in> used_generations sys'" by (auto simp: used_generations_def)
    qed
    from delete_step_generations_used[OF dstep delete_generations_used_mono[OF delete grow] _ this]
      stored'
    show ?thesis by (simp add: delete_view_def)
  next
    assume "system_delete sys' = None"
    then show ?thesis by (simp add: delete_generations_used_def)
  qed
  have store': "\<forall>root_generation data. repository_data_at (system_store (system_common sys')) root_generation
                    = Some data \<longrightarrow> data_generations_used (used_generations sys') data"
  proof (intro allI impI)
    fix root_generation data
    assume at: "repository_data_at (system_store (system_common sys')) root_generation = Some data"
    show "data_generations_used (used_generations sys') data"
    proof (cases "root_generation = empty_repo_gen")
      case True
      with at show ?thesis by (simp add: repository_data_at_def data_generations_used_empty)
    next
      case False
      with at have blob': "system_store (system_common sys') (Index_generation_blob root_generation)
                           = Some (Repository_data_blob data)"
        by (auto simp: repository_data_at_def split: option.splits blob_content.splits)
      show ?thesis
      proof (cases "system_store (system_common sys) (Index_generation_blob root_generation)")
        case None
        have first: "(\<exists>operation data'. root_operation (system_root sys) = Some operation
                                        \<and> root_write_data operation = Some data'
                                        \<and> Repository_data_blob data = Repository_data_blob data') \<Longrightarrow> data_generations_used (used_generations sys') data"
        proof -
          assume "\<exists>operation data'. root_operation (system_root sys) = Some operation
                                    \<and> root_write_data operation = Some data'
                                    \<and> Repository_data_blob data = Repository_data_blob data'"
          then obtain operation data' where operation: "root_operation (system_root sys) = Some operation"
            and written: "root_write_data operation = Some data'" and same: "data = data'" by auto
          from root_data[unfolded link_root_data_def, rule_format, OF operation written]
          show ?thesis
          proof
            assume "\<exists>snapshot_id expected existing.
                      system_finalize sys = Some (Finalizer_Contract.Await_publication
                                                      snapshot_id
                                                      expected
                                                      existing
                                                      data')"
            with finalize have "data_generations_used (used_generations sys) data'"
              by (auto simp: finalize_generations_used_def)
            from data_generations_used_mono[OF this grow] same
            show ?thesis by simp
          next
            assume "\<exists>run rewrite_map.
                      system_delete sys = Some (Delete_Snapshots_Contract.Await_publication
                                                    run
                                                    rewrite_map
                                                    data')"
            with delete have "data_generations_used (used_generations sys) data'"
              by (auto simp: delete_generations_used_def)
            from data_generations_used_mono[OF this grow] same
            show ?thesis by simp
          qed
        qed
        from system_step_root_blob_written[OF guarantee step None blob']
        show ?thesis
        proof (elim disjE)
          assume "\<exists>operation data'. root_operation (system_root sys) = Some operation
                                    \<and> root_write_data operation = Some data'
                                    \<and> Repository_data_blob data = Repository_data_blob data'"
          then show ?thesis by (rule first)
        next
          assume "\<exists>data'. Repository_data_blob data = Repository_data_blob data'
                          \<and> repository_data_at (system_store (system_common sys))
                              (generation (system_metadata (system_common sys))) = Some data'"
          then show ?thesis using stored' by auto
        next
          assume "\<exists>data'. Repository_data_blob data = Repository_data_blob data'
                          \<and> (root_generation, data') \<in> root_inflight (system_root sys)"
          then obtain data' where "data = data'" "(root_generation, data') \<in> root_inflight (system_root sys)"
            by auto
          with flight data_generations_used_mono[OF _ grow]
          show ?thesis by blast
        qed
      next
        case (Some old)
        from system_step_store(1)[OF guarantee step, rule_format, of "Index_generation_blob root_generation"] Some blob'
        have "system_store (system_common sys) (Index_generation_blob root_generation)
                = Some (Repository_data_blob data)" by auto
        with False have "repository_data_at (system_store (system_common sys)) root_generation = Some data"
          by (simp add: repository_data_at_def)
        with stored' show ?thesis by blast
      qed
    qed
  qed
  have flight': "\<forall>root_generation data. (root_generation, data) \<in> root_inflight (system_root sys')
                   \<longrightarrow> data_generations_used (used_generations sys') data"
  proof (intro allI impI)
    fix root_generation data
    assume "(root_generation, data) \<in> root_inflight (system_root sys')"
    from system_step_inflight[OF guarantee step this]
    show "data_generations_used (used_generations sys') data"
    proof (elim disjE)
      assume "(root_generation, data) \<in> root_inflight (system_root sys)"
      with flight data_generations_used_mono[OF _ grow]
      show ?thesis by blast
    next
      assume "\<exists>operation. root_operation (system_root sys) = Some operation
                          \<and> root_write_data operation = Some data"
      then obtain operation where operation: "root_operation (system_root sys) = Some operation"
        and written: "root_write_data operation = Some data" by blast
      from root_data[unfolded link_root_data_def, rule_format, OF operation written]
      show ?thesis
      proof
        assume "\<exists>snapshot_id expected existing.
                  system_finalize sys = Some (Finalizer_Contract.Await_publication
                                                  snapshot_id
                                                  expected
                                                  existing
                                                  data)"
        with finalize have "data_generations_used (used_generations sys) data"
          by (auto simp: finalize_generations_used_def)
        from data_generations_used_mono[OF this grow]
        show ?thesis .
      next
        assume "\<exists>run rewrite_map.
                  system_delete sys = Some (Delete_Snapshots_Contract.Await_publication
                                                run
                                                rewrite_map
                                                data)"
        with delete have "data_generations_used (used_generations sys) data"
          by (auto simp: delete_generations_used_def)
        from data_generations_used_mono[OF this grow]
        show ?thesis .
      qed
    next
      assume "repository_data_at (system_store (system_common sys))
                (generation (system_metadata (system_common sys))) = Some data"
      with stored' show ?thesis by blast
    qed
  qed
  from sip' news(1) store' finalize' delete' flight'
  show ?thesis by (simp add: link_generations_chosen_def)
qed

subsection \<open>The live set\<close>

text \<open>
  When the master's copy of a shard's generation differs from the generation of the repository data at
  the safe generation (after a failed finalize handed its generations over), the copy extends the
  data's generation (the history only grows) and no entry names the data's generation, so the data's
  generation is the one a later commit replaces and its blobs can be removed.
\<close>

text \<open>
  The generation @{term New_shard_generation} has no blob, so no removal list names it: it counts as
  unheld whatever an entry reports.
\<close>

definition unheld_generation :: "sip_state \<Rightarrow> shard_key \<Rightarrow> shard_generation \<Rightarrow> bool"
  where "unheld_generation sip key shard_gen = (shard_gen = New_shard_generation
                                                \<or> \<not> shard_held sip key shard_gen)"

definition link_handed_copy :: "system \<Rightarrow> bool"
  where "link_handed_copy sys =
    (\<forall>repository_data key.
       repository_data_at (system_store (system_common sys)) (safe_generation (system_sip sys))
         = Some repository_data
       \<longrightarrow> repository_shard_generations (system_sip sys) key
             \<noteq> delete_done_shard_generations repository_data key
       \<longrightarrow> generation_extends
             (system_store (system_common sys))
             key
             (delete_done_shard_generations repository_data key)
             (repository_shard_generations (system_sip sys) key)
         \<and> unheld_generation
               (system_sip sys)
               key
               (delete_done_shard_generations repository_data key))"

lemma link_handed_copy_initial:
  assumes "system_initial sys"
  shows "link_handed_copy sys"
  using assms
  by (simp add: link_handed_copy_def system_initial_def sip_initial_def initial_sip_state_def
      repository_data_at_def empty_repository_data_def delete_done_shard_generations_def)

text \<open>
  The data of a failed write that the resolution may adopt has the same relation to the master's copy:
  its generations are used, and where the copy differs from one of them, the copy extends it and no
  entry names it.
\<close>

definition link_unresolved_copy :: "system \<Rightarrow> bool"
  where "link_unresolved_copy sys =
    (\<forall>repository_data. repository_data \<in> system_unresolved sys
       \<longrightarrow> data_generations_used (used_generations sys) repository_data
         \<and> (\<forall>key. repository_shard_generations (system_sip sys) key
                  \<noteq> delete_done_shard_generations repository_data key
              \<longrightarrow> generation_extends
                    (system_store (system_common sys))
                    key
                    (delete_done_shard_generations repository_data key)
                    (repository_shard_generations (system_sip sys) key)
                \<and> unheld_generation
                      (system_sip sys)
                      key
                      (delete_done_shard_generations repository_data key)))"

lemma link_unresolved_copy_initial:
  assumes "system_initial sys"
  shows "link_unresolved_copy sys"
  using assms by (simp add: link_unresolved_copy_def system_initial_def)

text \<open>
  A delete that has rewritten its shards (and waits for the publication) has, for each rewritten shard,
  the old generation of the data and, when the rewrite wrote a new generation blob, the new generation
  used; the listing of the new generation is what the delete retains, which the old generation's
  listing includes.
\<close>

definition link_delete_retained :: "system \<Rightarrow> bool"
  where "link_delete_retained sys =
    (\<forall>run rewrite_map new_data key update retained blobs.
       system_delete sys = Some (Delete_Snapshots_Contract.Await_publication
                                     run
                                     rewrite_map
                                     new_data)
       \<longrightarrow> rewrite_map key = Some (Shard_rewritten update retained blobs)
       \<longrightarrow> delete_done_shard_generations (run_old run) key \<in> used_generations sys
         \<and> (\<forall>listing. generation_entries
                          (system_store (system_common sys))
                          key
                          (delete_done_shard_generations (run_old run) key)
                      =
                       Some listing
                        \<longrightarrow> retained \<subseteq>\<^sub>m listing)
         \<and> (\<forall>uuid. update = Updated_shard_generation uuid
                \<longrightarrow> Shard_generation uuid \<in> used_generations sys
                  \<and> (\<forall>listing. generation_entries
                                   (system_store (system_common sys))
                                   key
                                   (Shard_generation uuid)
                               =
                                Some listing
                                 \<longrightarrow> listing = retained)))"

lemma link_delete_retained_initial:
  assumes "system_initial sys"
  shows "link_delete_retained sys"
  using assms by (simp add: link_delete_retained_def system_initial_def delete_initial_def)


text \<open>
  The fresh generation of a rewritten shard is named by no entry and is not the master's copy while
  the delete runs: nothing but the delete's own publication can make it the copy.
\<close>

definition link_delete_unheld :: "system \<Rightarrow> bool"
  where "link_delete_unheld sys =
    (\<forall>run rewrite_map key retained blobs uuid.
       (system_delete sys = Some (Rewrite_shards run rewrite_map)
        \<or> (\<exists>new_data. system_delete sys
                       = Some (Delete_Snapshots_Contract.Await_publication run rewrite_map new_data)))
       \<longrightarrow> rewrite_map key = Some (Shard_rewritten (Updated_shard_generation uuid) retained blobs)
       \<longrightarrow> \<not> shard_held (system_sip sys) key (Shard_generation uuid))"

lemma link_delete_unheld_initial:
  assumes "system_initial sys"
  shows "link_delete_unheld sys"
  using assms by (simp add: link_delete_unheld_def system_initial_def delete_initial_def)

definition live_set_base :: "system \<Rightarrow> bool"
  where "live_set_base sys =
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
     \<and> link_snapshot_status_unique sys
     \<and> link_finalize_results sys
     \<and> link_finalize_data sys
     \<and> link_shard_copy sys
     \<and> link_data_wellformed sys
     \<and> link_generations_chosen sys
     \<and> link_store_typed sys
     \<and> link_handed_copy sys)"

lemma live_set_base_initial:
  assumes "system_initial sys"
  shows "live_set_base sys"
proof -
  from assms have "removal_records (system_removal sys) = Map.empty"
    by (simp add: system_initial_def system_removal.removal_initial_def)
  then show ?thesis
    by (simp add: live_set_base_def live_used_uuids_def live_fresh_snapshots_def
        live_root_blobs_def snapshot_links_initial[OF assms] live_delete_listed_initial[OF assms]
        live_publications_initial[OF assms] container_links_initial[OF assms]
        dropping_containers_initial[OF assms] link_records_active_initial[OF assms]
        live_minted_initial[OF assms] link_store_minted_initial[OF assms]
        link_runs_minted_initial[OF assms] link_restores_initial[OF assms]
        link_delete_targets_initial[OF assms] link_old_data_initial[OF assms]
        link_restore_rows_initial[OF assms] link_shard_blobs_initial[OF assms] link_snapshot_status_unique_initial[OF assms]
        link_finalize_results_initial[OF assms] link_finalize_data_initial[OF assms]
        link_shard_copy_initial[OF assms] link_data_wellformed_initial[OF assms]
        link_generations_chosen_initial[OF assms] link_store_typed_initial[OF assms]
        link_handed_copy_initial[OF assms])
qed

end
