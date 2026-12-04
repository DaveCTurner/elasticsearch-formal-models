theory System_Chosen_Generations_Flight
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
  | "shard_record_new (Clone_write_snapshot snapshot_id index shard history files) = {}"
  | "shard_record_new (Clone_write_generation snapshot_id index shard history files) = {}"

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
    write_generation_blob_def upload_data_blob_def write_shard_level_snapshot_blob_def report_shard_result_def fail_shard_snapshot_def fail_read_history_def fail_write_generation_def fail_upload_data_def fail_write_shard_level_snapshot_blob_def start_shard_clone_def write_clone_snapshot_blob_def write_clone_generation_blob_def fail_write_clone_snapshot_blob_def fail_write_clone_generation_blob_def abandon_shard_snapshot_def answer_shard_status_def
  by (elim disjE exE conjE) (auto simp: news_of_def shard_record_new_start split: option.splits)


subsection \<open>What a step does to the master's events and to the used generations\<close>

lemma system_step_sip_generations:
  assumes "system_step participants sys sys'" and "\<not> same_except_slot (system_sip sys) (system_sip sys')"
    and "\<not> restarted sys sys'"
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
    unfolding shard_snapshotter_step_def report_shard_result_def fail_shard_snapshot_def fail_read_history_def fail_write_generation_def fail_upload_data_def fail_write_shard_level_snapshot_blob_def start_shard_clone_def write_clone_snapshot_blob_def write_clone_generation_blob_def fail_write_clone_snapshot_blob_def fail_write_clone_generation_blob_def abandon_shard_snapshot_def answer_shard_status_def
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
qed (auto simp: same_except_slot_def restarted_def)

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

end
