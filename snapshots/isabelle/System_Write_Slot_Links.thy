theory System_Write_Slot_Links
  imports System_Entry_Links
begin

section \<open>The blobs a shard snapshot writes after the snapshot id\<close>

text \<open>
  The blobs a shard snapshot writes after the snapshot id, the cleanup lists that leave the finalize and the delete at the report, and the links that the finalize and the delete in flight hold the write slot and name a created snapshot (link_finalize_created, link_finalize_slot, link_delete_slot).
\<close>

text \<open>
  A shard snapshotter step writes a blob named after a snapshot only for a shard snapshot or a shard
  clone in flight, and only the shard-level @{text "snap-"} blob of that snapshot.
\<close>

lemma shard_step_new_snapshot_blob:
  assumes "shard_snapshotter_step records shared event records' shared'"
    and "shard_store shared' blob_name \<noteq> shard_store shared blob_name"
    and "blob_derived_snapshot blob_name = Some snapshot_id"
  shows "\<exists>index shard operation.
           records (index, shard) = Some operation
           \<and> shard_position_target operation = (snapshot_id, index, shard)
           \<and> blob_name = Shard_snapshot_blob index shard snapshot_id"
  using assms unfolding shard_snapshotter_step_def
proof (elim disjE conjE exE)
  assume "start_shard_snapshot records shared records' shared'"
  with assms(2) show ?thesis unfolding start_shard_snapshot_def by auto
next
  assume "read_shard_generation_blob records shared records' shared'"
  then obtain repository_store' response index shard previous where
    "(response, repository_store') \<in> read_blob (Shard_generation_blob index shard previous) (shard_store shared)"
    "shared' = shared\<lparr>shard_store := repository_store'\<rparr>"
    unfolding read_shard_generation_blob_def by blast
  with assms(2) show ?thesis by (auto dest: read_blob_store)
next
  assume "write_generation_blob records shared records' shared'"
  then obtain index shard new_generation content response repository_store' where
    written: "(Write_succeeded, repository_store') \<in> write_blob
                                                         False
                                                         (Shard_generation_blob
                                                              index
                                                              shard
                                                              new_generation)
                                                         content
                                                         (shard_store shared)"
    and "shard_store shared' = repository_store'"
    unfolding write_generation_blob_def by auto
  from write_blob_overwrite[OF written] \<open>shard_store shared' = repository_store'\<close> assms(2,3)
  show ?thesis by (auto split: if_splits)
next
  assume "upload_data_blob records shared records' shared'"
  then obtain index shard uuid response repository_store' where
    written: "(Write_succeeded, repository_store') \<in> write_blob
                                                         False
                                                         (Data_blob index shard uuid)
                                                         Data_content
                                                         (shard_store shared)"
    and "shard_store shared' = repository_store'"
    unfolding upload_data_blob_def by auto
  from write_blob_overwrite[OF written] \<open>shard_store shared' = repository_store'\<close> assms(2,3)
  show ?thesis by (auto split: if_splits)
next
  assume "write_shard_level_snapshot_blob records shared records' shared'"
  then obtain snapshot index shard new files response repository_store' history where
    current: "records (index, shard) = Some (Upload_data snapshot index shard new files {} history)"
    and written: "(Write_succeeded, repository_store') \<in> write_blob
                                                             False
                                                             (Shard_snapshot_blob
                                                                  index
                                                                  shard
                                                                  snapshot)
                                                             (Shard_snapshot_content files)
                                                             (shard_store shared)"
    and "shard_store shared' = repository_store'"
    unfolding write_shard_level_snapshot_blob_def by auto
  from write_blob_overwrite[OF written] \<open>shard_store shared' = repository_store'\<close> assms(2,3) current
  show ?thesis by (auto split: if_splits)
next
  assume "start_shard_clone records shared records' shared'"
  then have "shared' = shared" by (rule start_shard_clone_shared)
  with assms(2) show ?thesis by simp
next
  assume "write_clone_snapshot_blob records shared records' shared'"
  then obtain snapshot index shard files response repository_store' history where
    current: "records (index, shard) = Some (Clone_write_snapshot snapshot index shard history files)"
    and written: "(Write_succeeded, repository_store') \<in> write_blob
                                                             False
                                                             (Shard_snapshot_blob
                                                                  index
                                                                  shard
                                                                  snapshot)
                                                             (Shard_snapshot_content files)
                                                             (shard_store shared)"
    and "shard_store shared' = repository_store'"
    unfolding write_clone_snapshot_blob_def by auto
  from write_blob_overwrite[OF written] \<open>shard_store shared' = repository_store'\<close> assms(2,3) current
  show ?thesis by (auto split: if_splits)
next
  assume "write_clone_generation_blob records shared records' shared'"
  then obtain index shard new_generation content response repository_store' where
    written: "(Write_succeeded, repository_store') \<in> write_blob
                                                         False
                                                         (Shard_generation_blob
                                                              index
                                                              shard
                                                              new_generation)
                                                         content
                                                         (shard_store shared)"
    and "shard_store shared' = repository_store'"
    unfolding write_clone_generation_blob_def by auto
  from write_blob_overwrite[OF written] \<open>shard_store shared' = repository_store'\<close> assms(2,3)
  show ?thesis by (auto split: if_splits)
next
  fix snapshot index shard new
  assume "report_shard_result snapshot index shard new records shared records' shared'"
  with assms(2) show ?thesis unfolding report_shard_result_def by auto
next
  fix snapshot index shard
  assume "fail_shard_snapshot snapshot index shard records shared records' shared'"
  then show ?thesis unfolding fail_shard_snapshot_def
  proof (elim disjE)
    assume "fail_read_history snapshot index shard records shared records' shared'"
    with assms(2) show ?thesis unfolding fail_read_history_def answer_shard_status_def by auto
  next
    assume "fail_write_generation snapshot index shard records shared records' shared'"
    then obtain history new_generation reused new_files repository_store' where
      written: "(Write_failed, repository_store') \<in> write_blob
                                                        False
                                                        (Shard_generation_blob
                                                             index
                                                             shard
                                                             new_generation)
                                                        (Shard_generation_content (with_added_snapshot
                                                                                       history
                                                                                       (snapshot_name_of snapshot)
                                                                                       (reused \<union> new_files)))
                                                        (shard_store shared)"
      and "shared' = answer_shard_status
                         snapshot
                         index
                         shard
                         (shared\<lparr>
                           shard_store    := repository_store',
                           chosen_uuids   := chosen_uuids shared \<union> insert new_generation (data_file_uuid ` new_files),
                           overwrote_blob := (overwrote_blob shared
                                              \<or> shard_store shared (Shard_generation_blob
                                                                        index
                                                                        shard
                                                                        new_generation) \<noteq> None)
                         \<rparr>)"
      unfolding fail_write_generation_def by blast
    then have store': "shard_store shared' = repository_store'" by (simp add: answer_shard_status_def)
    from failed_write_frame[OF written] store' assms(2,3)
    show ?thesis by (auto split: if_splits)
  next
    assume "fail_upload_data snapshot index shard records shared records' shared'"
    then obtain new_generation files outstanding history file_uuid repository_store' where
      written: "(Write_failed, repository_store') \<in> write_blob
                                                        False
                                                        (Data_blob index shard file_uuid)
                                                        Data_content
                                                        (shard_store shared)"
      and "shared' = answer_shard_status
                         snapshot
                         index
                         shard
                         (shared\<lparr>
                           shard_store    := repository_store',
                           overwrote_blob := (overwrote_blob shared
                                              \<or> shard_store shared (Data_blob index shard file_uuid) \<noteq> None)
                         \<rparr>)"
      unfolding fail_upload_data_def by blast
    then have store': "shard_store shared' = repository_store'" by (simp add: answer_shard_status_def)
    from failed_write_frame[OF written] store' assms(2,3)
    show ?thesis by (auto split: if_splits)
  next
    assume "fail_write_shard_level_snapshot_blob
                snapshot
                index
                shard
                records
                shared
                records'
                shared'"
    then obtain new_generation files history repository_store' where
      current: "records (index, shard) = Some (Upload_data
                                                   snapshot
                                                   index
                                                   shard
                                                   new_generation
                                                   files
                                                   {}
                                                   history)"
      and written: "(Write_failed, repository_store') \<in> write_blob
                                                            False
                                                            (Shard_snapshot_blob
                                                                 index
                                                                 shard
                                                                 snapshot)
                                                            (Shard_snapshot_content files)
                                                            (shard_store shared)"
      and "shared' = answer_shard_status
                         snapshot
                         index
                         shard
                         (shared\<lparr>
                           shard_store    := repository_store',
                           overwrote_blob := (overwrote_blob shared
                                              \<or> shard_store shared (Shard_snapshot_blob
                                                                        index
                                                                        shard
                                                                        snapshot) \<noteq> None)
                         \<rparr>)"
      unfolding fail_write_shard_level_snapshot_blob_def by blast
    then have store': "shard_store shared' = repository_store'" by (simp add: answer_shard_status_def)
    from failed_write_frame[OF written] store' assms(2,3) current
    show ?thesis by (auto split: if_splits)
  next
    assume "fail_write_clone_snapshot_blob snapshot index shard records shared records' shared'"
    then obtain history files repository_store' where
      current: "records (index, shard) = Some (Clone_write_snapshot
                                                   snapshot
                                                   index
                                                   shard
                                                   history
                                                   files)"
      and written: "(Write_failed, repository_store') \<in> write_blob
                                                            False
                                                            (Shard_snapshot_blob
                                                                 index
                                                                 shard
                                                                 snapshot)
                                                            (Shard_snapshot_content files)
                                                            (shard_store shared)"
      and "shared' = answer_shard_status
                         snapshot
                         index
                         shard
                         (shared\<lparr>
                           shard_store    := repository_store',
                           overwrote_blob := (overwrote_blob shared
                                              \<or> shard_store shared (Shard_snapshot_blob
                                                                        index
                                                                        shard
                                                                        snapshot) \<noteq> None)
                         \<rparr>)"
      unfolding fail_write_clone_snapshot_blob_def by blast
    then have store': "shard_store shared' = repository_store'" by (simp add: answer_shard_status_def)
    from failed_write_frame[OF written] store' assms(2,3) current
    show ?thesis by (auto split: if_splits)
  next
    assume "fail_write_clone_generation_blob snapshot index shard records shared records' shared'"
    then obtain history files new_generation repository_store' where
      written: "(Write_failed, repository_store') \<in> write_blob
                                                        False
                                                        (Shard_generation_blob
                                                             index
                                                             shard
                                                             new_generation)
                                                        (Shard_generation_content (with_added_snapshot
                                                                                       history
                                                                                       (snapshot_name_of snapshot)
                                                                                       files))
                                                        (shard_store shared)"
      and "shared' = answer_shard_status
                         snapshot
                         index
                         shard
                         (shared\<lparr>
                           shard_store    := repository_store',
                           chosen_uuids   := insert new_generation (chosen_uuids shared),
                           overwrote_blob := (overwrote_blob shared
                                              \<or> shard_store shared (Shard_generation_blob
                                                                        index
                                                                        shard
                                                                        new_generation) \<noteq> None)
                         \<rparr>)"
      unfolding fail_write_clone_generation_blob_def by blast
    then have store': "shard_store shared' = repository_store'" by (simp add: answer_shard_status_def)
    from failed_write_frame[OF written] store' assms(2,3)
    show ?thesis by (auto split: if_splits)
  next
    assume "abandon_shard_snapshot snapshot index shard records shared records' shared'"
    with assms(2) show ?thesis unfolding abandon_shard_snapshot_def answer_shard_status_def by auto
  qed
qed

subsection \<open>The cleanup lists leave the finalize and the delete at the report\<close>

text \<open>
  The finalize and the delete reach the position that emits their list only by reporting to the
  master, with the generation they published.
\<close>

lemma finalizer_step_emit:
  assumes "finalizer_step local shared event local' shared'"
    and "local' = Some (Emit_cleanup_list
                            snapshot_id
                            expected
                            existing
                            new_data
                            published
                            cleanup_list)"
  shows "(\<exists>expected_before existing_before new_before.
             local = Some (Finalizer_Contract.Await_publication
                               snapshot_id
                               expected_before
                               existing_before
                               new_before))
         \<and> event = Some (Root_published (Published published))"
  using assms(1,2)
  by (auto simp: finalizer_step_def finalize_read_existing_data_def
      finalize_write_metadata_blob_def finalize_start_def finalize_send_write_index_gen_def
      finalize_receive_published_def finalize_emit_cleanup_list_def)

lemma finalizer_step_cleanup_emitted:
  assumes "finalizer_step local shared (Some (Cleanup_emitted (Cleanup_list blobs))) local' shared'"
  shows "\<exists>snapshot_id expected existing new_data published.
           local = Some (Emit_cleanup_list snapshot_id expected existing new_data published blobs)"
  using assms
  by (auto simp: finalizer_step_def finalize_emit_cleanup_list_def)

lemma delete_step_emit:
  assumes "delete_step local shared event local' shared'"
    and "local' = Some (Emit_removal_list run rewrite_map new_data published removals)"
  shows "local = Some (Report_deleted run rewrite_map new_data published removals)
         \<and> (\<exists>shard_generations. event = Some (Delete_reported (Delete_done published shard_generations)))"
  using assms
  by (auto simp: delete_step_def delete_report_done_def delete_list_root_blobs_def
      delete_read_old_data_def delete_list_index_containers_def delete_list_shard_def
      delete_read_shard_generation_def delete_write_shard_generation_def delete_start_def
      delete_send_write_index_gen_def delete_receive_published_def delete_emit_removal_list_def)

lemma delete_step_removal_emitted:
  assumes "delete_step
               local
               shared
               (Some (Removal_emitted (Delete_cleanup_list blobs containers)))
               local'
               shared'"
  shows "\<exists>run rewrite_map new_data published.
           local = Some (Emit_removal_list run rewrite_map new_data published (blobs, containers))"
  using assms
  by (auto simp: delete_step_def delete_emit_removal_list_def)

subsection \<open>The write slot, the finalize and the delete\<close>

text \<open>
  The snapshot a finalize is for, and whether it has been reported to the master (the position that
  emits the list).
\<close>

primrec finalize_position_snapshot :: "finalize_position \<Rightarrow> snapshot_id"
  where "finalize_position_snapshot (Read_existing_data snapshot_id results expected) = snapshot_id"
  | "finalize_position_snapshot (Write_snapshot_metadata
                                     snapshot_id
                                     results
                                     expected
                                     existing
                                     metas
                                     outstanding)
     =
      snapshot_id"
  | "finalize_position_snapshot (Finalizer_Contract.Await_publication
                                     snapshot_id
                                     expected
                                     existing
                                     new_data)
     =
      snapshot_id"
  | "finalize_position_snapshot (Emit_cleanup_list
                                     snapshot_id
                                     expected
                                     existing
                                     new_data
                                     published
                                     cleanup_list)
     =
      snapshot_id"

lemma finalizer_fault_step_failure_position:
  assumes "finalizer_fault_step
               local
               shared
               (Some (Finalize_failure_reported failed_snapshot))
               local'
               shared'"
  shows "\<exists>position. local = Some position \<and> finalize_position_snapshot position = failed_snapshot"
  using assms unfolding finalizer_fault_step_def finalizer_step_def finalize_read_existing_data_def
    finalize_write_metadata_blob_def finalize_start_def finalize_send_write_index_gen_def
    finalize_receive_published_def finalize_emit_cleanup_list_def
    finalize_write_metadata_blob_failed_def finalize_receive_publish_failed_def
  by auto

primrec finalize_position_emitting :: "finalize_position \<Rightarrow> bool"
  where "finalize_position_emitting (Read_existing_data snapshot_id results expected) = False"
  | "finalize_position_emitting (Write_snapshot_metadata
                                     snapshot_id
                                     results
                                     expected
                                     existing
                                     metas
                                     outstanding)
     =
      False"
  | "finalize_position_emitting (Finalizer_Contract.Await_publication
                                     snapshot_id
                                     expected
                                     existing
                                     new_data)
     =
      False"
  | "finalize_position_emitting (Emit_cleanup_list
                                     snapshot_id
                                     expected
                                     existing
                                     new_data
                                     published
                                     cleanup_list)
     =
      True"

primrec delete_position_emitting :: "delete_position \<Rightarrow> bool"
  where "delete_position_emitting (List_root_blobs targets expected) = False"
  | "delete_position_emitting (Read_old_data targets expected root_blobs) = False"
  | "delete_position_emitting (List_index_containers targets expected root_blobs old) = False"
  | "delete_position_emitting (Rewrite_shards run rewrite_map) = False"
  | "delete_position_emitting (Delete_Snapshots_Contract.Await_publication run rewrite_map new_data) = False"
  | "delete_position_emitting (Report_deleted run rewrite_map new_data published removals) = False"
  | "delete_position_emitting (Emit_removal_list run rewrite_map new_data published removals) = True"

lemma finalizer_step_position:
  assumes "finalizer_step local shared event local' shared'" and "local' = Some position'"
  shows "(\<exists>position. local = Some position
                     \<and> finalize_position_snapshot position = finalize_position_snapshot position'
                     \<and> (\<not> finalize_position_emitting position' \<longrightarrow> \<not> finalize_position_emitting position)
                     \<and> (\<forall>request. event \<noteq> Some (Finalize_requested request)))
         \<or> (\<exists>expected request_results. event = Some (Finalize_requested (Finalize_start
                                                                             (finalize_position_snapshot position')
                                                                             expected
                                                                             request_results))
                                       \<and> \<not> finalize_position_emitting position')"
  using assms
  by (auto simp: finalizer_step_def finalize_read_existing_data_def finalize_write_metadata_blob_def
      finalize_start_def finalize_send_write_index_gen_def finalize_receive_published_def
      finalize_emit_cleanup_list_def)

lemma delete_step_position:
  assumes "delete_step local shared event local' shared'" and "local' = Some position'"
    and "\<not> delete_position_emitting position'"
  shows "(\<exists>position. local = Some position \<and> \<not> delete_position_emitting position)
         \<or> (\<exists>targets expected. event = Some (Delete_requested (Delete_start targets expected)))"
  using assms
  by (auto simp: delete_step_def delete_list_root_blobs_def delete_read_old_data_def
      delete_list_index_containers_def delete_list_shard_def delete_read_shard_generation_def
      delete_write_shard_generation_def delete_start_def delete_send_write_index_gen_def
      delete_receive_published_def delete_report_done_def delete_emit_removal_list_def)

lemma sip_step_finalize_request_entry:
  assumes "sip_step
               state
               (Some (Send_finalize_request (Finalize_start snapshot_id expected request_results)))
               state'"
  shows "snapshot_id \<in> entry_snapshots state"
  using assms by (cases rule: sip_step.cases) (auto simp: entry_snapshots_def)

lemma sip_step_finalize_done_removes:
  assumes "distinct_snapshots state"
    and "sip_step
             state
             (Some (Receive_finalize_response (Finalize_done snapshot_id published)))
             state'"
  shows "snapshot_id \<notin> entry_snapshots state'"
  using assms(2)
proof (cases rule: sip_step.cases)
  case (finalize_snapshot_done before entry after)
  with assms(1) show ?thesis
    by (auto simp: distinct_snapshots_def entry_snapshots_map finalize_snapshot_state_def Let_def
        rebase_entries_snapshots comp_def rewrite_generations_snapshot)
qed

lemma sip_step_finalize_failed_removes:
  assumes "distinct_snapshots state"
    and "sip_step state (Some (Receive_finalize_response (Finalize_failed snapshot_id))) state'"
  shows "snapshot_id \<notin> entry_snapshots state'"
  using assms(2)
proof (cases rule: sip_step.cases)
  case (finalize_snapshot_failed expected before entry after)
  with assms(1) show ?thesis
    by (auto simp: distinct_snapshots_def entry_snapshots_map finalize_snapshot_state_def Let_def
        rebase_entries_snapshots comp_def rewrite_generations_snapshot)
qed

subsection \<open>The finalize in flight is for a created snapshot\<close>

definition link_finalize_created :: "system \<Rightarrow> bool"
  where "link_finalize_created sys =
    (\<forall>position. system_finalize sys = Some position
       \<longrightarrow> finalize_position_snapshot position \<in> system_created sys)"

lemma link_finalize_created_initial:
  assumes "system_initial sys"
  shows "link_finalize_created sys"
  using assms by (simp add: link_finalize_created_def system_initial_def finalizer_initial_def)

lemma link_finalize_created_step:
  assumes "live_entries_created sys" and "link_finalize_created sys"
    and "system_step participants sys sys'"
  shows "link_finalize_created sys'"
proof -
  from system_step_sip_created[OF assms(3)] have grows: "system_created sys \<subseteq> system_created sys'"
    by auto
  show ?thesis
    unfolding link_finalize_created_def
  proof (intro allI impI)
    fix position'
    assume new: "system_finalize sys' = Some position'"
    show "finalize_position_snapshot position' \<in> system_created sys'"
    proof (cases "Finalize_component \<in> participants")
      case False
      with assms(3) new have "system_finalize sys = Some position'"
        using system_step_frame_locals by auto
      with assms(2) grows show ?thesis by (auto simp: link_finalize_created_def)
    next
      case True
      from assms(3) True new show ?thesis
      proof (cases rule: system_step.cases)
        case (finalize_write_failed snapshot_id finalize_after shared_after sip_after)
        then have "finalize_after = None" using finalizer_fault_step_failure_ends by blast
        with finalize_write_failed new show ?thesis by simp
        next
          case (root_fail_answer_finalize root_after snapshot_id expected existing new_data finalize_after sip_after)
          then have "finalize_after = None" using finalizer_fault_step_publish_failed by blast
          with root_fail_answer_finalize new show ?thesis by simp
      next
        case (finalize_request request sip_after finalize_after)
        from finalize_request have sstep: "sip_step
                                               (system_sip sys)
                                               (Some (Send_finalize_request request))
                                               sip_after"
          and fstep: "finalizer_step
                          (system_finalize sys)
                          (finalize_view (system_common sys))
                          (Some (Finalize_requested request))
                          finalize_after
                          (finalize_view (system_common sys))"
          and eq: "sys' = sys\<lparr>system_sip := sip_after, system_finalize := finalize_after\<rparr>"
          by blast+
        from new eq have after: "finalize_after = Some position'" by simp
        from fstep after have origin: "(\<exists>position. system_finalize sys = Some position
                                                   \<and> finalize_position_snapshot position = finalize_position_snapshot position')
                                       \<or> (\<exists>expected request_results. Some (Finalize_requested request) = Some (Finalize_requested
                                             (Finalize_start
                                                  (finalize_position_snapshot position')
                                                  expected
                                                  request_results)))"
          using finalizer_step_position by blast
        show ?thesis
        proof (cases request)
          case (Finalize_start snapshot_id expected request_results)
          from sip_step_finalize_request_entry[OF sstep[unfolded Finalize_start]] assms(1)
          have created: "snapshot_id \<in> system_created sys" by (auto simp: live_entries_created_def)
          from origin Finalize_start assms(2) created grows
          show ?thesis
            by (auto simp: link_finalize_created_def)
        qed
      qed (use assms(2) grows new in \<open>auto dest: finalizer_step_position simp: link_finalize_created_def\<close>)
    qed
  qed
qed

lemma sip_step_finalizing_stays:
  assumes "sip_step state event state'" and "write_task state = Write_finalizing snapshot_id expected"
  shows "write_task state' = write_task state
         \<or> (\<exists>published. event = Some (Receive_finalize_response (Finalize_done snapshot_id published)))
         \<or> event = Some (Receive_finalize_response (Finalize_failed snapshot_id))"
  using assms
  by (cases rule: sip_step.cases)
     (auto simp: finalize_snapshot_state_def finish_delete_state_def fail_delete_state_def Let_def)

lemma sip_step_publish_delete_slot:
  assumes "sip_step state (Some (Receive_delete_published published news)) state'"
  shows "\<exists>expected. write_task state' = Write_deleting expected"
  using assms by (cases rule: sip_step.cases) (auto simp: publish_delete_state_def Let_def)

lemma sip_step_deleting_stays:
  assumes "sip_step state event state'" and "write_task state = Write_deleting expected"
  shows "write_task state' = write_task state
         \<or> (\<exists>published reported_shards. event = Some (Receive_delete_published published reported_shards)
                                        \<and> write_task state' = Write_deleting published)
         \<or> (\<exists>published. event = Some (Receive_delete_done published))
         \<or> event = Some Receive_delete_failed"
  using assms
  by (cases rule: sip_step.cases)
     (auto simp: finalize_snapshot_state_def publish_delete_state_def finish_delete_state_def fail_delete_state_def
         fail_delete_state_def Let_def)

lemma sip_step_finalize_request_slot:
  assumes "sip_step
               state
               (Some (Send_finalize_request (Finalize_start snapshot_id expected request_results)))
               state'"
  shows "write_task state' = Write_finalizing snapshot_id expected"
  using assms by (cases rule: sip_step.cases) auto

lemma sip_step_delete_request_slot:
  assumes "sip_step state (Some (Send_delete_request (Delete_start targets expected))) state'"
  shows "write_task state' = Write_deleting expected"
  using assms by (cases rule: sip_step.cases) auto

subsection \<open>The write slot holds the finalize or the delete in flight\<close>

text \<open>
  A finalize that has not reported to the master holds the write slot for its snapshot, and a
  finalize that has reported is for a snapshot that has left the entries. A delete that has not
  reported holds the slot.
\<close>

definition link_finalize_slot :: "system \<Rightarrow> bool"
  where "link_finalize_slot sys =
    (\<forall>position. system_finalize sys = Some position
       \<longrightarrow> (if finalize_position_emitting position
            then finalize_position_snapshot position \<notin> entry_snapshots (system_sip sys)
            else \<exists>expected. write_task (system_sip sys)
                          = Write_finalizing (finalize_position_snapshot position) expected))"

definition link_delete_slot :: "system \<Rightarrow> bool"
  where "link_delete_slot sys =
    (\<forall>position. system_delete sys = Some position \<longrightarrow> \<not> delete_position_emitting position
       \<longrightarrow> (\<exists>expected. write_task (system_sip sys) = Write_deleting expected))"

lemma link_slots_initial:
  assumes "system_initial sys"
  shows "link_finalize_slot sys" and "link_delete_slot sys"
  using assms
  by (simp_all add: link_finalize_slot_def link_delete_slot_def system_initial_def finalizer_initial_def
      delete_initial_def)

lemma system_step_sip_events:
  assumes "system_step participants sys sys'"
  shows "(system_sip sys' = system_sip sys \<and> system_created sys' = system_created sys)
         \<or> (\<exists>event. sip_step (system_sip sys) event (system_sip sys')
                    \<and> system_created sys' = system_created sys \<union> event_snapshots event
                    \<and> event_snapshots event \<inter> system_created sys = {}
                    \<and> (\<forall>snapshot_id expected request_results. event = Some (Send_finalize_request (Finalize_start
                                                                                                       snapshot_id
                                                                                                       expected
                                                                                                       request_results))
                         \<longrightarrow> Finalize_component \<in> participants)
                    \<and> (\<forall>snapshot_id published. event = Some (Receive_finalize_response
                                                          (Finalize_done snapshot_id published))
                         \<longrightarrow> Finalize_component \<in> participants)
                    \<and> (\<forall>targets expected. event = Some (Send_delete_request (Delete_start targets expected))
                         \<longrightarrow> Delete_component \<in> participants)
                    \<and> (\<forall>published reported_shards. event = Some (Receive_delete_published published reported_shards)
                         \<longrightarrow> Delete_component \<in> participants)
                    \<and> (\<forall>published. event = Some (Receive_delete_done published)
                         \<longrightarrow> Delete_component \<in> participants)
                    \<and> (\<forall>snapshot_id. event = Some (Receive_finalize_response (Finalize_failed snapshot_id))
                         \<longrightarrow> Finalize_component \<in> participants)
                    \<and> (event = Some Receive_delete_failed \<longrightarrow> Delete_component \<in> participants))
         \<or> (system_takeover sys sys' \<and> system_created sys' = system_created sys
             \<and> Finalize_component \<in> participants \<and> Delete_component \<in> participants)"
  using assms
  by (cases rule: system_step.cases)
     (auto simp: event_snapshots_def sip_local_event_def system_takeover_def)

lemma finalizer_step_emitting:
  assumes "finalizer_step local shared event local' shared'" and "local' = Some position'"
    and "finalize_position_emitting position'"
  shows "\<exists>published. event = Some (Root_published (Published published))"
proof (cases position')
  case (Emit_cleanup_list snapshot_id expected existing new_data published cleanup_list)
  with finalizer_step_emit[OF assms(1)] assms(2) show ?thesis by auto
qed (use assms(3) in auto)

lemma link_finalize_slot_step:
  assumes "system_guarantee sys" and "link_finalize_created sys" and "link_finalize_slot sys"
    and "system_step participants sys sys'"
  shows "link_finalize_slot sys'"
proof (cases "Finalize_component \<in> participants")
  case False
  from assms(4) False have same_finalize: "system_finalize sys' = system_finalize sys"
    using system_step_frame_locals by auto
  show ?thesis
    unfolding link_finalize_slot_def
  proof (intro allI impI)
    fix position
    assume position: "system_finalize sys' = Some position"
    with same_finalize have old: "system_finalize sys = Some position" by simp
    from assms(3) old have slot: "if finalize_position_emitting position
          then finalize_position_snapshot position \<notin> entry_snapshots (system_sip sys)
          else \<exists>expected. write_task (system_sip sys)
                        = Write_finalizing (finalize_position_snapshot position) expected"
      by (simp add: link_finalize_slot_def)
    from assms(2) old have created: "finalize_position_snapshot position \<in> system_created sys"
      by (simp add: link_finalize_created_def)
    from system_step_sip_events[OF assms(4)] show
      "if finalize_position_emitting position
       then finalize_position_snapshot position \<notin> entry_snapshots (system_sip sys')
       else \<exists>expected. write_task (system_sip sys')
                      = Write_finalizing (finalize_position_snapshot position) expected"
    proof (elim disjE)
      assume "system_sip sys' = system_sip sys \<and> system_created sys' = system_created sys"
      with slot show ?thesis by simp
    next
      assume "\<exists>event. sip_step (system_sip sys) event (system_sip sys')
                      \<and> system_created sys' = system_created sys \<union> event_snapshots event
                      \<and> event_snapshots event \<inter> system_created sys = {}
                      \<and> (\<forall>snapshot_id expected request_results. event = Some (Send_finalize_request (Finalize_start
                                                                                                         snapshot_id
                                                                                                         expected
                                                                                                         request_results))
                           \<longrightarrow> Finalize_component \<in> participants)
                      \<and> (\<forall>snapshot_id published. event = Some (Receive_finalize_response
                                                            (Finalize_done snapshot_id published))
                           \<longrightarrow> Finalize_component \<in> participants)
                      \<and> (\<forall>targets expected. event = Some (Send_delete_request (Delete_start targets expected))
                           \<longrightarrow> Delete_component \<in> participants)
                      \<and> (\<forall>published reported_shards. event = Some (Receive_delete_published published reported_shards)
                           \<longrightarrow> Delete_component \<in> participants)
                      \<and> (\<forall>published. event = Some (Receive_delete_done published)
                           \<longrightarrow> Delete_component \<in> participants)
                      \<and> (\<forall>snapshot_id. event = Some (Receive_finalize_response (Finalize_failed snapshot_id))
                           \<longrightarrow> Finalize_component \<in> participants)
                      \<and> (event = Some Receive_delete_failed \<longrightarrow> Delete_component \<in> participants)"
      then obtain event where step: "sip_step (system_sip sys) event (system_sip sys')"
        and fresh: "event_snapshots event \<inter> system_created sys = {}"
        and no_finalize: "\<And>published. event \<noteq> Some (Receive_finalize_response
                                            (Finalize_done (finalize_position_snapshot position) published))"
        and no_failed: "event \<noteq> Some (Receive_finalize_response
                                            (Finalize_failed (finalize_position_snapshot position)))"
        using False by metis
      show ?thesis
      proof (cases "finalize_position_emitting position")
        case True
        from slot True have absent: "finalize_position_snapshot position \<notin> entry_snapshots (system_sip sys)"
          by simp
        from sip_step_entry_snapshots[OF step] fresh created absent
        show ?thesis
          using True by (auto split: option.splits sip_event.splits simp: event_snapshots_def)
      next
        case not_emitting: False
        from slot not_emitting obtain expected where
          wt: "write_task (system_sip sys) = Write_finalizing (finalize_position_snapshot position) expected"
          by auto
        from sip_step_finalizing_stays[OF step wt] no_finalize no_failed not_emitting wt
        show ?thesis by auto
      qed
    next
      assume "system_takeover sys sys' \<and> system_created sys' = system_created sys
              \<and> Finalize_component \<in> participants \<and> Delete_component \<in> participants"
      with False show ?thesis by simp
    qed
  qed
next
  case True
  from assms(1) have distinct: "distinct_snapshots (system_sip sys)"
    by (simp add: system_guarantee_def sip_guarantee_def)
  show ?thesis
    unfolding link_finalize_slot_def
  proof (intro allI impI)
    fix position'
    assume new: "system_finalize sys' = Some position'"
    have internal: "\<And>shared1 event shared2 finalize_after.
        finalizer_step (system_finalize sys) shared1 event finalize_after shared2
        \<Longrightarrow> finalize_after = Some position'
        \<Longrightarrow> (\<forall>request. event \<noteq> Some (Finalize_requested request))
        \<Longrightarrow> (\<forall>reported. event \<noteq> Some (Root_published reported))
        \<Longrightarrow> \<not> finalize_position_emitting position'
          \<and> (\<exists>expected. write_task (system_sip sys)
                        = Write_finalizing (finalize_position_snapshot position') expected)"
    proof -
      fix shared1 event shared2 finalize_after
      assume step: "finalizer_step (system_finalize sys) shared1 event finalize_after shared2"
        and after: "finalize_after = Some position'"
        and no_request: "\<forall>request. event \<noteq> Some (Finalize_requested request)"
        and no_report: "\<forall>reported. event \<noteq> Some (Root_published reported)"
      from finalizer_step_position[OF step after] no_request
      obtain position where
        old: "system_finalize sys = Some position"
        and snap: "finalize_position_snapshot position = finalize_position_snapshot position'"
        and keep: "\<not> finalize_position_emitting position' \<longrightarrow> \<not> finalize_position_emitting position"
        by blast
      have not_emitting: "\<not> finalize_position_emitting position'"
      proof
        assume "finalize_position_emitting position'"
        from finalizer_step_emitting[OF step after this] no_report
        show False by auto
      qed
      with keep have "\<not> finalize_position_emitting position" by simp
      with assms(3) old snap show "\<not> finalize_position_emitting position'
                                   \<and> (\<exists>expected. write_task (system_sip sys)
                                                 = Write_finalizing (finalize_position_snapshot position') expected)"
        using not_emitting by (auto simp: link_finalize_slot_def)
    qed
    from assms(4) True new show "if finalize_position_emitting position'
        then finalize_position_snapshot position' \<notin> entry_snapshots (system_sip sys')
        else \<exists>expected. write_task (system_sip sys')
                       = Write_finalizing (finalize_position_snapshot position') expected"
    proof (cases rule: system_step.cases)
      case (finalize_alone finalize_after shared_after)
      with internal new show ?thesis by auto
    next
      case (root_request_finalize request finalize_after root_after)
      with internal new show ?thesis by auto
    next
      case (finalize_request request sip_after finalize_after)
      from finalize_request have sstep: "sip_step
                                             (system_sip sys)
                                             (Some (Send_finalize_request request))
                                             sip_after"
        and fstep: "finalizer_step
                        (system_finalize sys)
                        (finalize_view (system_common sys))
                        (Some (Finalize_requested request))
                        finalize_after
                        (finalize_view (system_common sys))"
        and eq: "sys' = sys\<lparr>system_sip := sip_after, system_finalize := finalize_after\<rparr>"
        by blast+
      from new eq have after: "finalize_after = Some position'" by simp
      from finalizer_step_position[OF fstep after]
      obtain expected request_results where
        req: "request
              = Finalize_start (finalize_position_snapshot position') expected request_results"
        and not_emitting: "\<not> finalize_position_emitting position'"
        by auto
      from sip_step_finalize_request_slot[OF sstep[unfolded req]] eq not_emitting
      show ?thesis by simp
    next
      case (root_publish_finalize new_generation root_after shared_after snapshot_id expected existing new_data
          finalize_after sip_after)
      from root_publish_finalize have sstep: "sip_step
                                                  (system_sip sys)
                                                  (Some (Receive_finalize_response (Finalize_done snapshot_id new_generation)))
                                                  sip_after"
        and fstep: "finalizer_step
                        (system_finalize sys)
                        (finalize_view (system_common sys))
                        (Some (Root_published (Published new_generation)))
                        finalize_after
                        (finalize_view (system_common sys))"
        and eq: "sys' = sys\<lparr>
          system_root     := root_after,
          system_finalize := finalize_after,
          system_sip      := sip_after,
          system_common   := root_inject shared_after (system_common sys)
        \<rparr>"
        by blast+
      from new eq have after: "finalize_after = Some position'" by simp
      from fstep after root_publish_finalize(3) have emitting: "finalize_position_emitting position'
                                                                \<and> finalize_position_snapshot position' = snapshot_id"
        by (auto simp: finalizer_step_def finalize_receive_published_def)
      from sip_step_finalize_done_removes[OF distinct sstep] emitting eq
      show ?thesis
        by simp
    next
      case (finalize_list request finalize_after removal_after)
      from finalize_list have fstep: "finalizer_step
                                          (system_finalize sys)
                                          (finalize_view (system_common sys))
                                          (Some (Cleanup_emitted request))
                                          finalize_after
                                          (finalize_view (system_common sys))"
        and eq: "sys' = sys\<lparr>system_finalize := finalize_after, system_removal := removal_after\<rparr>"
        by blast+
      from new eq have "finalize_after = Some position'" by simp
      with fstep show ?thesis
        by (cases request) (auto simp: finalizer_step_def finalize_emit_cleanup_list_def)
    next
      case (finalize_write_failed snapshot_id finalize_after shared_after sip_after)
      then have "finalize_after = None" using finalizer_fault_step_failure_ends by blast
      with finalize_write_failed new show ?thesis by simp
      next
        case (root_fail_answer_finalize root_after snapshot_id expected existing new_data finalize_after sip_after)
        then have "finalize_after = None" using finalizer_fault_step_publish_failed by blast
        with root_fail_answer_finalize new show ?thesis by simp
    qed auto
  qed
qed

lemma link_delete_slot_step:
  assumes "link_delete_slot sys" and "system_step participants sys sys'"
  shows "link_delete_slot sys'"
proof (cases "Delete_component \<in> participants")
  case False
  from assms(2) False have same_delete: "system_delete sys' = system_delete sys"
    using system_step_frame_locals by auto
  show ?thesis
    unfolding link_delete_slot_def
  proof (intro allI impI)
    fix position
    assume position: "system_delete sys' = Some position" and not_emitting: "\<not> delete_position_emitting position"
    with same_delete have old: "system_delete sys = Some position" by simp
    from assms(1) old not_emitting obtain expected where wt: "write_task (system_sip sys) = Write_deleting expected"
      by (auto simp: link_delete_slot_def)
    from system_step_sip_events[OF assms(2)] show "\<exists>expected. write_task (system_sip sys') = Write_deleting expected"
    proof (elim disjE)
      assume "system_sip sys' = system_sip sys \<and> system_created sys' = system_created sys"
      with wt show ?thesis by simp
    next
      assume "\<exists>event. sip_step (system_sip sys) event (system_sip sys')
                      \<and> system_created sys' = system_created sys \<union> event_snapshots event
                      \<and> event_snapshots event \<inter> system_created sys = {}
                      \<and> (\<forall>snapshot_id expected request_results. event = Some (Send_finalize_request (Finalize_start
                                                                                                         snapshot_id
                                                                                                         expected
                                                                                                         request_results))
                           \<longrightarrow> Finalize_component \<in> participants)
                      \<and> (\<forall>snapshot_id published. event = Some (Receive_finalize_response
                                                            (Finalize_done snapshot_id published))
                           \<longrightarrow> Finalize_component \<in> participants)
                      \<and> (\<forall>targets expected. event = Some (Send_delete_request (Delete_start targets expected))
                           \<longrightarrow> Delete_component \<in> participants)
                      \<and> (\<forall>published reported_shards. event = Some (Receive_delete_published published reported_shards)
                           \<longrightarrow> Delete_component \<in> participants)
                      \<and> (\<forall>published. event = Some (Receive_delete_done published)
                           \<longrightarrow> Delete_component \<in> participants)
                      \<and> (\<forall>snapshot_id. event = Some (Receive_finalize_response (Finalize_failed snapshot_id))
                           \<longrightarrow> Finalize_component \<in> participants)
                      \<and> (event = Some Receive_delete_failed \<longrightarrow> Delete_component \<in> participants)"
      then obtain event where step: "sip_step (system_sip sys) event (system_sip sys')"
        and no_done: "\<And>published. event \<noteq> Some (Receive_delete_done published)"
        and no_failed: "event \<noteq> Some Receive_delete_failed"
        using False by blast
      from sip_step_deleting_stays[OF step wt] no_done no_failed wt
      show ?thesis by auto
    next
      assume "system_takeover sys sys' \<and> system_created sys' = system_created sys
              \<and> Finalize_component \<in> participants \<and> Delete_component \<in> participants"
      with False show ?thesis by simp
    qed
  qed
next
  case True
  show ?thesis
    unfolding link_delete_slot_def
  proof (intro allI impI)
    fix position'
    assume new: "system_delete sys' = Some position'" and not_emitting: "\<not> delete_position_emitting position'"
    have internal: "\<And>shared1 event shared2 delete_after.
        delete_step (system_delete sys) shared1 event delete_after shared2
        \<Longrightarrow> delete_after = Some position'
        \<Longrightarrow> (\<forall>targets expected. event \<noteq> Some (Delete_requested (Delete_start targets expected)))
        \<Longrightarrow> \<exists>expected. write_task (system_sip sys) = Write_deleting expected"
    proof -
      fix shared1 event shared2 delete_after
      assume step: "delete_step (system_delete sys) shared1 event delete_after shared2"
        and after: "delete_after = Some position'"
        and no_request: "\<forall>targets expected. event \<noteq> Some (Delete_requested (Delete_start targets expected))"
      from delete_step_position[OF step after not_emitting] no_request
      obtain position where
        "system_delete sys = Some position" "\<not> delete_position_emitting position" by blast
      with assms(1) show "\<exists>expected. write_task (system_sip sys) = Write_deleting expected"
        by (auto simp: link_delete_slot_def)
    qed
    from assms(2) True new show "\<exists>expected. write_task (system_sip sys') = Write_deleting expected"
    proof (cases rule: system_step.cases)
      case (delete_alone delete_after shared_after)
      with internal new show ?thesis by auto
    next
      case (root_request_delete request delete_after root_after)
      with internal new show ?thesis by auto
    next
      case (root_publish_delete publish_generation root_after shared_after publish_run publish_rewrite publish_data
          delete_after publish_sip)
      with sip_step_publish_delete_slot new show ?thesis by auto
    next
      case (delete_request request sip_after delete_after)
      from delete_request have sstep: "sip_step
                                           (system_sip sys)
                                           (Some (Send_delete_request request))
                                           sip_after"
        and dstep: "delete_step
                        (system_delete sys)
                        (delete_view (system_common sys))
                        (Some (Delete_requested request))
                        delete_after
                        (delete_view (system_common sys))"
        and eq: "sys' = sys\<lparr>system_sip := sip_after, system_delete := delete_after\<rparr>"
        by blast+
      from new eq have after: "delete_after = Some position'" by simp
      obtain targets expected where request: "request = Delete_start targets expected"
        by (cases request) auto
      from sip_step_delete_request_slot[OF sstep[unfolded request]] eq
      show ?thesis by simp
    next
      case (delete_report reported_generation reported_shards delete_after sip_after)
      from delete_report have dstep: "delete_step
                                          (system_delete sys)
                                          (delete_view (system_common sys))
                                          (Some (Delete_reported (Delete_done reported_generation reported_shards)))
                                          delete_after
                                          (delete_view (system_common sys))"
        and eq: "sys' = sys\<lparr>system_sip := sip_after, system_delete := delete_after\<rparr>"
        by blast+
      from new eq have "delete_after = Some position'" by simp
      with dstep not_emitting show ?thesis
        by (auto simp: delete_step_def delete_report_done_def delete_list_root_blobs_def
            delete_read_old_data_def delete_list_index_containers_def delete_list_shard_def
            delete_read_shard_generation_def delete_write_shard_generation_def delete_start_def
            delete_send_write_index_gen_def delete_receive_published_def delete_emit_removal_list_def)
    next
      case (delete_list request delete_after removal_after)
      from delete_list have dstep: "delete_step
                                        (system_delete sys)
                                        (delete_view (system_common sys))
                                        (Some (Removal_emitted request))
                                        delete_after
                                        (delete_view (system_common sys))"
        and eq: "sys' = sys\<lparr>system_delete := delete_after, system_removal := removal_after\<rparr>"
        by blast+
      from new eq have "delete_after = Some position'" by simp
      with dstep show ?thesis
        by (cases request) (auto simp: delete_step_def delete_emit_removal_list_def)
    next
      case (delete_write_failed key delete_after shared_after sip_after)
      with new have "delete_after = Some position'" by simp
      with dc_g3_failed_delete_ends[OF delete_write_failed(2)]
      show ?thesis by simp
    next
      case (root_fail_answer_delete root_after run rewrite_map new_data delete_after sip_after)
      with new have "delete_after = Some position'" by simp
      with delete_fault_step_publish_failed[OF root_fail_answer_delete(4)]
      show ?thesis by simp
    qed auto
  qed
qed

end
