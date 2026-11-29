theory System_Index_Growth
  imports Snapshots.System_Container_Links
begin

section \<open>The indices a finalize or a delete names grow only from the data it reads\<close>

text \<open>
  The index ids a delete or a finalize names change in one place only, when it reads the data of
  its expected generation, or (for the finalize) when it starts with the results of its snapshot.
  Everything else keeps or shrinks the set.
\<close>

lemma data_indices_finalize_add_snapshot:
  "data_indices (finalize_add_snapshot snapshot_id results metas existing)
     \<subseteq> data_indices existing \<union> {index. \<exists>shard. results (index, shard) \<noteq> None}
       \<union> {index. metas index \<noteq> None}"
  by (auto simp: finalize_add_snapshot_def add_snapshot_def data_indices_def index_snapshots_def
      split: if_splits)

lemma delete_read_old_data_at:
  assumes "delete_read_old_data local shared local' shared'"
  shows "\<exists>targets expected root_blobs old.
           local = Some (Read_old_data targets expected root_blobs)
           \<and> local' = Some (List_index_containers targets expected root_blobs old)
           \<and> repository_data_at (delete_store shared) expected = Some old"
  using assms unfolding delete_read_old_data_def
proof (elim exE conjE)
  fix targets expected root_blobs old repository_store'
  assume "local = Some (Read_old_data targets expected root_blobs)"
    and read: "if expected = empty_repo_gen
          then old = empty_repository_data \<and> repository_store' = delete_store shared
          else (Blob_content (Repository_data_blob old), repository_store') \<in>
                 read_blob (Index_generation_blob expected) (delete_store shared)"
    and "local' = Some (List_index_containers targets expected root_blobs old)"
  then show ?thesis
    by (cases "expected = empty_repo_gen")
       (auto simp: repository_data_at_def read_blob_def split: option.splits)
qed

lemma delete_step_indices:
  assumes "delete_step local shared event local' shared'"
  shows "delete_indices local' \<subseteq> delete_indices local
         \<union> {index. \<exists>targets expected root_blobs.
                local = Some (Read_old_data targets expected root_blobs)
                \<and> index \<in> safe_data_indices (delete_store shared) expected}"
  using assms unfolding delete_step_def
proof (elim disjE)
  assume "event = None
          \<and> (delete_list_root_blobs local shared local' shared'
             \<or> delete_read_old_data local shared local' shared'
             \<or> delete_list_index_containers local shared local' shared'
             \<or> (\<exists>key. delete_list_shard key local shared local' shared'
                      \<or> delete_read_shard_generation key local shared local' shared'
                      \<or> delete_write_shard_generation key local shared local' shared'))"
  then have h: "delete_list_root_blobs local shared local' shared'
                \<or> delete_read_old_data local shared local' shared'
                \<or> delete_list_index_containers local shared local' shared'
                \<or> (\<exists>key. delete_list_shard key local shared local' shared'
                         \<or> delete_read_shard_generation key local shared local' shared'
                         \<or> delete_write_shard_generation key local shared local' shared')" by blast
  show ?thesis
  proof (cases "delete_read_old_data local shared local' shared'")
    case True
    from delete_read_old_data_at[OF True]
    show ?thesis by (auto simp: delete_indices_def safe_data_indices_def)
  next
    case False
    with h have "delete_list_root_blobs local shared local' shared'
                 \<or> delete_list_index_containers local shared local' shared'
                 \<or> (\<exists>key. delete_list_shard key local shared local' shared'
                          \<or> delete_read_shard_generation key local shared local' shared'
                          \<or> delete_write_shard_generation key local shared local' shared')" by blast
    note h' = this[unfolded delete_list_root_blobs_def delete_list_index_containers_def
      delete_list_shard_def delete_read_shard_generation_def delete_write_shard_generation_def]
    show ?thesis using h'
      apply (elim disjE)
      apply (elim exE conjE)
      apply (auto simp: delete_indices_def)
      done
  qed
next
  assume "\<exists>targets expected. event = Some (Delete_requested (Delete_start targets expected))
                             \<and> delete_start targets expected local shared local' shared'"
  then show ?thesis by (auto simp: delete_start_def delete_indices_def)
next
  assume "\<exists>new_data expected. event = Some (Delete_write_sent (Write_index_gen new_data expected))
                              \<and> delete_send_write_index_gen
                                    new_data
                                    expected
                                    local
                                    shared
                                    local'
                                    shared'"
  then show ?thesis
    by (auto simp: delete_send_write_index_gen_def delete_indices_def remove_snapshots_data_indices remove_snapshots_index_snapshots data_indices_def)
next
  assume "\<exists>new_generation preserved. event = Some (Delete_published (Published new_generation) preserved)
                                     \<and> delete_receive_published
                                           new_generation
                                           preserved
                                           local
                                           shared
                                           local'
                                           shared'"
  then show ?thesis by (auto simp: delete_receive_published_def delete_indices_def)
next
  assume "\<exists>new_generation shard_gens. event = Some (Delete_reported (Delete_done new_generation shard_gens))
                                      \<and> delete_report_done
                                            new_generation
                                            shard_gens
                                            local
                                            shared
                                            local'
                                            shared'"
  then show ?thesis by (auto simp: delete_report_done_def delete_indices_def)
next
  assume "\<exists>blobs containers. event = Some (Removal_emitted (Delete_cleanup_list blobs containers))
                             \<and> delete_emit_removal_list blobs containers local shared local' shared'"
  then show ?thesis by (auto simp: delete_emit_removal_list_def delete_indices_def)
qed

lemma finalize_read_existing_data_at:
  assumes "finalize_read_existing_data local shared local' shared'"
  shows "\<exists>snapshot_id results expected existing metas outstanding.
           local = Some (Read_existing_data snapshot_id results expected)
           \<and> local' = Some (Write_snapshot_metadata
                                snapshot_id
                                results
                                expected
                                existing
                                metas
                                outstanding)
           \<and> repository_data_at (finalize_store shared) expected = Some existing
           \<and> (\<forall>index. (metas index \<noteq> None) = (\<exists>shard. results (index, shard) \<noteq> None))"
  using assms unfolding finalize_read_existing_data_def
proof (elim exE conjE)
  fix snapshot_id results expected existing metas repository_store'
  assume "local = Some (Read_existing_data snapshot_id results expected)"
    and read: "if expected = empty_repo_gen
          then existing = empty_repository_data \<and> repository_store' = finalize_store shared
          else (Blob_content (Repository_data_blob existing), repository_store') \<in>
                 read_blob (Index_generation_blob expected) (finalize_store shared)"
    and "\<forall>index. (metas index \<noteq> None) = (\<exists>shard. results (index, shard) \<noteq> None)"
    and "local' = Some (Write_snapshot_metadata
                            snapshot_id
                            results
                            expected
                            existing
                            metas
                            (new_metadata_blobs snapshot_id existing metas))"
  then show ?thesis
    by (cases "expected = empty_repo_gen")
       (auto simp: repository_data_at_def read_blob_def split: option.splits)
qed

lemma finalizer_step_indices:
  assumes "finalizer_step local shared event local' shared'"
  shows "finalize_indices local' \<subseteq> finalize_indices local
         \<union> {index. \<exists>snapshot_id expected shard.
                local = None
                \<and> event = Some (Finalize_requested (Finalize_start snapshot_id expected))
                \<and> finalize_results shared snapshot_id (index, shard) \<noteq> None}
         \<union> {index. \<exists>snapshot_id results expected.
                local = Some (Read_existing_data snapshot_id results expected)
                \<and> index \<in> safe_data_indices (finalize_store shared) expected}"
  using assms unfolding finalizer_step_def
proof (elim disjE)
  assume "event = None
          \<and> (finalize_read_existing_data local shared local' shared'
             \<or> finalize_write_metadata_blob local shared local' shared')"
  then have h: "finalize_read_existing_data local shared local' shared'
                \<or> finalize_write_metadata_blob local shared local' shared'" by blast
  show ?thesis
  proof (cases "finalize_read_existing_data local shared local' shared'")
    case True
    from finalize_read_existing_data_at[OF True]
    show ?thesis by (auto simp: finalize_indices_def safe_data_indices_def)
  next
    case False
    with h have "finalize_write_metadata_blob local shared local' shared'" by blast
    then show ?thesis
      by (auto simp: finalize_write_metadata_blob_def finalize_indices_def)
  qed
next
  assume "\<exists>snapshot_id expected. event = Some (Finalize_requested (Finalize_start snapshot_id expected))
                                 \<and> finalize_start snapshot_id expected local shared local' shared'"
  then show ?thesis by (auto simp: finalize_start_def finalize_indices_def)
next
  assume "\<exists>new_data expected. event = Some (Root_write_sent (Write_index_gen new_data expected))
                              \<and> finalize_send_write_index_gen
                                    new_data
                                    expected
                                    local
                                    shared
                                    local'
                                    shared'"
  then obtain new_data expected where "finalize_send_write_index_gen
                                           new_data
                                           expected
                                           local
                                           shared
                                           local'
                                           shared'"
    by blast
  then obtain snapshot_id results existing metas where
    "local = Some (Write_snapshot_metadata snapshot_id results expected existing metas {})"
    and "local' = Some (finalize_position.Await_publication
                            snapshot_id
                            expected
                            existing
                            (finalize_add_snapshot snapshot_id results metas existing))"
    unfolding finalize_send_write_index_gen_def by blast
  then show ?thesis
    using data_indices_finalize_add_snapshot[of snapshot_id results metas existing]
    by (auto simp: finalize_indices_def)
next
  assume "\<exists>new_generation. event = Some (Root_published (Published new_generation))
                           \<and> finalize_receive_published new_generation local shared local' shared'"
  then show ?thesis by (auto simp: finalize_receive_published_def finalize_indices_def)
next
  assume "\<exists>snapshot_id new_generation. event = Some (Finalize_reported (Finalize_done snapshot_id new_generation))
                                       \<and> finalize_report_done
                                             snapshot_id
                                             new_generation
                                             local
                                             shared
                                             local'
                                             shared'"
  then show ?thesis by (auto simp: finalize_report_done_def finalize_indices_def)
next
  assume "\<exists>cleanup_list. event = Some (Cleanup_emitted (Cleanup_list cleanup_list))
                         \<and> finalize_emit_cleanup_list cleanup_list local shared local' shared'"
  then show ?thesis by (auto simp: finalize_emit_cleanup_list_def finalize_indices_def)
qed

section \<open>The data of the root operation in flight is the data an operation awaits\<close>

text \<open>
  The write in flight of the root protocol carries the new data of the finalize or the delete that
  sent it, and that operation stays at its awaiting position until the write is answered.
\<close>

lemma root_step_data:
  assumes "root_protocol_step local shared event local' shared'"
    and "root_operation local' = Some op'" and "root_write_data op' = Some d"
  shows "(\<exists>op. root_operation local = Some op \<and> root_write_data op = Some d)
         \<or> (\<exists>expected. event = Some (Root_requested (Write_index_gen d expected)))"
  using assms
  unfolding root_protocol_step_def root_set_pending_generation_def root_ensure_safe_generation_exists_def
    root_mark_repo_corrupted_def root_write_index_blob_def root_start_write_index_gen_def
    root_set_safe_generation_def
  by (elim disjE exE conjE) (auto split: if_splits write_response.splits)

lemma root_step_answered:
  assumes "root_protocol_step local shared (Some (Root_answered result)) local' shared'"
  shows "root_operation local' = None"
  using assms
  unfolding root_protocol_step_def root_set_safe_generation_def
  by auto

lemma finalizer_await_leaves:
  assumes "finalizer_step local shared event local' shared'"
    and "local = Some (Finalizer_Contract.Await_publication snapshot_id expected existing new_data)"
  shows "\<exists>published. event = Some (Root_published (Published published))"
  using finalizer_step_shape[OF assms(1)] assms(2) by auto

lemma finalizer_await_new:
  assumes "finalizer_step local shared event local' shared'"
    and "local' = Some (Finalizer_Contract.Await_publication snapshot_id expected existing new_data)"
  shows "event = Some (Root_write_sent (Write_index_gen new_data expected))"
  using finalizer_step_shape[OF assms(1)] assms(2) by auto

lemma delete_await_leaves:
  assumes "delete_step local shared event local' shared'"
    and "local = Some (Delete_Snapshots_Contract.Await_publication run rewrite_map new_data)"
  shows "\<exists>published preserved. event = Some (Delete_published (Published published) preserved)"
  using assms
  unfolding delete_step_def delete_list_root_blobs_def delete_read_old_data_def
    delete_list_index_containers_def delete_list_shard_def delete_read_shard_generation_def
    delete_write_shard_generation_def delete_start_def delete_send_write_index_gen_def
    delete_receive_published_def delete_report_done_def delete_emit_removal_list_def
  by (elim disjE exE conjE) auto

lemma delete_await_new:
  assumes "delete_step local shared event local' shared'"
    and "local' = Some (Delete_Snapshots_Contract.Await_publication run rewrite_map new_data)"
  shows "event = Some (Delete_write_sent (Write_index_gen new_data (run_expected run)))"
  using assms
  unfolding delete_step_def delete_list_root_blobs_def delete_read_old_data_def
    delete_list_index_containers_def delete_list_shard_def delete_read_shard_generation_def
    delete_write_shard_generation_def delete_start_def delete_send_write_index_gen_def
    delete_receive_published_def delete_report_done_def delete_emit_removal_list_def
  by (elim disjE exE conjE) auto

definition link_root_data :: "system \<Rightarrow> bool"
  where "link_root_data sys =
    (\<forall>op data. root_operation (system_root sys) = Some op \<longrightarrow> root_write_data op = Some data
       \<longrightarrow> (\<exists>snapshot_id expected existing.
              system_finalize sys = Some (Finalizer_Contract.Await_publication
                                              snapshot_id
                                              expected
                                              existing
                                              data))
         \<or> (\<exists>run rewrite_map.
              system_delete sys = Some (Delete_Snapshots_Contract.Await_publication
                                            run
                                            rewrite_map
                                            data)))"

lemma link_root_data_initial:
  assumes "system_initial sys"
  shows "link_root_data sys"
  using assms by (simp add: link_root_data_def system_initial_def root_initial_def)

lemma finalizer_await_leaves_rule:
  "finalizer_step local shared event local' shared'
   \<Longrightarrow> local = Some (Finalizer_Contract.Await_publication snapshot_id expected existing new_data)
   \<Longrightarrow> \<exists>published. event = Some (Root_published (Published published))"
  by (rule finalizer_await_leaves)

lemma delete_await_leaves_rule:
  "delete_step local shared event local' shared'
   \<Longrightarrow> local = Some (Delete_Snapshots_Contract.Await_publication run rewrite_map new_data)
   \<Longrightarrow> \<exists>published preserved. event = Some (Delete_published (Published published) preserved)"
  by (rule delete_await_leaves)

lemma delete_write_sent_await:
  assumes "delete_step
               local
               shared
               (Some (Delete_write_sent (Write_index_gen data expected)))
               local'
               shared'"
  shows "\<exists>run rewrite_map.
           local' = Some (Delete_Snapshots_Contract.Await_publication run rewrite_map data)"
  using assms
  unfolding delete_step_def delete_send_write_index_gen_def
  by auto

lemma link_root_data_step:
  assumes "link_root_data sys" and "system_step participants sys sys'"
  shows "link_root_data sys'"
  using assms(2)
proof (cases rule: system_step.cases)
  case (sip_alone event sip_after)
  with assms(1) show ?thesis by (simp add: link_root_data_def)
next
  case (publish_markers marker_entry marker_index marker_shard marker_previous)
  with assms(1) show ?thesis by (simp add: link_root_data_def)
next
  case (shard_alone shard_after shared_after)
  with assms(1) show ?thesis by (simp add: link_root_data_def)
next
  case (removal_alone removal_after shared_after)
  with assms(1) show ?thesis by (simp add: link_root_data_def)
next
  case (restore_alone restore_after shared_after)
  with assms(1) show ?thesis by (simp add: link_root_data_def)
next
  case (shard_result result shard_after shared_after sip_after)
  with assms(1) show ?thesis by (simp add: link_root_data_def)
next
  case (restore_marker marker restore_after sip_after)
  with assms(1) show ?thesis by (simp add: link_root_data_def)
next
  case (root_alone root_after shared_after)
  show ?thesis
    unfolding link_root_data_def
  proof (intro allI impI)
    fix op data
    assume "root_operation (system_root sys') = Some op" and "root_write_data op = Some data"
    with root_step_data[OF root_alone(2)] root_alone(3)
    obtain op0 where "root_operation (system_root sys) = Some op0" "root_write_data op0 = Some data"
      by auto
    with assms(1) root_alone(3) show "(\<exists>snapshot_id expected existing.
              system_finalize sys' = Some (Finalizer_Contract.Await_publication
                                               snapshot_id
                                               expected
                                               existing
                                               data))
                                      \<or> (\<exists>run rewrite_map.
                                           system_delete sys' = Some (Delete_Snapshots_Contract.Await_publication
                                                                          run
                                                                          rewrite_map
                                                                          data))"
      by (auto simp: link_root_data_def)
  qed
next
  case (finalize_alone finalize_after shared_after)
  from assms(1) show ?thesis
    using finalize_alone finalizer_await_leaves_rule[OF finalize_alone(2)]
    by (auto simp: link_root_data_def)
next
  case (delete_alone delete_after shared_after)
  from assms(1) show ?thesis
    using delete_alone delete_await_leaves_rule[OF delete_alone(2)]
    by (auto simp: link_root_data_def)
next
  case (finalize_request request finalize_after sip_after)
  from assms(1) show ?thesis
    using finalize_request finalizer_await_leaves_rule[OF finalize_request(3)]
    by (auto simp: link_root_data_def)
next
  case (delete_request request delete_after sip_after)
  from assms(1) show ?thesis
    using delete_request delete_await_leaves_rule[OF delete_request(3)]
    by (auto simp: link_root_data_def)
next
  case (finalize_report response finalize_after sip_after)
  from assms(1) show ?thesis
    using finalize_report finalizer_await_leaves_rule[OF finalize_report(2)]
    by (auto simp: link_root_data_def)
next
  case (delete_report reported_generation reported_shards delete_after sip_after)
  from assms(1) show ?thesis
    using delete_report delete_await_leaves_rule[OF delete_report(2)]
    by (auto simp: link_root_data_def)
next
  case (finalize_list request finalize_after removal_after)
  from assms(1) show ?thesis
    using finalize_list finalizer_await_leaves_rule[OF finalize_list(2)]
    by (auto simp: link_root_data_def)
next
  case (delete_list request delete_after removal_after)
  from assms(1) show ?thesis
    using delete_list delete_await_leaves_rule[OF delete_list(2)]
    by (auto simp: link_root_data_def)
next
  case (root_request_finalize request finalize_after root_after)
  show ?thesis
    unfolding link_root_data_def
  proof (intro allI impI)
    fix op data
    assume "root_operation (system_root sys') = Some op" and "root_write_data op = Some data"
    with root_step_data[OF root_request_finalize(3)] root_request_finalize(4)
    consider (old) op0 where "root_operation (system_root sys) = Some op0" "root_write_data op0 = Some data"
      | (new) expected where "request = Write_index_gen data expected"
      by (cases request) auto
    then show "(\<exists>snapshot_id expected existing.
              system_finalize sys' = Some (Finalizer_Contract.Await_publication
                                               snapshot_id
                                               expected
                                               existing
                                               data))
               \<or> (\<exists>run rewrite_map.
                    system_delete sys' = Some (Delete_Snapshots_Contract.Await_publication
                                                   run
                                                   rewrite_map
                                                   data))"
    proof cases
      case old
      with assms(1) have "(\<exists>snapshot_id expected existing.
              system_finalize sys = Some (Finalizer_Contract.Await_publication
                                              snapshot_id
                                              expected
                                              existing
                                              data))
                          \<or> (\<exists>run rewrite_map.
                               system_delete sys = Some (Delete_Snapshots_Contract.Await_publication
                                                             run
                                                             rewrite_map
                                                             data))"
        by (auto simp: link_root_data_def)
      with root_request_finalize(2) finalizer_await_leaves_rule[OF root_request_finalize(2)] root_request_finalize(4)
      show ?thesis by auto
    next
      case new
      from root_request_finalize(2) new finalizer_step_shape[OF root_request_finalize(2)]
      show ?thesis using root_request_finalize(4) by auto
    qed
  qed
next
  case (root_request_delete request delete_after root_after)
  show ?thesis
    unfolding link_root_data_def
  proof (intro allI impI)
    fix op data
    assume "root_operation (system_root sys') = Some op" and "root_write_data op = Some data"
    with root_step_data[OF root_request_delete(3)] root_request_delete(4)
    consider (old) op0 where "root_operation (system_root sys) = Some op0" "root_write_data op0 = Some data"
      | (new) expected where "request = Write_index_gen data expected"
      by (cases request) auto
    then show "(\<exists>snapshot_id expected existing.
              system_finalize sys' = Some (Finalizer_Contract.Await_publication
                                               snapshot_id
                                               expected
                                               existing
                                               data))
               \<or> (\<exists>run rewrite_map.
                    system_delete sys' = Some (Delete_Snapshots_Contract.Await_publication
                                                   run
                                                   rewrite_map
                                                   data))"
    proof cases
      case old
      with assms(1) have "(\<exists>snapshot_id expected existing.
              system_finalize sys = Some (Finalizer_Contract.Await_publication
                                              snapshot_id
                                              expected
                                              existing
                                              data))
                          \<or> (\<exists>run rewrite_map.
                               system_delete sys = Some (Delete_Snapshots_Contract.Await_publication
                                                             run
                                                             rewrite_map
                                                             data))"
        by (auto simp: link_root_data_def)
      with root_request_delete(2) delete_await_leaves_rule[OF root_request_delete(2)] root_request_delete(4)
      show ?thesis by auto
    next
      case new
      from root_request_delete(2) new
      have "delete_step
                (system_delete sys)
                (delete_view (system_common sys))
                (Some (Delete_write_sent (Write_index_gen data expected)))
                delete_after
                (delete_view (system_common sys))" by simp
      from delete_write_sent_await[OF this] root_request_delete(4)
      show ?thesis by auto
    qed
  qed
next
  case (root_publish_finalize result root_after shared_after finalize_after)
  from root_step_answered[OF root_publish_finalize(2)] root_publish_finalize(4)
  show ?thesis by (auto simp: link_root_data_def)
next
  case (root_publish_delete result root_after delete_after shared_after)
  from root_step_answered[OF root_publish_delete(2)] root_publish_delete(4)
  show ?thesis by (auto simp: link_root_data_def)
qed

section \<open>The data of the register grows only by the data an operation awaits\<close>

lemma root_step_generation_change:
  assumes "root_guarantee local shared"
    and "root_protocol_step local shared event local' shared'"
    and "generation (root_metadata shared') \<noteq> generation (root_metadata shared)"
  shows "\<exists>data expected new.
           event = Some (Root_answered (Published new))
           \<and> root_operation local = Some (Commit_root data expected new)
           \<and> root_store shared' = root_store shared
           \<and> generation (root_metadata shared') = new
           \<and> root_store shared (Index_generation_blob new) = Some (Repository_data_blob data)
           \<and> new \<noteq> empty_repo_gen"
proof -
  from assms(1) have ordered: "empty_repo_gen \<le> generation (root_metadata shared)"
    by (simp add: root_guarantee_def generations_ordered_def)
  from assms(2,3) show ?thesis
    unfolding root_protocol_step_def
  proof (elim disjE conjE exE)
    assume "root_set_pending_generation local shared local' shared'"
    with assms(3) show ?thesis
      by (auto simp: root_set_pending_generation_def set_pending_generation_task_def)
  next
    assume "root_ensure_safe_generation_exists local shared local' shared'"
    with assms(3) show ?thesis
      by (auto simp: root_ensure_safe_generation_exists_def blob_exists_def split: if_splits)
  next
    assume "root_mark_repo_corrupted local shared local' shared'"
    then obtain expected where "root_operation local = Some (Mark_root_corrupted expected)"
      by (auto simp: root_mark_repo_corrupted_def)
    from root_guarantee_operation[OF assms(1) this]
    show ?thesis by simp
  next
    assume "root_write_index_blob local shared local' shared'"
    with assms(3) show ?thesis
      by (auto simp: root_write_index_blob_def split: write_response.splits)
         (metis write_response.exhaust)
  next
    fix repository_data expected
    assume "root_start_write_index_gen repository_data expected local shared local' shared'"
    with assms(3) show ?thesis by (auto simp: root_start_write_index_gen_def)
  next
    fix new
    assume event: "event = Some (Root_answered (Published new))"
      and "root_set_safe_generation new local shared local' shared'"
    then obtain data expected metadata' where
      operation: "root_operation local = Some (Commit_root data expected new)"
      and task: "(True, metadata') = set_safe_generation_task expected new (root_metadata shared)"
      and "local' = local\<lparr>root_operation := None\<rparr>"
      and shared': "shared' = shared\<lparr>root_metadata := metadata'\<rparr>"
      by (auto simp: root_set_safe_generation_def)
    have ok: "expected = generation (root_metadata shared)" "expected < new"
      "root_store shared (Index_generation_blob new) = Some (Repository_data_blob data)"
      using root_guarantee_operation[OF assms(1) operation] by auto
    from task ok(1) have "generation metadata' = new"
      by (auto simp: set_safe_generation_task_def split: if_splits)
    with event operation shared' ok ordered show ?thesis by auto
  qed
qed

lemma register_indices_step:
  assumes "system_guarantee sys" and "link_root_data sys" and "system_step participants sys sys'"
  shows "register_indices sys' \<subseteq> register_indices sys
           \<union> finalize_indices (system_finalize sys) \<union> delete_indices (system_delete sys)"
proof (cases "generation (system_metadata (system_common sys')) = generation (system_metadata (system_common sys))")
  case same: True
  from assms(1) have intact: "intact (system_store (system_common sys))
                                 (generation (system_metadata (system_common sys)))"
    by (simp add: system_guarantee_def root_guarantee_def root_safe_generation_intact_def root_view_def)
  show ?thesis
  proof (cases "generation (system_metadata (system_common sys)) = empty_repo_gen")
    case True
    with same show ?thesis
      by (auto simp: register_indices_def safe_data_indices_def repository_data_at_def)
  next
    case False
    from intact obtain data where
      "repository_data_at (system_store (system_common sys))
         (generation (system_metadata (system_common sys))) = Some data"
      by (auto simp: intact_def)
    with False have blob: "system_store (system_common sys)
        (Index_generation_blob (generation (system_metadata (system_common sys))))
        = Some (Repository_data_blob data)"
      by (auto simp: repository_data_at_def split: option.splits blob_content.splits)
    from system_step_store(1)[OF assms(1,3)] blob
    have "system_store (system_common sys')
            (Index_generation_blob (generation (system_metadata (system_common sys))))
          = Some (Repository_data_blob data)
          \<or> system_store (system_common sys')
            (Index_generation_blob (generation (system_metadata (system_common sys)))) = None"
      by (metis option.distinct(1))
    with same False blob show ?thesis
      by (auto simp: register_indices_def safe_data_indices_def repository_data_at_def)
  qed
next
  case changed: False
  have root_moves: "Root_component \<in> participants"
  proof (rule ccontr)
    assume "Root_component \<notin> participants"
    from system_step_frame_metadata[OF assms(3) this] changed
    show False by simp
  qed
  from assms(1) have root_g: "root_guarantee (system_root sys) (root_view (system_common sys))"
    by (simp add: system_guarantee_def)
  from assms(3) root_moves changed show ?thesis
  proof (cases rule: system_step.cases)
    case (root_alone root_after shared_after)
    from root_step_generation_change[OF root_g root_alone(2)] changed root_alone(3)
    show ?thesis by (auto simp: root_inject_def root_view_def)
  next
    case (root_publish_finalize result root_after shared_after finalize_after)
    from root_step_generation_change[OF root_g root_publish_finalize(2)] changed root_publish_finalize(4)
    obtain data expected new where "root_operation (system_root sys) = Some (Commit_root
                                                                                 data
                                                                                 expected
                                                                                 new)"
      and "root_store shared_after = system_store (system_common sys)"
      and "generation (root_metadata shared_after) = new"
      and "system_store (system_common sys) (Index_generation_blob new) = Some (Repository_data_blob data)"
      and "new \<noteq> empty_repo_gen"
      by (auto simp: root_inject_def root_view_def)
    with assms(2) show ?thesis
      using root_publish_finalize(4)
      by (auto simp: link_root_data_def register_indices_def safe_data_indices_def
          repository_data_at_def root_inject_def finalize_indices_def delete_indices_def)
  next
    case (root_publish_delete result root_after shared_after delete_after)
    from root_step_generation_change[OF root_g root_publish_delete(2)] changed root_publish_delete(4)
    obtain data expected new where "root_operation (system_root sys) = Some (Commit_root
                                                                                 data
                                                                                 expected
                                                                                 new)"
      and "root_store shared_after = system_store (system_common sys)"
      and "generation (root_metadata shared_after) = new"
      and "system_store (system_common sys) (Index_generation_blob new) = Some (Repository_data_blob data)"
      and "new \<noteq> empty_repo_gen"
      by (auto simp: root_inject_def root_view_def)
    with assms(2) show ?thesis
      using root_publish_delete(4)
      by (auto simp: link_root_data_def register_indices_def safe_data_indices_def
          repository_data_at_def root_inject_def finalize_indices_def delete_indices_def)
  qed (auto simp: system_step_frame_metadata)
qed

end
