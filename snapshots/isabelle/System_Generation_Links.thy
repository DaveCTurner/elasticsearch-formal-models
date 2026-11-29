theory System_Generation_Links
  imports System_Result_Links
begin

section \<open>The register's reported and the generations the operations expect\<close>

primrec finalize_published :: "finalize_position \<Rightarrow> generation option"
  where "finalize_published (Read_existing_data snapshot_id results expected) = None"
  | "finalize_published (Write_snapshot_metadata
                             snapshot_id
                             results
                             expected
                             existing
                             metas
                             outstanding)
     =
      None"
  | "finalize_published (Finalizer_Contract.Await_publication snapshot_id expected existing new_data) = None"
  | "finalize_published (Report_finalized
                             snapshot_id
                             expected
                             existing
                             new_data
                             published
                             cleanup_list)
     =
       Some published"
  | "finalize_published (Emit_cleanup_list
                             snapshot_id
                             expected
                             existing
                             new_data
                             published
                             cleanup_list)
     =
      None"

lemma finalizer_step_published:
  assumes "finalizer_step local shared event local' shared'"
  shows "(\<forall>position' reported. local' = Some position' \<longrightarrow> finalize_published position' = Some reported
           \<longrightarrow> (\<exists>snapshot_id expected existing new_data.
                  local = Some (Finalizer_Contract.Await_publication
                                    snapshot_id
                                    expected
                                    existing
                                    new_data)
                  \<and> event = Some (Root_published (Published reported))))
         \<and> (\<forall>position reported. local = Some position \<longrightarrow> finalize_published position = Some reported
              \<longrightarrow> (\<exists>snapshot_id. event = Some (Finalize_reported (Finalize_done snapshot_id reported)))
                \<and> (\<forall>position'. local' = Some position' \<longrightarrow> finalize_published position' = None))"
  using finalizer_step_shape[OF assms]
  by (elim disjE exE conjE) auto

lemma finalizer_step_root_published:
  assumes "finalizer_step local shared (Some (Root_published result)) local' shared'"
  shows "\<exists>reported snapshot_id expected existing new_data position'.
           result = Published reported
           \<and> local = Some (Finalizer_Contract.Await_publication
                               snapshot_id
                               expected
                               existing
                               new_data)
           \<and> local' = Some position'
           \<and> finalize_published position' = Some reported"
  using finalizer_step_shape[OF assms]
  by (elim disjE exE conjE) auto

lemma finalizer_step_reported:
  assumes "finalizer_step
               local
               shared
               (Some (Finalize_reported (Finalize_done snapshot_id reported)))
               local'
               shared'"
  shows "\<exists>position position'. local = Some position
                              \<and> finalize_published position = Some reported
                              \<and> local' = Some position'
                              \<and> finalize_published position' = None
                              \<and> finalize_position_expected position' = None
                              \<and> \<not> finalize_position_emitting position"
  using finalizer_step_shape[OF assms]
  by (elim disjE exE conjE) auto

lemma finalizer_step_quiet:
  assumes "finalizer_step local shared event local' shared'"
    and "\<forall>reported. event \<noteq> Some (Root_published (Published reported))"
    and "\<forall>snapshot_id reported. event \<noteq> Some (Finalize_reported (Finalize_done snapshot_id reported))"
  shows "(\<forall>position. local = Some position \<longrightarrow> finalize_published position = None)
         \<and> (\<forall>position'. local' = Some position' \<longrightarrow> finalize_published position' = None)"
proof (intro conjI allI impI)
  note published = finalizer_step_published[OF assms(1)]
  fix position
  assume "local = Some position"
  then show "finalize_published position = None"
    using published assms(2,3) by (cases "finalize_published position") auto
next
  note published = finalizer_step_published[OF assms(1)]
  fix position'
  assume "local' = Some position'"
  then show "finalize_published position' = None"
    using published assms(2) by (cases "finalize_published position'") auto
qed

lemma finalizer_step_expected:
  assumes "finalizer_step local shared event local' shared'" and "local' = Some position'"
    and "finalize_position_expected position' = Some expected"
  shows "(local = None
          \<and> (\<exists>snapshot_id. event = Some (Finalize_requested (Finalize_start snapshot_id expected))))
         \<or> (\<exists>position. local = Some position \<and> finalize_position_expected position = Some expected)"
  using finalizer_step_shape[OF assms(1)] assms(2,3)
  by (elim disjE exE conjE) auto

lemma finalize_published_not_emitting:
  "finalize_published position \<noteq> None \<Longrightarrow> \<not> finalize_position_emitting position"
  by (cases position) simp_all

lemma finalize_expected_not_emitting:
  "finalize_position_expected position \<noteq> None \<Longrightarrow> \<not> finalize_position_emitting position"
  by (cases position) simp_all

primrec delete_published :: "delete_position \<Rightarrow> generation option"
  where "delete_published (List_root_blobs targets expected) = None"
  | "delete_published (Read_old_data targets expected root_blobs) = None"
  | "delete_published (List_index_containers targets expected root_blobs old) = None"
  | "delete_published (Rewrite_shards run rewrite_map) = None"
  | "delete_published (Delete_Snapshots_Contract.Await_publication run rewrite_map new_data) = None"
  | "delete_published (Report_deleted run rewrite_map new_data published removals) = Some published"
  | "delete_published (Emit_removal_list run rewrite_map new_data published removals) = None"

lemma delete_published_not_emitting:
  "delete_published position \<noteq> None \<Longrightarrow> \<not> delete_position_emitting position"
  by (cases position) simp_all

lemma delete_expected_not_emitting:
  "delete_position_expected position \<noteq> None \<Longrightarrow> \<not> delete_position_emitting position"
  by (cases position) simp_all

lemma delete_step_shape:
  assumes "delete_step local shared event local' shared'"
  shows "(local = None
          \<and> (\<exists>targets expected. event = Some (Delete_requested (Delete_start targets expected))
                                \<and> local' = Some (List_root_blobs targets expected)))
         \<or> (event = None
            \<and> (\<exists>position position'. local = Some position
                                    \<and> local' = Some position'
                                    \<and> delete_position_expected position' = delete_position_expected position
                                    \<and> delete_published position = None
                                    \<and> delete_published position' = None))
         \<or> ((\<exists>new_data expected. event = Some (Delete_write_sent (Write_index_gen new_data expected)))
            \<and> (\<exists>position position'. local = Some position
                                    \<and> local' = Some position'
                                    \<and> delete_position_expected position' = None
                                    \<and> delete_published position = None
                                    \<and> delete_published position' = None))
         \<or> (\<exists>run rewrite_map new_data reported removals preserved.
               event = Some (Delete_published (Published reported) preserved)
               \<and> local = Some (Delete_Snapshots_Contract.Await_publication run rewrite_map new_data)
               \<and> local' = Some (Report_deleted run rewrite_map new_data reported removals))
         \<or> (\<exists>run rewrite_map new_data reported removals shard_gens.
               event = Some (Delete_reported (Delete_done reported shard_gens))
               \<and> local = Some (Report_deleted run rewrite_map new_data reported removals)
               \<and> local' = Some (Emit_removal_list run rewrite_map new_data reported removals))
         \<or> (\<exists>run rewrite_map new_data reported blobs containers.
               event = Some (Removal_emitted (Delete_cleanup_list blobs containers))
               \<and> local = Some (Emit_removal_list
                                   run
                                   rewrite_map
                                   new_data
                                   reported
                                   (blobs, containers))
               \<and> local' = None)"
  using assms unfolding delete_step_def
proof (elim disjE)
  assume "event = None
          \<and> (delete_list_root_blobs local shared local' shared'
             \<or> delete_read_old_data local shared local' shared'
             \<or> delete_list_index_containers local shared local' shared'
             \<or> (\<exists>key. delete_list_shard key local shared local' shared'
                      \<or> delete_read_shard_generation key local shared local' shared'
                      \<or> delete_write_shard_generation key local shared local' shared'))"
  then have h: "event = None" "delete_list_root_blobs local shared local' shared'
                               \<or> delete_read_old_data local shared local' shared'
                               \<or> delete_list_index_containers local shared local' shared'
                               \<or> (\<exists>key. delete_list_shard key local shared local' shared'
                                        \<or> delete_read_shard_generation
                                              key
                                              local
                                              shared
                                              local'
                                              shared'
                                        \<or> delete_write_shard_generation
                                              key
                                              local
                                              shared
                                              local'
                                              shared')" by blast+
  note h' = h(2)[unfolded delete_list_root_blobs_def delete_read_old_data_def
      delete_list_index_containers_def delete_list_shard_def delete_read_shard_generation_def
      delete_write_shard_generation_def]
  from h(1) h' show ?thesis
    apply (elim disjE)
    apply (elim exE conjE)
    apply auto
    done
next
  assume "\<exists>targets expected. event = Some (Delete_requested (Delete_start targets expected))
                             \<and> delete_start targets expected local shared local' shared'"
  then show ?thesis by (auto simp: delete_start_def)
next
  assume "\<exists>new_data expected. event = Some (Delete_write_sent (Write_index_gen new_data expected))
                              \<and> delete_send_write_index_gen
                                    new_data
                                    expected
                                    local
                                    shared
                                    local'
                                    shared'"
  then show ?thesis by (auto simp: delete_send_write_index_gen_def)
next
  assume "\<exists>new_generation preserved. event = Some (Delete_published (Published new_generation) preserved)
                                     \<and> delete_receive_published
                                           new_generation
                                           preserved
                                           local
                                           shared
                                           local'
                                           shared'"
  then show ?thesis by (auto simp: delete_receive_published_def)
next
  assume "\<exists>new_generation shard_gens. event = Some (Delete_reported (Delete_done new_generation shard_gens))
                                      \<and> delete_report_done
                                            new_generation
                                            shard_gens
                                            local
                                            shared
                                            local'
                                            shared'"
  then show ?thesis by (auto simp: delete_report_done_def)
next
  assume "\<exists>blobs containers. event = Some (Removal_emitted (Delete_cleanup_list blobs containers))
                             \<and> delete_emit_removal_list blobs containers local shared local' shared'"
  then show ?thesis by (auto simp: delete_emit_removal_list_def)
qed

lemma delete_step_published:
  assumes "delete_step local shared event local' shared'"
  shows "(\<forall>position' reported. local' = Some position' \<longrightarrow> delete_published position' = Some reported
           \<longrightarrow> (\<exists>run rewrite_map new_data preserved.
                  local = Some (Delete_Snapshots_Contract.Await_publication run rewrite_map new_data)
                  \<and> event = Some (Delete_published (Published reported) preserved)))
         \<and> (\<forall>position reported. local = Some position \<longrightarrow> delete_published position = Some reported
              \<longrightarrow> (\<exists>shard_gens. event = Some (Delete_reported (Delete_done reported shard_gens))))"
  using delete_step_shape[OF assms] by (elim disjE exE conjE) auto

lemma delete_step_root_published:
  assumes "delete_step local shared (Some (Delete_published result preserved)) local' shared'"
  shows "\<exists>reported run rewrite_map new_data position'.
           result = Published reported
           \<and> local = Some (Delete_Snapshots_Contract.Await_publication run rewrite_map new_data)
           \<and> local' = Some position'
           \<and> delete_published position' = Some reported"
  using delete_step_shape[OF assms] by (elim disjE exE conjE) auto

lemma delete_step_reported:
  assumes "delete_step
               local
               shared
               (Some (Delete_reported (Delete_done reported shard_gens)))
               local'
               shared'"
  shows "\<exists>position position'. local = Some position
                              \<and> delete_published position = Some reported
                              \<and> local' = Some position'
                              \<and> delete_published position' = None
                              \<and> delete_position_expected position' = None
                              \<and> \<not> delete_position_emitting position"
  using delete_step_shape[OF assms] by (elim disjE exE conjE) auto

lemma delete_step_quiet:
  assumes "delete_step local shared event local' shared'"
    and "\<forall>reported preserved. event \<noteq> Some (Delete_published (Published reported) preserved)"
    and "\<forall>reported shard_gens. event \<noteq> Some (Delete_reported (Delete_done reported shard_gens))"
  shows "(\<forall>position. local = Some position \<longrightarrow> delete_published position = None)
         \<and> (\<forall>position'. local' = Some position' \<longrightarrow> delete_published position' = None)"
proof (intro conjI allI impI)
  note published = delete_step_published[OF assms(1)]
  fix position
  assume "local = Some position"
  then show "delete_published position = None"
    using published assms(2,3) by (cases "delete_published position") auto
next
  note published = delete_step_published[OF assms(1)]
  fix position'
  assume "local' = Some position'"
  then show "delete_published position' = None"
    using published assms(2) by (cases "delete_published position'") auto
qed

lemma delete_step_expected:
  assumes "delete_step local shared event local' shared'" and "local' = Some position'"
    and "delete_position_expected position' = Some expected"
  shows "(local = None \<and> (\<exists>targets. event = Some (Delete_requested (Delete_start targets expected))))
         \<or> (\<exists>position. local = Some position \<and> delete_position_expected position = Some expected)"
  using delete_step_shape[OF assms(1)] assms(2,3) by (elim disjE exE conjE) auto

end
