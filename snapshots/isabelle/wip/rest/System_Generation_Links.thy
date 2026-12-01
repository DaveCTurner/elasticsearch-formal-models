theory System_Generation_Links
  imports "System_Register_Indices"
begin

section \<open>The register's reported and the generations the operations expect\<close>

text \<open>
  The shapes of the finalize and the delete as the master and the cluster-state update see them (what
  the position of each carries, when it has published, when it has reported), and the link
  @{text link_register_safe}: the generation the root protocol holds is the safe generation of the
  master, except between a root write and its commit. The next theory proves the link is kept.
\<close>

lemma finalizer_step_expected:
  assumes "finalizer_step local shared event local' shared'" and "local' = Some position'"
    and "finalize_position_expected position' = Some expected"
  shows "(local = None
          \<and> (\<exists>snapshot_id request_results. event = Some (Finalize_requested (Finalize_start
                                                                                 snapshot_id
                                                                                 expected
                                                                                 request_results))))
         \<or> (\<exists>position. local = Some position \<and> finalize_position_expected position = Some expected)"
  using finalizer_step_shape[OF assms(1)] assms(2,3)
  by (elim disjE exE conjE) auto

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


subsection \<open>What the master's steps do to the safe generation\<close>

text \<open>What the master's task that adopts the resolved root generation does.\<close>

lemma sip_step_root_resolved:
  assumes "sip_step state (Some (Receive_root_resolved candidate)) state'"
  shows "safe_generation state \<le> candidate
         \<and> safe_generation state' = candidate
         \<and> entries state' = rebase_entries (safe_generation state) candidate (entries state)
         \<and> deletions state' = rebase_deletions (safe_generation state) candidate (deletions state)
         \<and> write_task state' = write_task state
         \<and> cleanup state' = cleanup state
         \<and> restores state' = restores state
         \<and> repository_shard_generations state' = repository_shard_generations state"
  using assms by (cases rule: sip_step.cases) simp_all

lemma sip_step_safe_cases:
  assumes "sip_step state event state'"
  shows "safe_generation state' = safe_generation state
         \<or> (\<exists>snapshot_id reported. event = Some (Receive_finalize_response (Finalize_done snapshot_id reported))
                                   \<and> safe_generation state' = reported)
         \<or> (\<exists>reported shard_gens. event = Some (Receive_delete_published reported shard_gens)
                                  \<and> safe_generation state' = reported)
         \<or> (\<exists>reported. event = Some (Cleanup_done reported) \<and> safe_generation state' = reported)
         \<or> (\<exists>reported. event = Some (Receive_root_resolved reported)
                       \<and> safe_generation state' = reported)"
  using assms
  by (cases rule: sip_step.cases)
     (auto simp: finalize_snapshot_state_def publish_delete_state_def finish_delete_state_def fail_delete_state_def Let_def)

lemma sip_step_send_finalize:
  assumes "sip_step
               state
               (Some (Send_finalize_request (Finalize_start snapshot_id expected request_results)))
               state'"
  shows "expected = safe_generation state \<and> safe_generation state' = safe_generation state"
  using assms by (cases rule: sip_step.cases) auto

lemma sip_step_send_delete:
  assumes "sip_step state (Some (Send_delete_request (Delete_start targets expected))) state'"
  shows "expected = safe_generation state \<and> safe_generation state' = safe_generation state"
  using assms by (cases rule: sip_step.cases) auto

lemma sip_step_finalize_done:
  assumes "sip_step
               state
               (Some (Receive_finalize_response (Finalize_done snapshot_id reported)))
               state'"
  shows "safe_generation state' = reported"
  using assms
  by (cases rule: sip_step.cases) (auto simp: finalize_snapshot_state_def Let_def)

lemma sip_step_delete_published:
  assumes "sip_step state (Some (Receive_delete_published reported shard_gens)) state'"
  shows "safe_generation state' = reported"
  using assms
  by (cases rule: sip_step.cases) (auto simp: publish_delete_state_def Let_def)

subsection \<open>The generation of the register\<close>

lemma root_step_generation_stays:
  assumes "root_guarantee local shared" and "root_protocol_step local shared event local' shared'"
    and "\<forall>new. event \<noteq> Some (Root_answered (Published new))"
  shows "generation (root_metadata shared') = generation (root_metadata shared)"
  using root_step_generation_change[OF assms(1,2)] assms(3) by blast

lemma root_step_published_pending:
  assumes "root_protocol_step local shared (Some (Root_answered (Published new))) local' shared'"
  shows "pending_generation (root_metadata shared') = new"
  using assms
  unfolding root_protocol_step_def root_set_pending_generation_def root_ensure_safe_generation_exists_def
    root_mark_repo_corrupted_def root_write_index_blob_def root_start_write_index_gen_def
    root_set_safe_generation_def set_safe_generation_task_def
  by (elim disjE exE conjE) (auto split: if_splits write_response.splits)

lemma root_step_published:
  assumes "root_protocol_step local shared (Some (Root_answered (Published new))) local' shared'"
  shows "generation (root_metadata shared') = new"
  using assms
  unfolding root_protocol_step_def root_set_pending_generation_def root_ensure_safe_generation_exists_def
    root_mark_repo_corrupted_def root_write_index_blob_def root_start_write_index_gen_def
    root_set_safe_generation_def set_safe_generation_task_def
  by (elim disjE exE conjE) (auto split: if_splits write_response.splits)

lemma slots_exclusive:
  assumes "link_finalize_slot sys" and "link_delete_slot sys"
    and "system_finalize sys = Some position" and "\<not> finalize_position_emitting position"
    and "system_delete sys = Some other" and "\<not> delete_position_emitting other"
  shows False
  using assms by (auto simp: link_finalize_slot_def link_delete_slot_def)

text \<open>
  The register's generation is the safe generation of the master, in every state: the commit of a
  root generation and the master's update of its safe generation are one cluster-state task in the
  Java, and one joint step here.
\<close>

definition link_register_safe :: "system \<Rightarrow> bool"
  where "link_register_safe sys =
    (generation (system_metadata (system_common sys)) = safe_generation (system_sip sys))"

lemma link_register_safe_initial:
  assumes "system_initial sys"
  shows "link_register_safe sys"
  using assms
  by (simp add: link_register_safe_def system_initial_def sip_initial_def initial_sip_state_def
      root_initial_def finalizer_initial_def delete_initial_def root_view_def initial_repository_metadata_def)

lemma link_register_safe_transfer:
  assumes "link_register_safe sys"
    and "generation (system_metadata (system_common sys')) = generation (system_metadata (system_common sys))"
    and "safe_generation (system_sip sys') = safe_generation (system_sip sys)"
  shows "link_register_safe sys'"
  using assms by (simp add: link_register_safe_def)

end
