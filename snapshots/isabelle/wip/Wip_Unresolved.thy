theory Wip_Unresolved
  imports "Snapshots.System_Closure"
begin

lemma root_fault_step_pending_bound:
  assumes "root_fault_step local shared event local' shared'"
    and "pending_generation (root_metadata shared) \<le> generation (root_metadata shared) + 1"
    and "root_guarantee local shared"
  shows "pending_generation (root_metadata shared') \<le> generation (root_metadata shared') + 1"
  using assms
  unfolding root_fault_step_def root_protocol_step_def root_set_pending_generation_def
    root_ensure_safe_generation_exists_def root_mark_repo_corrupted_def root_write_index_blob_def
    root_start_write_index_gen_def root_set_safe_generation_def root_write_index_blob_failed_def
    root_start_resolution_def root_resolve_list_def root_resolve_read_def root_resolve_copy_def
    root_answer_publish_failed_def root_resolve_adopt_def
  by (elim disjE exE conjE)
     (auto simp: set_pending_generation_task_def set_safe_generation_task_def
        resolve_generation_task_def mark_repo_corrupted_task_def root_guarantee_def
        split: if_splits write_response.splits)

lemma root_published_commit:
  assumes "root_protocol_step local shared (Some (Root_answered (Published new))) local' shared'"
  shows "\<exists>repository_data expected. root_operation local = Some (Commit_root repository_data expected new)"
  using assms
  by (auto simp: root_protocol_step_def root_set_safe_generation_def)

lemma quiet_step_no_publish:
  assumes "system_step participants sys sys'" and "root_quiet_operation (root_operation (system_root sys))"
  shows "(repository_shard_generations (system_sip sys') = repository_shard_generations (system_sip sys)
          \<and> safe_generation (system_sip sys') = safe_generation (system_sip sys))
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
  oops

text \<open>
  The proof of the lemma above is open: the two publish disjuncts of @{thm system_step_copy_cases} do not
  say that the root is at the commit, so they cannot be excluded from the disjunct alone. Add the
  root's commit position to those two disjuncts (the rules root_publish_finalize and root_publish_delete
  have the root step) or classify the safe generation by the rules and sip_step_safe_cases.
\<close>

end
