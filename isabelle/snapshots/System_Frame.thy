theory System_Frame
  imports System_Steps
begin

section \<open>The frame of a system step and the guarantee of a component that moves\<close>

text \<open>
  A step of one component, lifted through its view, leaves every other component's local state
  alone and changes the shared part only as the contracts say. This theory proves that (the frame
  lemmas), and then that a component that takes part in a step keeps its own guarantee: its side
  of the step is a step of the component, and each component proved that its steps preserve its
  guarantee. The components that do not take part are the environment of the step, and keeping
  their guarantee is the closure theorem's work, from the obligations.
\<close>

subsection \<open>Views do not see what other components own\<close>

lemma shard_view_inject_simp [simp]: "shard_view (shard_inject component shared) = component"
  by (rule shard_view_inject)

lemma root_view_inject_simp [simp]: "root_view (root_inject component shared) = component"
  by (rule root_view_inject)

lemma delete_view_inject_simp [simp]: "delete_view (delete_inject component shared) = component"
  by (rule delete_view_inject)

lemma restore_view_inject_simp [simp]: "restore_view (restore_inject component shared) = component"
  by (rule restore_view_inject)

lemma finalize_view_root_inject:
  "root_store shared_after = system_store shared \<Longrightarrow>
    finalize_view (root_inject shared_after shared) = finalize_view shared"
  by (simp add: finalize_view_def root_inject_def)

lemma delete_view_root_inject:
  "root_store shared_after = system_store shared \<Longrightarrow>
    delete_view (root_inject shared_after shared) = delete_view shared"
  by (simp add: delete_view_def root_inject_def)

subsection \<open>What the steps of one component leave alone\<close>

text \<open>
  The commit of the root protocol writes the register and leaves the store as it was. So the
  other side of the commit, which sees the store, sees the same store.
\<close>

lemma root_answered_keeps_store:
  assumes "root_protocol_step local shared (Some (Root_answered result)) local' shared'"
  shows "root_store shared' = root_store shared"
  using assms
  by (auto simp: root_protocol_step_def root_set_safe_generation_def)

lemma finalizer_step_inject:
  assumes "finalizer_step local (finalize_view shared) event local' shared'"
  shows "finalize_view (finalize_inject shared' shared) = shared'"
  using finalize_view_inject[of shared' shared] by simp

text \<open>
  The tails never change the view the protected set reads. So the shared state after a step of
  the tails is the tails' after-state, injected.
\<close>

lemma removal_step_view:
  assumes "system_removal.removal_step local shared event local' shared'"
  shows "removal_view shared' = removal_view shared"
  using assms
  by (auto simp: system_removal.removal_step_def system_removal.removal_create_record_def
      system_removal.removal_remove_blob_def system_removal.removal_list_container_def
      system_removal.removal_abandon_def system_removal.removal_finish_record_def)

lemma removal_shared_of_injected:
  assumes "removal_view shared_after = protection_view_of sys"
  shows "removal_shared_of (sys\<lparr>
    system_removal := removal_after,
    system_common  := removal_inject shared_after (system_common sys)
  \<rparr>) = shared_after"
  using assms
  by (cases shared_after) (simp add: removal_shared_of_def removal_inject_def protection_view_of_def)

lemma finalizer_emit_protects:
  assumes "finalizer_step local shared (Some (Cleanup_emitted request)) local' shared'"
  shows "finalize_protects local' shared' = {}"
  using assms finalize_protects_emit_cleanup_list
  by (auto simp: finalizer_step_def)

lemma delete_emit_protects:
  assumes "delete_step local shared (Some (Removal_emitted request)) local' shared'"
  shows "delete_protects local' shared' = {}"
  using assms delete_protects_emit_removal_list
  by (auto simp: delete_step_def)

subsection \<open>The frame lemma\<close>

text \<open>
  A component that is not among the participants of a step keeps its local state. The shared
  part may change, but only by what the participants write: the lifted steps write the store, the
  register, the statuses, the results and the ghosts through the injections.
\<close>

lemma system_step_frame_locals:
  assumes "system_step participants sys sys'"
  shows "(Sip_component \<notin> participants \<longrightarrow> system_sip sys' = system_sip sys)
         \<and> (Shard_component \<notin> participants \<longrightarrow> system_shard sys' = system_shard sys)
         \<and> (Root_component \<notin> participants \<longrightarrow> system_root sys' = system_root sys)
         \<and> (Finalize_component \<notin> participants \<longrightarrow> system_finalize sys' = system_finalize sys)
         \<and> (Delete_component \<notin> participants \<longrightarrow> system_delete sys' = system_delete sys)
         \<and> (Removal_component \<notin> participants \<longrightarrow> system_removal sys' = system_removal sys)
         \<and> (Restore_component \<notin> participants \<longrightarrow> system_restore sys' = system_restore sys)"
  using assms by (cases rule: system_step.cases) (auto simp: system_takeover_def)

text \<open>
  The shared part is changed only by the participants that write it. The register is written by the
  root protocol, the statuses by the shard snapshotter and the master's publication of a status, and
  the results by the master when it accepts a shard's report.
\<close>

lemma system_step_frame_metadata:
  assumes "system_step participants sys sys'"
    and "Root_component \<notin> participants"
  shows "system_metadata (system_common sys') = system_metadata (system_common sys)"
  using assms
  by (cases rule: system_step.cases)
     (auto simp: shard_inject_def finalize_inject_def delete_inject_def restore_inject_def
      removal_inject_def)

subsection \<open>The master's step keeps its guarantee\<close>

lemma sip_step_guarantee:
  assumes "sip_guarantee state shared" and "sip_step state event state'"
  shows "sip_guarantee state' shared'"
  using assms queueing_preserved exclusion_preserved distinct_snapshots_preserved
    executing_queued_preserved
  by (auto simp: sip_guarantee_def)

subsection \<open>The takeover keeps the guarantees\<close>

text \<open>
  The new master's empty slot is the guarantee of the master's state: nothing the guarantee says
  is about a slot that is free.
\<close>

lemma sip_guarantee_write_idle:
  assumes "sip_guarantee state ()"
  shows "sip_guarantee (state\<lparr>write_task := Write_idle\<rparr>) ()"
  using assms
  by (simp add: sip_guarantee_def queueing_def shard_queueing_def queued_shards_follow_active_def
      generation_hand_over_def distinct_snapshots_def executing_queued_def exclusion_def
      deletion_queue_shape_def delete_excludes_work_def write_slot_exclusion_def
      operations_expect_safe_generation_def cleanup_excludes_operations_def restores_not_deleted_def
      no_active_shard_while_executing_def)

text \<open>
  The master after a full-cluster restart has no entry, no deletion, no cleanup and no restore: every
  clause of the guarantee is about them.
\<close>

lemma sip_guarantee_restart:
  "sip_guarantee
     \<lparr>
       entries                      = [],
       deletions                    = [],
       cleanup                      = None,
       restores                     = [],
       write_task                   = Write_idle,
       safe_generation              = safe_generation_value,
       repository_shard_generations = copy
     \<rparr> ()"
  by (simp add: sip_guarantee_def queueing_def shard_queueing_def queued_shards_follow_active_def
      generation_hand_over_def distinct_snapshots_def executing_queued_def exclusion_def
      deletion_queue_shape_def delete_excludes_work_def write_slot_exclusion_def
      operations_expect_safe_generation_def cleanup_excludes_operations_def restores_not_deleted_def
      no_active_shard_while_executing_def executing_deletion_def)

lemma takeover_inflight_ok:
  assumes "root_fault_guarantee local shared"
    and "(root_generation, repository_data) \<in> takeover_inflight local"
  shows "root_generation \<le> pending_generation (root_metadata shared)
         \<and> empty_repo_gen < root_generation
         \<and> references_present (root_store shared) repository_data"
proof -
  from assms(1) have guarantee: "root_guarantee local shared"
    by (simp add: root_fault_guarantee_def)
  then have ordered: "generations_ordered (root_metadata shared)"
    by (simp add: root_guarantee_def)
  from assms(2) obtain operation expected where
    operation: "root_operation local = Some operation"
    and shape: "operation = Write_root_blob repository_data expected root_generation
                \<or> operation = Commit_root repository_data expected root_generation"
    by (auto simp: takeover_inflight_def split: option.splits root_write.splits)
  from root_guarantee_operation[OF guarantee operation] shape ordered
  show ?thesis by (auto simp: generations_ordered_def)
qed

lemma takeover_root_fault_guarantee:
  assumes "root_fault_guarantee local shared"
  shows "root_fault_guarantee
           (local\<lparr>
             root_operation := None,
             root_inflight  := root_inflight local \<union> takeover_inflight local
           \<rparr>)
           shared"
proof -
  have members: "\<And>root_generation repository_data.
      (root_generation, repository_data) \<in> takeover_inflight local
      \<Longrightarrow> root_generation \<le> pending_generation (root_metadata shared)
        \<and> empty_repo_gen < root_generation
        \<and> references_present (root_store shared) repository_data"
    using takeover_inflight_ok[OF assms] by blast
  from assms show ?thesis
    unfolding root_fault_guarantee_def root_guarantee_def roots_not_above_pending_def
      roots_are_written_data_def written_roots_present_def root_inflight_ok_def
      inflight_roots_below_def inflight_references_present_def
    using members by auto
qed

subsection \<open>A component that moves keeps its guarantee\<close>

lemma sip_moved:
  assumes "system_step participants sys sys'" and "Sip_component \<in> participants"
    and "sip_guarantee (system_sip sys) ()"
  shows "sip_guarantee (system_sip sys') ()"
  using assms
  by (cases rule: system_step.cases)
     (auto intro: sip_step_guarantee sip_guarantee_write_idle sip_guarantee_restart
      simp: system_takeover_def)

lemma shard_moved:
  assumes "system_step participants sys sys'" and "Shard_component \<in> participants"
    and "shard_guarantee (system_shard sys) (shard_view (system_common sys))"
  shows "shard_guarantee (system_shard sys') (shard_view (system_common sys'))"
  using assms by (cases rule: system_step.cases) (auto intro: shard_step_guarantee)

lemma root_fault_moved:
  assumes "system_step participants sys sys'" and "Root_component \<in> participants"
    and "root_fault_guarantee (system_root sys) (root_view (system_common sys))"
  shows "root_fault_guarantee (system_root sys') (root_view (system_common sys'))"
  using assms
  by (cases rule: system_step.cases)
     (auto intro: root_fault_step_guarantee_protocol root_fault_alone_step_guarantee
         root_fault_step_guarantee takeover_root_fault_guarantee simp: system_takeover_def)

lemma root_moved:
  assumes "system_step participants sys sys'" and "Root_component \<in> participants"
    and "root_fault_guarantee (system_root sys) (root_view (system_common sys))"
  shows "root_guarantee (system_root sys') (root_view (system_common sys'))"
  using root_fault_moved[OF assms] by (simp add: root_fault_guarantee_def)

lemma finalize_moved:
  assumes "system_step participants sys sys'" and "Finalize_component \<in> participants"
    and "finalizer_guarantee (system_finalize sys) (finalize_view (system_common sys))"
  shows "finalizer_guarantee (system_finalize sys') (finalize_view (system_common sys'))"
  using assms
proof (cases rule: system_step.cases)
  case (finalize_alone finalize_after shared_after)
  with assms(3) finalizer_step_inject[of "system_finalize sys" "system_common sys" None
      finalize_after shared_after] finalizer_step_guarantee show ?thesis by auto
next
  case (finalize_request request finalize_after sip_after)
  with assms(3) show ?thesis by (auto intro: finalizer_step_guarantee)
next
  case (root_request_finalize request finalize_after root_after)
  with assms(3) show ?thesis by (auto intro: finalizer_step_guarantee)
next
  case (root_publish_finalize new_generation root_after shared_after snapshot_id expected existing new_data finalize_after sip_after)
  then have "root_store shared_after = system_store (system_common sys)"
    using root_answered_keeps_store by (auto simp: root_view_def)
  with root_publish_finalize assms(3) show ?thesis
    by (auto simp: finalize_view_root_inject intro: finalizer_step_guarantee)
next
  case (root_fail_answer_finalize root_after snapshot_id expected existing new_data finalize_after sip_after)
  with assms(3) show ?thesis
    using finalizer_fault_step_guarantee[OF assms(3)] by auto
next
  case (finalize_write_failed snapshot_id finalize_after shared_after sip_after)
  then have "finalizer_guarantee finalize_after shared_after"
    using finalizer_fault_step_guarantee[OF assms(3)] by blast
  with finalize_write_failed show ?thesis by (simp add: finalize_view_inject)
next
  case (finalize_list request finalize_after removal_after)
  with assms(3) show ?thesis by (auto intro: finalizer_step_guarantee)
next
  case master_takeover
  with assms(3) show ?thesis by (auto simp: system_takeover_def finalizer_guarantee_def)
next
  case full_cluster_restart
  with assms(3) show ?thesis by (auto simp: finalizer_guarantee_def)
qed auto

lemma delete_moved:
  assumes "system_step participants sys sys'" and "Delete_component \<in> participants"
    and "delete_guarantee (system_delete sys) (delete_view (system_common sys))"
  shows "delete_guarantee (system_delete sys') (delete_view (system_common sys'))"
  using assms
proof (cases rule: system_step.cases)
  case (delete_alone delete_after shared_after)
  with assms(3) show ?thesis by (auto intro: delete_step_guarantee)
next
  case (delete_request request sip_after delete_after)
  with assms(3) show ?thesis by (auto intro: delete_step_guarantee)
next
  case (root_request_delete request delete_after root_after)
  with assms(3) show ?thesis by (auto intro: delete_step_guarantee)
next
  case (root_publish_delete publish_generation root_after shared_after publish_run publish_rewrite publish_data delete_after publish_sip)
  then have "root_store shared_after = system_store (system_common sys)"
    using root_answered_keeps_store by (auto simp: root_view_def)
  with root_publish_delete assms(3) show ?thesis
    by (auto simp: delete_view_root_inject intro: delete_step_guarantee)
next
  case (delete_report reported_generation reported_shards delete_after sip_after)
  with assms(3) show ?thesis by (auto intro: delete_step_guarantee)
next
  case (root_fail_answer_delete root_after run rewrite_map new_data delete_after sip_after)
  with assms(3) show ?thesis
    using delete_fault_step_guarantee[OF assms(3)] by auto
next
  case (delete_write_failed key delete_after shared_after sip_after)
  then have "delete_guarantee delete_after shared_after"
    using delete_write_shard_generation_failed_guarantee[OF assms(3)] by blast
  with delete_write_failed show ?thesis by (simp add: delete_view_inject)
next
  case (delete_list request delete_after removal_after)
  with assms(3) show ?thesis by (auto intro: delete_step_guarantee)
next
  case master_takeover
  with assms(3) show ?thesis by (auto simp: system_takeover_def delete_guarantee_def)
next
  case full_cluster_restart
  with assms(3) show ?thesis by (auto simp: delete_guarantee_def)
qed auto

lemma restore_moved:
  assumes "system_step participants sys sys'" and "Restore_component \<in> participants"
    and "restore_guarantee (system_restore sys) (restore_view (system_common sys))"
  shows "restore_guarantee (system_restore sys') (restore_view (system_common sys'))"
  using assms
proof (cases rule: system_step.cases)
  case full_cluster_restart
  then show ?thesis
    by (auto simp: restore_guarantee_def restore_runs_wellformed_def restore_protects_present_def
        restore_protects_def)
qed (auto intro: restore_step_guarantee)

text \<open>
  The tails' side of a step. When the tails move alone, the shared state afterwards is the tails'
  after-state. When they receive a list from the finalizer or the delete, the other side changes
  its local state, which the protected set reads: the list is emitted by a position whose footprint
  is empty and the finalize or delete ends, so the set does not grow, and the tails' guarantee
  carries over to the state after.
\<close>

lemma removal_guarantee_protected_shrinks:
  assumes "system_removal.removal_guarantee removal_local (removal_shared_of sys)"
    and "removal_store (removal_shared_of sys') = removal_store (removal_shared_of sys)"
    and "system_protected (removal_shared_of sys') \<subseteq> system_protected (removal_shared_of sys)"
  shows "system_removal.removal_guarantee removal_local (removal_shared_of sys')"
proof -
  have "system_removal.store_shrinks (removal_shared_of sys) (removal_shared_of sys')"
    using assms(2,3) by (simp add: system_removal.store_shrinks_def)
  with assms(1) show ?thesis
    using system_removal.removal_unprotected_shrinks
    by (auto simp: system_removal.removal_guarantee_def)
qed

lemma removal_moved:
  assumes "system_step participants sys sys'" and "Removal_component \<in> participants"
    and "system_removal.removal_guarantee (system_removal sys) (removal_shared_of sys)"
  shows "system_removal.removal_guarantee (system_removal sys') (removal_shared_of sys')"
  using assms
proof (cases rule: system_step.cases)
  case (removal_alone removal_after shared_after)
  have "removal_view shared_after = removal_view (removal_shared_of sys)"
    by (rule removal_step_view[OF removal_alone(2)])
  then have "removal_view shared_after = protection_view_of sys"
    by (simp add: removal_shared_of_def)
  with removal_alone removal_shared_of_injected have "removal_shared_of sys' = shared_after" by simp
  with removal_alone assms(3) show ?thesis
    by (auto intro: system_removal.removal_step_guarantee)
next
  case (finalize_list request finalize_after removal_after)
  have guarantee: "system_removal.removal_guarantee removal_after (removal_shared_of sys)"
    by (rule system_removal.removal_step_guarantee[OF assms(3) finalize_list(3)])
  have empty: "finalize_protects finalize_after (finalize_view (system_common sys)) = {}"
    by (rule finalizer_emit_protects[OF finalize_list(2)])
  have shrink: "system_protected (removal_shared_of sys') \<subseteq> system_protected (removal_shared_of sys)"
    using finalize_list(4) empty by (auto simp: system_protected_views)
  have store: "removal_store (removal_shared_of sys') = removal_store (removal_shared_of sys)"
    by (simp add: finalize_list(4) removal_shared_of_def)
  have "system_removal.removal_guarantee removal_after (removal_shared_of sys')"
    by (rule removal_guarantee_protected_shrinks[OF guarantee store shrink])
  moreover have "system_removal sys' = removal_after" by (simp add: finalize_list(4))
  ultimately show ?thesis by simp
next
  case (delete_list request delete_after removal_after)
  have guarantee: "system_removal.removal_guarantee removal_after (removal_shared_of sys)"
    by (rule system_removal.removal_step_guarantee[OF assms(3) delete_list(3)])
  have empty: "delete_protects delete_after (delete_view (system_common sys)) = {}"
    by (rule delete_emit_protects[OF delete_list(2)])
  have shrink: "system_protected (removal_shared_of sys') \<subseteq> system_protected (removal_shared_of sys)"
    using delete_list(4) empty by (auto simp: system_protected_views)
  have store: "removal_store (removal_shared_of sys') = removal_store (removal_shared_of sys)"
    by (simp add: delete_list(4) removal_shared_of_def)
  have "system_removal.removal_guarantee removal_after (removal_shared_of sys')"
    by (rule removal_guarantee_protected_shrinks[OF guarantee store shrink])
  moreover have "system_removal sys' = removal_after" by (simp add: delete_list(4))
  ultimately show ?thesis by simp
next
  case (repository_cleanup_list old blobs containers removal_after)
  have guarantee: "system_removal.removal_guarantee removal_after (removal_shared_of sys)"
    by (rule system_removal.removal_step_guarantee[OF assms(3) repository_cleanup_list(4)])
  have "removal_shared_of sys' = removal_shared_of sys"
    by (simp add: repository_cleanup_list(5) removal_shared_of_def protection_view_of_def)
  with guarantee repository_cleanup_list(5) show ?thesis by simp
qed auto

definition either :: "bool \<Rightarrow> bool \<Rightarrow> bool"
  where "either first second = (first \<or> second)"

lemma system_step_root_cases:
  assumes "system_step participants sys sys'" and "Root_component \<in> participants"
  shows "(\<exists>shared'. (root_protocol_step
                         (system_root sys)
                         (root_view (system_common sys))
                         None
                         (system_root sys')
                         shared'
                     \<or> root_fault_alone_step
                           (system_root sys)
                           (root_view (system_common sys))
                           (system_root sys')
                           shared'
                     \<or> root_adopt_step
                           (system_root sys)
                           (root_view (system_common sys))
                           (system_root sys')
                           shared')
                    \<and> system_common sys' = root_inject shared' (system_common sys))
         \<or> (\<exists>request. root_protocol_step
                          (system_root sys)
                          (root_view (system_common sys))
                          (Some (Root_requested request))
                          (system_root sys')
                          (root_view (system_common sys))
                      \<and> system_common sys' = system_common sys
                      \<and> either (finalizer_step
                                    (system_finalize sys)
                                    (finalize_view (system_common sys))
                                    (Some (Root_write_sent request))
                                    (system_finalize sys')
                                    (finalize_view (system_common sys)))
                         (delete_step
                              (system_delete sys)
                              (delete_view (system_common sys))
                              (Some (Delete_write_sent request))
                              (system_delete sys')
                              (delete_view (system_common sys))))
         \<or> (\<exists>result shared'. root_protocol_step
                                 (system_root sys)
                                 (root_view (system_common sys))
                                 (Some (Root_answered result))
                                 (system_root sys')
                                 shared'
                             \<and> system_common sys' = root_inject shared' (system_common sys))
         \<or> (root_fault_step
                (system_root sys)
                (root_view (system_common sys))
                (Some (Root_answered Publish_failed))
                (system_root sys')
                (root_view (system_common sys))
            \<and> system_common sys' = system_common sys)
         \<or> system_takeover sys sys'
         \<or> system_restart sys sys'"
  using assms
proof (cases rule: system_step.cases)
  case (root_resolve_adopt candidate repository_data root_after shared_after sip_after)
  from root_fault_step_adopt[OF root_resolve_adopt(2)]
  have "root_adopt_step (system_root sys) (root_view (system_common sys)) root_after shared_after"
    by (auto simp: root_adopt_step_def)
  with root_resolve_adopt show ?thesis by (intro disjI1 exI[of _ shared_after]) auto
qed (auto simp: either_def)

end
