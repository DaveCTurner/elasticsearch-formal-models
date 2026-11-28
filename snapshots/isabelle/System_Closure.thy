theory System_Closure
  imports System_Obligations
begin

section \<open>The closure theorem\<close>

text \<open>
  Every step of the system, from a reachable state that satisfies every component's guarantee,
  preserves every component's guarantee, given the obligations. This is the framework's
  environment obligation applied to each component, by cases on whether the component moves.

  \<^item> A component that takes part in the step keeps its guarantee because its side of the step is a
    step of the component (@{text System_Frame}).
  \<^item> A component that does not take part keeps its local state (the frame lemma), and the step is an
    environment step for it. The obligations say that the environment step satisfies each conjunct
    of its rely, and the component proved that an environment step that satisfies its rely keeps its
    guarantee.
\<close>

context system_obligations
begin

subsection \<open>The environment steps satisfy the relies\<close>

lemma shard_environment:
  assumes "others_step Shard_component sys sys'"
  shows "shard_rely
             (system_shard sys)
             (shard_view (system_common sys))
             (shard_view (system_common sys'))"
  using obligation_shard_history_stays[OF assms] obligation_shard_confined[OF assms]
    obligation_shard_markers[OF assms] obligation_shard_fresh[OF assms]
  by (simp add: shard_rely_def)

lemma root_environment:
  assumes "others_step Root_component sys sys'"
  shows "root_rely
             (system_root sys)
             (root_view (system_common sys))
             (root_view (system_common sys'))"
  using obligation_root_register_unchanged[OF assms] obligation_root_roots_unwritten[OF assms]
    obligation_root_blobs_write_once[OF assms] obligation_root_roots_stay[OF assms]
    obligation_root_safe_data_stays[OF assms] obligation_root_references_stay[OF assms]
  by (simp add: root_rely_def)

lemma finalize_environment:
  assumes "others_step Finalize_component sys sys'"
  shows "finalizer_rely
             (system_finalize sys)
             (finalize_view (system_common sys))
             (finalize_view (system_common sys'))"
  using obligation_finalize_shard_results_stay[OF assms] obligation_finalize_expected_stays[OF assms]
    obligation_finalize_references_stay[OF assms] obligation_finalize_metadata_unwritten[OF assms]
    obligation_finalize_blobs_write_once[OF assms] obligation_finalize_fresh[OF assms]
  by (simp add: finalizer_rely_def)

lemma delete_environment:
  assumes "others_step Delete_component sys sys'"
  shows "delete_rely
             (system_delete sys)
             (delete_view (system_common sys))
             (delete_view (system_common sys'))"
  using obligation_delete_expected_stays[OF assms] obligation_delete_references_stay[OF assms]
    obligation_delete_blobs_write_once[OF assms] obligation_delete_fresh[OF assms]
  by (simp add: delete_rely_def)

lemma removal_environment:
  assumes "others_step Removal_component sys sys'"
  shows "system_removal.removal_rely
             (system_removal sys)
             (removal_shared_of sys)
             (removal_shared_of sys')"
  using obligation_removal_listed_blobs_unprotected[OF assms]
    obligation_removal_container_blobs_unprotected[OF assms]
    obligation_removal_containers_unwritten[OF assms]
  by (simp add: system_removal.removal_rely_def)

lemma restore_environment:
  assumes "others_step Restore_component sys sys'"
  shows "restore_rely
             (system_restore sys)
             (restore_view (system_common sys))
             (restore_view (system_common sys'))"
  using obligation_restore_protected_present[OF assms]
    obligation_restore_shard_snapshots_unchanged[OF assms]
  by (simp add: restore_rely_def)

subsection \<open>Each component keeps its guarantee\<close>

lemma others_step_intro:
  assumes "system_reachable sys" and "system_guarantee sys"
    and "system_step participants sys sys'" and "component \<notin> participants"
  shows "others_step component sys sys'"
  using assms by (auto simp: others_step_def)

lemma sip_closure:
  assumes "system_reachable sys" and "system_guarantee sys" and "system_step participants sys sys'"
  shows "sip_guarantee (system_sip sys') ()"
proof (cases "Sip_component \<in> participants")
  case True
  with assms show ?thesis by (auto simp: system_guarantee_def intro: sip_moved)
next
  case False
  with assms show ?thesis
    using system_step_frame_locals by (auto simp: system_guarantee_def)
qed

lemma shard_closure:
  assumes "system_reachable sys" and "system_guarantee sys" and "system_step participants sys sys'"
  shows "shard_guarantee (system_shard sys') (shard_view (system_common sys'))"
proof (cases "Shard_component \<in> participants")
  case True
  with assms show ?thesis by (auto simp: system_guarantee_def intro: shard_moved)
next
  case False
  from others_step_intro[OF assms False] have "others_step Shard_component sys sys'" .
  from shard_guarantee_after_rely[OF _ shard_environment[OF this]] assms False
    system_step_frame_locals[OF assms(3)]
  show ?thesis by (auto simp: system_guarantee_def)
qed

lemma root_closure:
  assumes "system_reachable sys" and "system_guarantee sys" and "system_step participants sys sys'"
  shows "root_guarantee (system_root sys') (root_view (system_common sys'))"
proof (cases "Root_component \<in> participants")
  case True
  with assms show ?thesis by (auto simp: system_guarantee_def intro: root_moved)
next
  case False
  from others_step_intro[OF assms False] have "others_step Root_component sys sys'" .
  from root_guarantee_after_rely[OF _ root_environment[OF this]] assms False
    system_step_frame_locals[OF assms(3)]
  show ?thesis by (auto simp: system_guarantee_def)
qed

lemma finalize_closure:
  assumes "system_reachable sys" and "system_guarantee sys" and "system_step participants sys sys'"
  shows "finalizer_guarantee (system_finalize sys') (finalize_view (system_common sys'))"
proof (cases "Finalize_component \<in> participants")
  case True
  with assms show ?thesis by (auto simp: system_guarantee_def intro: finalize_moved)
next
  case False
  from others_step_intro[OF assms False] have "others_step Finalize_component sys sys'" .
  from finalizer_guarantee_after_rely[OF _ finalize_environment[OF this]] assms False
    system_step_frame_locals[OF assms(3)]
  show ?thesis by (auto simp: system_guarantee_def)
qed

lemma delete_closure:
  assumes "system_reachable sys" and "system_guarantee sys" and "system_step participants sys sys'"
  shows "delete_guarantee (system_delete sys') (delete_view (system_common sys'))"
proof (cases "Delete_component \<in> participants")
  case True
  with assms show ?thesis by (auto simp: system_guarantee_def intro: delete_moved)
next
  case False
  from others_step_intro[OF assms False] have "others_step Delete_component sys sys'" .
  from delete_guarantee_after_rely[OF _ delete_environment[OF this]] assms False
    system_step_frame_locals[OF assms(3)]
  show ?thesis by (auto simp: system_guarantee_def)
qed

lemma removal_closure:
  assumes "system_reachable sys" and "system_guarantee sys" and "system_step participants sys sys'"
  shows "system_removal.removal_guarantee (system_removal sys') (removal_shared_of sys')"
proof (cases "Removal_component \<in> participants")
  case True
  with assms show ?thesis by (auto simp: system_guarantee_def intro: removal_moved)
next
  case False
  from others_step_intro[OF assms False] have "others_step Removal_component sys sys'" .
  from system_removal.removal_guarantee_after_rely[OF _ removal_environment[OF this]] assms False
    system_step_frame_locals[OF assms(3)]
  show ?thesis by (auto simp: system_guarantee_def)
qed

lemma restore_closure:
  assumes "system_reachable sys" and "system_guarantee sys" and "system_step participants sys sys'"
  shows "restore_guarantee (system_restore sys') (restore_view (system_common sys'))"
proof (cases "Restore_component \<in> participants")
  case True
  with assms show ?thesis by (auto simp: system_guarantee_def intro: restore_moved)
next
  case False
  from others_step_intro[OF assms False] have "others_step Restore_component sys sys'" .
  from restore_guarantee_after_rely[OF _ restore_environment[OF this]] assms False
    system_step_frame_locals[OF assms(3)]
  show ?thesis by (auto simp: system_guarantee_def)
qed

subsection \<open>The closure theorem\<close>

text \<open>
  Every step of the system, from a reachable state that satisfies every component's guarantee,
  preserves every component's guarantee.
\<close>

theorem system_closure:
  assumes "system_reachable sys" and "system_guarantee sys" and "system_step participants sys sys'"
  shows "system_guarantee sys'"
  using sip_closure[OF assms] shard_closure[OF assms] root_closure[OF assms]
    finalize_closure[OF assms] delete_closure[OF assms] removal_closure[OF assms]
    restore_closure[OF assms]
  by (simp add: system_guarantee_def)

lemma system_guarantee_initial: "system_initial sys \<Longrightarrow> system_guarantee sys"
  unfolding system_initial_def system_guarantee_def
  using sip_guarantee_initial[unfolded sip.guarantee_initial_def]
    shard_guarantee_initial[unfolded shard_snapshotter.guarantee_initial_def]
    root_guarantee_initial[unfolded root_protocol.guarantee_initial_def]
    finalizer_guarantee_initial[unfolded finalizer.guarantee_initial_def]
    delete_guarantee_initial[unfolded delete.guarantee_initial_def]
    system_removal.removal_guarantee_initial[unfolded system_removal.removal.guarantee_initial_def]
    restore_guarantee_initial[unfolded restore.guarantee_initial_def]
  by blast

text \<open>The guarantee of every component holds in every reachable state of the system.\<close>

theorem system_guarantee_holds: "system_reachable sys \<Longrightarrow> system_guarantee sys"
proof (induction rule: system.reachable.induct)
  case (reachable_initial state)
  then show ?case by (rule system_guarantee_initial)
next
  case (reachable_step state state')
  then obtain participants where "system_step participants state state'"
    by (auto simp: system_any_step_def)
  with reachable_step show ?case by (auto intro: system_closure)
qed

end

end
