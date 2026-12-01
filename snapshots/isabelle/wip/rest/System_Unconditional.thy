theory System_Unconditional
  imports "System_Listed_Blobs"
begin

section \<open>The closure theorem, unconditionally\<close>

text \<open>
  Every rely obligation of the system is now a theorem, so the closure theorem and the statement
  that the guarantee of every component holds in every reachable state have no hypothesis.
\<close>

lemma removal_environment:
  assumes "others_step Removal_component sys sys'" and "live_set sys"
  shows "system_removal.removal_rely
             (system_removal sys)
             (removal_shared_of sys)
             (removal_shared_of sys')"
  using obligation_removal_listed_blobs_unprotected[OF assms(2,1)]
    obligation_removal_container_blobs_unprotected[OF assms(2,1)]
    obligation_removal_containers_unwritten[OF assms(2,1)]
  by (simp add: system_removal.removal_rely_def)

lemma removal_closure:
  assumes "system_reachable sys" and "system_guarantee sys" and "live_set sys" and "system_step
                                                                                        participants
                                                                                        sys
                                                                                        sys'"
  shows "system_removal.removal_guarantee (system_removal sys') (removal_shared_of sys')"
proof (cases "Removal_component \<in> participants")
  case True
  with assms show ?thesis by (auto simp: system_guarantee_def intro: removal_moved)
next
  case False
  from others_step_intro[OF assms(1,2,4) False] have "others_step Removal_component sys sys'" .
  from system_removal.removal_guarantee_after_rely[OF _ removal_environment[OF this assms(3)]] assms False
    system_step_frame_locals[OF assms(4)]
  show ?thesis by (auto simp: system_guarantee_def)
qed

subsection \<open>The closure theorem\<close>

text \<open>
  Every step of the system, from a reachable state that satisfies every component's guarantee,
  preserves every component's guarantee.
\<close>

theorem system_closure:
  assumes "system_reachable sys" and "system_guarantee sys" and "live_set sys"
    and "system_step participants sys sys'"
  shows "system_guarantee sys'"
proof -
  from assms(1,2,4) have "sip_guarantee (system_sip sys') ()" by (rule sip_closure)
  moreover from assms have "shard_guarantee (system_shard sys') (shard_view (system_common sys'))"
    by (rule shard_closure)
  moreover from assms(1,2,4) have "root_guarantee (system_root sys') (root_view (system_common sys'))"
    by (rule root_closure)
  moreover from assms(1,2,4)
  have "finalizer_guarantee (system_finalize sys') (finalize_view (system_common sys'))"
    by (rule finalize_closure)
  moreover from assms(1,2,4)
  have "delete_guarantee (system_delete sys') (delete_view (system_common sys'))"
    by (rule delete_closure)
  moreover from assms
  have "system_removal.removal_guarantee (system_removal sys') (removal_shared_of sys')"
    by (rule removal_closure)
  moreover from assms(1,2,4)
  have "restore_guarantee (system_restore sys') (restore_view (system_common sys'))"
    by (rule restore_closure)
  moreover from assms(1,2,4)
  have "root_fault_clauses (system_root sys') (root_view (system_common sys'))"
    by (rule root_fault_closure)
  ultimately show ?thesis by (simp add: system_guarantee_def)
qed

lemma system_guarantee_initial: "system_initial sys \<Longrightarrow> system_guarantee sys"
  unfolding system_initial_def system_guarantee_def
  using sip_guarantee_initial[unfolded sip.guarantee_initial_def]
    shard_guarantee_initial[unfolded shard_snapshotter.guarantee_initial_def]
    root_guarantee_initial[unfolded root_protocol.guarantee_initial_def]
    finalizer_guarantee_initial[unfolded finalizer.guarantee_initial_def]
    delete_guarantee_initial[unfolded delete.guarantee_initial_def]
    system_removal.removal_guarantee_initial[unfolded system_removal.removal.guarantee_initial_def]
    restore_guarantee_initial[unfolded restore.guarantee_initial_def]
    root_fault_guarantee_initial[unfolded root_fault_guarantee_iff]
  by (elim conjE) blast

text \<open>
  The guarantee of every component and the live set hold in every reachable state of the system.
  They are proved together: the closure step needs the live set (through the obligations) and the
  preservation of the live set needs the guarantees.
\<close>

theorem system_guarantee_and_live_set:
  "system_reachable sys \<Longrightarrow> system_guarantee sys \<and> live_set sys"
proof (induction rule: system.reachable.induct)
  case (reachable_initial state)
  then show ?case by (simp add: system_guarantee_initial live_set_initial)
next
  case (reachable_step state state')
  then obtain participants where step: "system_step participants state state'"
    by (auto simp: system_any_step_def)
  from reachable_step have reachable: "system_reachable state" and guarantee: "system_guarantee state"
    and live: "live_set state" by auto
  from system_closure[OF reachable guarantee live step] live_set_step[OF reachable guarantee live step]
  show ?case by blast
qed

theorem system_guarantee_holds: "system_reachable sys \<Longrightarrow> system_guarantee sys"
  using system_guarantee_and_live_set by blast

text \<open>
  The statement without a locale: no hypothesis of any kind. Every component's guarantee
  holds in every reachable state of the system.
\<close>

theorem system_guarantee_holds_unconditional: "system_reachable sys \<Longrightarrow> system_guarantee sys"
  by (rule system_guarantee_holds)

end
