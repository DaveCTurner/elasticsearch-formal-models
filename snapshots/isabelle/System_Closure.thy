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
  assumes "others_step Shard_component sys sys'" and "live_set sys"
  shows "shard_rely
             (system_shard sys)
             (shard_view (system_common sys))
             (shard_view (system_common sys'))"
  using obligation_shard_history_stays[OF assms(1)] obligation_shard_confined[OF assms(1)]
    obligation_shard_markers[OF assms(1,2)] obligation_shard_fresh[OF assms(1)]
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
  assumes "others_step Removal_component sys sys'" and "live_set sys"
  shows "system_removal.removal_rely
             (system_removal sys)
             (removal_shared_of sys)
             (removal_shared_of sys')"
  using obligation_removal_listed_blobs_unprotected[OF assms(2,1)]
    obligation_removal_container_blobs_unprotected[OF assms(2,1)]
    obligation_removal_containers_unwritten[OF assms(2,1)]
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
  assumes "system_reachable sys" and "system_guarantee sys" and "live_set sys" and "system_step
                                                                                        participants
                                                                                        sys
                                                                                        sys'"
  shows "shard_guarantee (system_shard sys') (shard_view (system_common sys'))"
proof (cases "Shard_component \<in> participants")
  case True
  with assms show ?thesis by (auto simp: system_guarantee_def intro: shard_moved)
next
  case False
  from others_step_intro[OF assms(1,2,4) False] have "others_step Shard_component sys sys'" .
  from shard_guarantee_after_rely[OF _ shard_environment[OF this assms(3)]] assms False
    system_step_frame_locals[OF assms(4)]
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
  by blast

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
  from live have roots: "live_root_blobs state" and publications: "live_publications state"
    and uuids: "live_used_uuids state" and links: "snapshot_links state"
    and fresh: "live_fresh_snapshots state" and dropping: "dropping_containers state"
    and listed: "live_delete_listed state" and clinks: "container_links state"
    and records: "link_records_active state" and minted: "live_minted state"
    and store_minted: "link_store_minted state" and runs_minted: "link_runs_minted state"
    and restores: "link_restores state" and targets: "link_delete_targets state"
    and old: "link_old_data state" and rows: "link_restore_rows state"
    and shard_blobs: "link_shard_blobs state" and unique: "link_marker_unique state"
    and finalize_results: "link_finalize_results state" and finalize_data: "link_finalize_data state"
    and shard_copy: "link_shard_copy state" and data_wellformed: "link_data_wellformed state"
    by (simp_all add: live_set_def)
  from links have created: "live_entries_created state" and marker_links: "link_markers state"
    by (simp_all add: snapshot_links_def)
  from links have store_link: "link_store state" by (simp add: snapshot_links_def)
  from links have finalize_slot: "link_finalize_slot state" and delete_slot: "link_delete_slot state"
    by (simp_all add: snapshot_links_def)
  from clinks have markers: "link_markers_init state" and data: "link_root_data state"
    and results: "link_results state" and register: "link_register_safe state"
    and expected: "link_expected_safe state"
    by (simp_all add: container_links_def)
  from dropping_containers_live_containers[OF dropping]
  have containers: "live_containers state" .
  from system_closure[OF reachable guarantee live step]
  have guarantee': "system_guarantee state'" .
  from link_restore_data_holds[OF guarantee restores targets old rows]
  have restore_data: "link_restore_data state" .
  from system_closure[OF reachable guarantee live step]
    live_fresh_snapshots_step[OF guarantee links containers listed fresh step]
    live_delete_listed_step[OF guarantee links listed step]
    dropping_containers_step[OF guarantee finalize_slot delete_slot register expected results markers data
      records runs_minted restore_data dropping step]
    live_used_uuids_step[OF guarantee uuids step]
    snapshot_links_step[OF guarantee links step]
    container_links_step[OF guarantee links clinks step]
    live_root_blobs_step[OF guarantee publications roots step]
    live_publications_step[OF guarantee publications step]
    link_records_active_step[OF markers records step]
    live_minted_step[OF guarantee finalize_slot delete_slot register expected results markers data minted step]
    link_store_minted_step[OF guarantee minted store_minted step]
    link_runs_minted_step[OF store_minted runs_minted step]
    link_restores_step[OF restores step]
    link_delete_targets_step[OF delete_slot targets step]
    link_old_data_step[OF guarantee guarantee' finalize_slot delete_slot register expected old step]
    link_restore_rows_step[OF guarantee guarantee' restores targets old rows step]
    link_shard_blobs_step[OF guarantee store_link shard_blobs step]
    link_marker_unique_step[OF guarantee created marker_links unique step]
    link_finalize_step[OF guarantee finalize_slot expected finalize_results finalize_data shard_copy step]
    link_shard_copy_step[OF guarantee roots shard_copy finalize_data step]
    link_data_wellformed_step[OF guarantee data_wellformed data step]
  show ?case by (simp add: live_set_def)
qed

theorem system_guarantee_holds: "system_reachable sys \<Longrightarrow> system_guarantee sys"
  using system_guarantee_and_live_set by blast

end

end
