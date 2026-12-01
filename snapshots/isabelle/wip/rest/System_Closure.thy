theory System_Closure
  imports "System_Obligations" "System_Handed_Copy" "System_Unresolved_Steps"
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

subsection \<open>The environment steps satisfy the relies\<close>

lemma shard_environment:
  assumes "others_step Shard_component sys sys'" and "live_set sys"
  shows "shard_rely
             (system_shard sys)
             (shard_view (system_common sys))
             (shard_view (system_common sys'))"
  using obligation_shard_history_stays[OF assms(1)] obligation_shard_confined[OF assms(1)]
    obligation_shard_snapshot_statuses[OF assms(1,2)] obligation_shard_fresh[OF assms(1)]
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
    obligation_root_unresolved_stay[OF assms] obligation_root_inflight_stay[OF assms]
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
  from assms(2) have "root_fault_guarantee (system_root sys) (root_view (system_common sys))"
    by (simp add: system_guarantee_def root_fault_guarantee_iff)
  from root_moved[OF assms(3) True this] show ?thesis .
next
  case False
  from others_step_intro[OF assms False] have "others_step Root_component sys sys'" .
  from root_guarantee_after_rely[OF _ root_environment[OF this]] assms False
    system_step_frame_locals[OF assms(3)]
  show ?thesis by (auto simp: system_guarantee_def)
qed

lemma root_fault_closure:
  assumes "system_reachable sys" and "system_guarantee sys" and "system_step participants sys sys'"
  shows "root_fault_clauses (system_root sys') (root_view (system_common sys'))"
proof (cases "Root_component \<in> participants")
  case True
  from assms(2) have guarantee: "root_fault_guarantee (system_root sys) (root_view (system_common sys))"
    by (simp add: system_guarantee_def root_fault_guarantee_iff)
  from root_fault_moved[OF assms(3) True guarantee]
  show ?thesis
    by (simp add: root_fault_guarantee_iff)
next
  case False
  from others_step_intro[OF assms False] have "others_step Root_component sys sys'" .
  from assms(2) have "root_fault_guarantee (system_root sys) (root_view (system_common sys))"
    by (simp add: system_guarantee_def root_fault_guarantee_iff)
  from root_fault_guarantee_after_rely[OF this root_environment[OF \<open>others_step Root_component sys sys'\<close>]]
    system_step_frame_locals[OF assms(3)] False
  show ?thesis by (simp add: root_fault_guarantee_iff)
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

lemma live_set_base_step:
  assumes reachable: "system_reachable sys" and guarantee: "system_guarantee sys"
    and live: "live_set sys" and step: "system_step participants sys sys'"
  shows "live_set_base sys'"
proof -
  from live have roots: "live_root_blobs sys" and publications: "live_publications sys"
    and uuids: "live_used_uuids sys" and links: "snapshot_links sys"
    and fresh: "live_fresh_snapshots sys" and dropping: "dropping_containers sys"
    and listed: "live_delete_listed sys" and clinks: "container_links sys"
    and records: "link_records_active sys" and minted: "live_minted sys"
    and store_minted: "link_store_minted sys" and runs_minted: "link_runs_minted sys"
    and restores: "link_restores sys" and targets: "link_delete_targets sys"
    and old: "link_old_data sys" and rows: "link_restore_rows sys"
    and shard_blobs: "link_shard_blobs sys" and unique: "link_snapshot_status_unique sys"
    and finalize_results: "link_finalize_results sys" and finalize_data: "link_finalize_data sys"
    and shard_copy: "link_shard_copy sys" and data_wellformed: "link_data_wellformed sys"
    and chosen_generations: "link_generations_chosen sys" and store_typed: "link_store_typed sys"
    and shard_copy_handed: "link_handed_copy sys"
    by (simp_all add: live_set_def live_set_held_def live_set_base_def)
  from live have shard_chain: "link_shard_chain sys" and held_ok: "link_held_ok sys"
    and unresolved: "link_unresolved sys"
    by (simp_all add: live_set_def live_set_held_def)
  from unresolved have unresolved_roots: "link_unresolved_roots sys" and unresolved_rows: "link_unresolved_rows sys"
    and unresolved_cleanup: "link_unresolved_cleanup sys" and unresolved_copy: "link_unresolved_copy sys"
    by (simp_all add: link_unresolved_def)
  from links have created: "live_entries_created sys" and snapshot_status_links: "link_snapshot_statuses sys"
    by (simp_all add: snapshot_links_def)
  from links have store_link: "link_store sys" by (simp add: snapshot_links_def)
  from links have finalize_slot: "link_finalize_slot sys" and delete_slot: "link_delete_slot sys"
    by (simp_all add: snapshot_links_def)
  from clinks have statuses: "link_snapshot_statuses_init sys" and data: "link_root_data sys"
    and register: "link_register_safe sys"
    and expected: "link_expected_safe sys"
    by (simp_all add: container_links_def)
  from dropping_containers_live_containers[OF dropping]
  have containers: "live_containers sys" .
  from root_closure[OF reachable guarantee step]
  have guarantee': "root_guarantee (system_root sys') (root_view (system_common sys'))" .
  from link_restore_data_holds[OF guarantee restores targets old rows]
  have restore_data: "link_restore_data sys" .
  from live_fresh_snapshots_step[OF guarantee links containers listed fresh step]
    live_delete_listed_step[OF guarantee links listed step]
    dropping_containers_step[OF guarantee finalize_slot delete_slot register expected statuses data
      records runs_minted restore_data dropping step store_minted rows]
    live_used_uuids_step[OF guarantee uuids step]
    snapshot_links_step[OF guarantee links step]
    container_links_step[OF guarantee links clinks step]
    live_root_blobs_step[OF guarantee publications roots step]
    live_publications_step[OF guarantee publications step]
    link_records_active_step[OF statuses records step]
    live_minted_step[OF guarantee finalize_slot delete_slot register expected statuses data minted step]
    link_store_minted_step[OF guarantee minted store_minted step]
    link_runs_minted_step[OF store_minted runs_minted step]
    link_restores_step[OF restores step]
    link_delete_targets_step[OF delete_slot targets step]
    link_old_data_step[OF guarantee guarantee' finalize_slot delete_slot register expected old step]
    link_restore_rows_step[OF guarantee guarantee' restores targets old rows register unresolved_roots unresolved_rows step]
    link_shard_blobs_step[OF guarantee store_link shard_blobs step]
    link_snapshot_status_unique_step[OF guarantee created snapshot_status_links unique step]
    link_finalize_step[OF guarantee finalize_slot expected finalize_results finalize_data shard_copy step]
    link_shard_copy_step[OF guarantee roots shard_copy finalize_data expected step unresolved_roots]
    link_data_wellformed_step[OF guarantee data_wellformed data step]
    link_generations_chosen_step[OF guarantee chosen_generations data step]
    link_store_typed_step[OF guarantee store_typed step]
    link_handed_copy_step[OF guarantee roots shard_copy_handed shard_copy chosen_generations shard_chain
      held_ok finalize_data old register step unresolved_roots unresolved_copy]
  show ?thesis by (simp add: live_set_base_def)
qed

text \<open>
  The live set after a step: the clauses of the live set before the held generations by their
  step lemma, and the clauses about the held generations, which need the guarantee after the step
  (from the closure) and the clauses before them after the step.
\<close>

lemma live_set_step:
  assumes reachable: "system_reachable sys" and guarantee: "system_guarantee sys"
    and live: "live_set sys" and step: "system_step participants sys sys'"
  shows "live_set sys'"
proof -
  from finalize_closure[OF reachable guarantee step]
  have guarantee': "finalizer_guarantee (system_finalize sys') (finalize_view (system_common sys'))" .
  from root_closure[OF reachable guarantee step]
  have guarantee_root': "root_guarantee (system_root sys') (root_view (system_common sys'))" .
  from live_set_base_step[OF reachable guarantee live step]
  have base': "live_set_base sys'" .
  from live have base: "live_set_base sys" and finalize_copy: "link_finalize_copy sys"
    and delete_copy: "link_delete_copy sys" and fresh_rewrites: "link_rewrites_fresh sys"
    and exact: "link_snapshot_statuses_exact sys" and init: "link_records_init sys"
    and held_ok: "link_held_ok sys" and unlisted: "link_held_unlisted sys"
    and held_containers: "link_held_containers sys" and cleanup: "link_held_cleanup sys"
    and pending_blobs: "link_held_pending_blobs sys"
    and pending_containers: "link_held_pending_containers sys"
    and flight: "link_flight_removals sys" and report_copy: "link_report_copy sys"
    and shard_chain: "link_shard_chain sys" and success_blobs: "link_success_blobs sys"
    and unused: "link_cleanup_unused sys" and unresolved: "link_unresolved sys"
    by (simp_all add: live_set_def live_set_held_def)
  from unresolved have unresolved_roots: "link_unresolved_roots sys"
    and unresolved_cleanup: "link_unresolved_cleanup sys"
    by (simp_all add: link_unresolved_def)
  from base have typed: "link_store_typed sys" and chosen: "link_generations_chosen sys"
    and finalize_data: "link_finalize_data sys" and shard_copy: "link_shard_copy sys"
    and wellformed: "link_data_wellformed sys" and dropping: "dropping_containers sys"
    and records: "link_records_active sys" and links: "snapshot_links sys"
    and clinks: "container_links sys" and roots: "live_root_blobs sys" and old_data: "link_old_data sys"
    and handed: "link_handed_copy sys"
    by (simp_all add: live_set_base_def)
  from base' have chosen': "link_generations_chosen sys'"
    by (simp add: live_set_base_def)
  from links have finalize_slot: "link_finalize_slot sys" and delete_slot: "link_delete_slot sys"
    by (simp_all add: snapshot_links_def)
  from clinks have expected: "link_expected_safe sys" and register: "link_register_safe sys"
    by (simp_all add: container_links_def)
  have pending: "link_held_pending sys"
    using pending_blobs pending_containers by (simp add: link_held_pending_split)
  have finalize_copy': "link_finalize_copy sys'"
    by (rule link_finalize_copy_step[OF finalize_slot expected shard_copy finalize_copy step])
  have delete_copy': "link_delete_copy sys'"
    by (rule link_delete_copy_step[OF guarantee delete_slot expected shard_copy delete_copy step])
  have fresh_rewrites': "link_rewrites_fresh sys'"
    by (rule link_rewrites_fresh_step[OF chosen chosen' finalize_slot delete_slot fresh_rewrites step])
  have exact': "link_snapshot_statuses_exact sys'"
    by (rule link_snapshot_statuses_exact_step[OF exact step])
  have init': "link_records_init sys'"
    by (rule link_records_init_step[OF guarantee unlisted exact init step])
  have held_ok': "link_held_ok sys'"
    by (rule link_held_ok_step[OF guarantee typed held_ok unlisted step])
  have unlisted': "link_held_unlisted sys'"
    by (rule link_held_unlisted_step[OF guarantee typed held_ok unlisted held_containers pending step])
  have held_containers': "link_held_containers sys'"
    by (rule link_held_containers_step[OF guarantee held_containers pending dropping wellformed step])
  have cleanup': "link_held_cleanup sys'"
    by (rule link_held_cleanup_step[OF guarantee cleanup unused old_data register handed finalize_copy delete_copy
          finalize_data chosen fresh_rewrites step])
  have unused': "link_cleanup_unused sys'"
    by (rule link_cleanup_unused_step[OF guarantee roots unused fresh_rewrites old_data register shard_copy step
          unresolved_roots unresolved_cleanup])
  have report_copy': "link_report_copy sys'"
    by (rule link_report_copy_step[OF guarantee finalize_slot delete_slot report_copy step])
  have pending_blobs': "link_held_pending_blobs sys'"
    by (rule link_held_pending_blobs_step[OF guarantee guarantee' held_ok pending_blobs flight cleanup'
          report_copy step])
  have pending_containers': "link_held_pending_containers sys'"
    by (rule link_held_pending_containers_step[OF guarantee pending_containers dropping wellformed
          report_copy step])
  have flight': "link_flight_removals sys'"
    by (rule link_flight_removals_step[OF guarantee pending_blobs init records delete_slot flight step])
  have shard_chain': "link_shard_chain sys'"
    by (rule link_shard_chain_step[OF guarantee init held_ok shard_chain step])
  from base have fresh_snapshots: "live_fresh_snapshots sys" by (simp add: live_set_base_def)
  have success_blobs': "link_success_blobs sys'"
    by (rule link_success_blobs_step[OF guarantee init held_ok shard_chain fresh_snapshots success_blobs step])
  have unresolved': "link_unresolved sys'"
    by (rule link_unresolved_step[OF reachable guarantee live base' guarantee_root' guarantee' step])
  from base' finalize_copy' delete_copy' fresh_rewrites' exact' init' held_ok' unlisted' held_containers'
    cleanup' pending_blobs' pending_containers' flight' report_copy' shard_chain' success_blobs' unused'
    unresolved'
  show ?thesis by (simp add: live_set_def live_set_held_def)
qed


text \<open>
  A blob in the container of a dropped index is not protected: the protected set names only blobs
  of live indices (lemma P), and a dropped index is not live (the clause for the dropping
  containers) in the state after the step.
\<close>

lemma obligation_removal_container_blobs_unprotected:
  assumes live: "live_set sys" and others: "others_step Removal_component sys sys'"
  shows "system_removal.rely_removal_container_blobs_unprotected
             (system_removal sys)
             (removal_shared_of sys)
             (removal_shared_of sys')"
proof -
  from others obtain participants where reachable: "system_reachable sys"
    and guarantee: "system_guarantee sys" and not_removal: "Removal_component \<notin> participants"
    and step: "system_step participants sys sys'" by (auto simp: others_step_def)
  from live_set_base_step[OF reachable guarantee live step]
  have live': "live_set_base sys'" .
  from shard_closure[OF reachable guarantee live step]
  have shard': "shard_guarantee (system_shard sys')
      (shard_view (system_common sys'))" .
  from restore_closure[OF reachable guarantee step]
  have restore': "restore_guarantee (system_restore sys')
      (restore_view (system_common sys'))" .
  from live' have dropping': "dropping_containers sys'" by (simp add: live_set_base_def)
  from system_step_frame_locals[OF step] not_removal
  have same: "system_removal sys' = system_removal sys"
    by simp
  show ?thesis unfolding system_removal.rely_removal_container_blobs_unprotected_def
  proof (intro allI impI)
    fix key tail_record blob_name
    assume tail_record: "removal_records (system_removal sys) key = Some tail_record"
      and listed: "blob_name \<in> container_blobs (removal_store (removal_shared_of sys))
                                    (removal_containers_left tail_record)"
    show "blob_name \<notin> system_protected (removal_shared_of sys')" if "blob_name \<notin> system_protected (removal_shared_of sys)"
    proof
      assume protected': "blob_name \<in> system_protected (removal_shared_of sys')"
      from listed obtain index where index: "index \<in> removal_containers_left tail_record"
        and indexed: "blob_index blob_name = Some index"
        by (auto simp: container_blobs_def blobs_in_containers_def)
      from protected_blob_index_live[OF shard' restore' live' protected' indexed]
      have "index \<in> live_indices sys'" .
      moreover from tail_record index same have "index \<in> dropping sys'"
        by (auto simp: dropping_def removal_left_def ran_def)
      ultimately show False using dropping' by (simp add: dropping_containers_def)
    qed
  qed
qed

end
