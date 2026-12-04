theory System_Restore_Safety
  imports System_Scheduling_Safety
begin

section \<open>Restore alongside create and delete\<close>

text \<open>
  A restore reads the blobs of one snapshot, one blob per step, while snapshots are created and
  deleted. It is safe because the master does not delete a snapshot that has a restore in progress
  (SIP-G7), because the blobs a restore may still read are in the protected set that no removal
  touches (RS-G2, the in-use marker and the restore footprint), and because a restore reads
  the store and writes nothing (RS-G1). A restore whose marker is set started from the data at the
  safe generation (the marker task's check, A26, JAVA-9).
\<close>

text \<open>A restore never writes or removes a blob and never uses a UUID: the step leaves the store as it was.\<close>

lemma restore_step_common:
  assumes "system_step participants sys sys'" and "Restore_component \<in> participants"
  shows "system_common sys' = system_common sys \<or> restarted sys sys'"
  using assms
proof (cases rule: system_step.cases)
  case (restore_alone restore_after shared_after)
  from restore_step_shared[OF restore_alone(2)] have "shared_after = restore_view (system_common sys)" .
  with restore_alone show ?thesis by (simp add: restore_inject_def restore_view_def)
next
  case (restore_marker marker restore_after sip_after)
  then show ?thesis by simp
next
  case full_cluster_restart
  then show ?thesis by (simp add: restarted_def)
qed (use assms in simp_all)

theorem restore_writes_nothing:
  assumes "system_step participants sys sys'" and "Restore_component \<in> participants"
  shows "system_store (system_common sys') = system_store (system_common sys)"
    and "chosen_uuids (system_common sys') = chosen_uuids (system_common sys)"
  using restore_step_common[OF assms]
  by (auto simp: restarted_def)

text \<open>
  The in-use rule. While a restore runs, every blob it may still read (the blobs of its footprint:
  the snapshot-level metadata blobs, the index metadata blobs, the shard-level @{text "snap-"} blob and
  the data blobs still to be read) is present, and no step removes it: the removal tails skip
  everything in the protected set, which contains the footprint of every restore.
\<close>

theorem restore_footprint_present_and_kept:
  assumes "system_reachable sys" and "restore_runs (system_restore sys) key = Some run"
    and "blob_name \<in> restore_run_protects (system_store (system_common sys)) run"
    and "system_step participants sys sys'"
  shows "system_store (system_common sys) blob_name \<noteq> None"
    and "system_store (system_common sys') blob_name = system_store (system_common sys) blob_name"
proof -
  from system_guarantee_and_live_set[OF assms(1)] have guarantee: "system_guarantee sys" by blast
  from guarantee have "restore_guarantee (system_restore sys) (restore_view (system_common sys))"
    by (simp add: system_guarantee_def)
  then have present: "restore_protects (system_restore sys) (restore_view (system_common sys))
                        \<subseteq> present_blobs (restore_store (restore_view (system_common sys)))"
    by (simp add: restore_guarantee_def restore_protects_present_def)
  from assms(2,3) have in_footprint: "blob_name \<in> restore_protects (system_restore sys) (restore_view (system_common sys))"
    by (auto simp: restore_protects_def restore_view_def split: option.splits intro!: UN_I[of key])
  with present show "system_store (system_common sys) blob_name \<noteq> None"
    by (auto simp: present_blobs_def restore_view_def)
  then have "system_store (system_common sys') blob_name = system_store (system_common sys) blob_name
             \<or> (system_store (system_common sys') blob_name = None
                \<and> blob_name \<notin> system_protected (removal_shared_of sys))"
    using system_step_store(1)[OF guarantee assms(4)] by blast
  moreover have "blob_name \<in> system_protected (removal_shared_of sys)"
    using in_footprint
    by (auto simp: system_protected_def removal_shared_of_def protection_view_of_def restore_footprint_state_def
        restore_view_def)
  ultimately show "system_store (system_common sys') blob_name = system_store (system_common sys) blob_name"
    by blast
qed

text \<open>
  A restore reads only present blobs: every blob the next step of a restore reads (RS-G2, the read
  finds its blob, so a restore of a finalized snapshot never reads a blob that is not there).
\<close>

theorem restore_reads_present_blobs:
  assumes "system_reachable sys" and "restore_runs (system_restore sys) key = Some run"
    and "blob_name \<in> restore_run_next_reads run"
  shows "system_store (system_common sys) blob_name \<noteq> None"
proof -
  from system_guarantee_and_live_set[OF assms(1)] have guarantee: "system_guarantee sys" by blast
  from guarantee have "restore_guarantee (system_restore sys) (restore_view (system_common sys))"
    by (simp add: system_guarantee_def)
  then have "restore_protects (system_restore sys) (restore_view (system_common sys))
                        \<subseteq> present_blobs (restore_store (restore_view (system_common sys)))"
    by (simp add: restore_guarantee_def restore_protects_present_def)
  moreover from assms(2,3) have "blob_name \<in> restore_next_reads (system_restore sys)"
    unfolding restore_next_reads_def by (intro UN_I[of key]) simp_all
  ultimately show ?thesis
    using restore_next_reads_protected[of "system_restore sys" "restore_view (system_common sys)"]
    by (auto simp: present_blobs_def restore_view_def)
qed

text \<open>
  A snapshot with a running restore is never a delete target: no deletion entry of the master names
  it, and neither does the delete that is in flight (SIP-G7: the master does not start a delete of a
  snapshot it holds a restore marker for, and does not start a restore of one a delete covers).
\<close>

theorem restoring_snapshot_not_delete_target:
  assumes "system_reachable sys" and "restore_runs (system_restore sys) key = Some run"
  shows "restore_run_snapshot run \<in> set (restores (system_sip sys))"
    and "\<And>deletion. deletion \<in> set (deletions (system_sip sys))
           \<Longrightarrow> restore_run_snapshot run \<notin> deletion_snapshots deletion"
    and "\<And>position. system_delete sys = Some position \<Longrightarrow> \<not> delete_position_emitting position
           \<Longrightarrow> restore_run_snapshot run \<notin> delete_position_targets position"
proof -
  from system_guarantee_and_live_set[OF assms(1)] have live: "live_set sys" by blast
  then have restores: "link_restores sys" and targets: "link_delete_targets sys"
    by (simp_all add: live_set_def live_set_held_def live_set_base_def)
  from link_restores_marker[OF restores assms(2)] show marker: "restore_run_snapshot run \<in> set (restores (system_sip sys))" .
  from sip_guarantee_of_reachable(2)[OF assms(1)] have "restores_not_deleted (system_sip sys)"
    by (simp add: exclusion_def)
  with marker show not_covered: "\<And>deletion. deletion \<in> set (deletions (system_sip sys))
           \<Longrightarrow> restore_run_snapshot run \<notin> deletion_snapshots deletion"
    by (auto simp: restores_not_deleted_def)
  show "\<And>position. system_delete sys = Some position \<Longrightarrow> \<not> delete_position_emitting position
           \<Longrightarrow> restore_run_snapshot run \<notin> delete_position_targets position"
  proof -
    fix position
    assume "system_delete sys = Some position" and "\<not> delete_position_emitting position"
    with targets obtain deletion where "deletion \<in> set (deletions (system_sip sys))"
      "delete_position_targets position \<subseteq> deletion_snapshots deletion"
      by (auto simp: link_delete_targets_def)
    with not_covered show "restore_run_snapshot run \<notin> delete_position_targets position" by blast
  qed
qed

theorem restoring_snapshot_not_delete_started:
  assumes "system_reachable sys" and "restore_runs (system_restore sys) key = Some run"
    and "finalized sys (restore_run_snapshot run)"
  shows "\<not> delete_started sys (restore_run_snapshot run)"
proof -
  from system_guarantee_and_live_set[OF assms(1)] have live: "live_set sys" by blast
  from restoring_snapshot_not_delete_target(2)[OF assms(1,2)]
  have not_covered: "\<And>deletion. deletion \<in> set (deletions (system_sip sys))
           \<Longrightarrow> restore_run_snapshot run \<notin> deletion_snapshots deletion" .
  from live have "link_unresolved sys" and register: "link_register_safe sys"
    by (simp_all add: live_set_def live_set_held_def live_set_base_def container_links_def)
  then have unresolved_rows: "link_unresolved_rows sys" by (simp add: link_unresolved_def)
  from assms(3) obtain data where at: "repository_data_at (system_store (system_common sys))
                                          (safe_generation (system_sip sys)) = Some data"
    and member: "restore_run_snapshot run \<in> snapshots data" by (auto simp: finalized_def)
  from at register have "register_data sys = Some data"
    by (simp add: register_data_def link_register_safe_def)
  from not_covered unresolved_rows[unfolded link_unresolved_rows_def] assms(2) this member
  show ?thesis by (auto simp: delete_started_def)
qed

text \<open>
  So a finalized snapshot that a restore is reading stays finalized and restorable in every step: a
  delete cannot remove it from the data while the restore runs.
\<close>

theorem restoring_snapshot_stays:
  assumes "system_reachable sys" and "system_reachable sys'" and "system_step participants sys sys'"
    and "restore_runs (system_restore sys) key = Some run"
    and "finalized sys (restore_run_snapshot run)"
  shows "finalized sys' (restore_run_snapshot run)"
    and "restorable
             (system_store (system_common sys'))
             (safe_generation (system_sip sys'))
             (restore_run_snapshot run)"
proof -
  from restoring_snapshot_not_delete_started[OF assms(1,4,5)]
  have "finalized sys' (restore_run_snapshot run)"
    using finalized_stays[OF assms(1,2,3,5)] by blast
  then show "finalized sys' (restore_run_snapshot run)" .
  from created_snapshot_restorable[OF assms(2) \<open>finalized sys' (restore_run_snapshot run)\<close>]
  show "restorable
            (system_store (system_common sys'))
            (safe_generation (system_sip sys'))
            (restore_run_snapshot run)" .
qed


subsection \<open>A running restore's snapshot is in the data at the safe generation\<close>

text \<open>
  Every running restore of a snapshot has the snapshot in the repository data at the safe generation.
  A restore's marker task checks that the data it read is that data (A26), the data only gains snapshots (a finalize)
  or loses ones that no restore reads (a delete, SIP-G7), and the other rules leave the safe data alone.
  The cleanup's list of stale root blobs names only snapshots absent from that data, so it never names
  the @{text "snap-"} or @{text "meta-"} blob of a restore's snapshot.
\<close>

lemma sip_step_marker_safe:
  assumes "sip_step state (Some (Receive_restore_marker marker)) state'"
  shows "safe_generation state' = safe_generation state"
  using assms by (cases rule: sip_step.cases) auto

lemma new_run_frame:
  assumes "system_step participants sys sys'"
    and "restore_runs (system_restore sys) key = None"
    and "restore_runs (system_restore sys') key = Some run"
  shows "safe_generation (system_sip sys') = safe_generation (system_sip sys)
         \<and> system_common sys' = system_common sys"
proof -
  have member: "Restore_component \<in> participants"
  proof (rule ccontr)
    assume "Restore_component \<notin> participants"
    from system_step_frame_locals[OF assms(1)] this assms(2,3)
    show False by simp
  qed
  from assms(1) member show ?thesis
  proof (cases rule: system_step.cases)
    case (restore_alone restore_after shared_after)
    from restore_step_inner[OF restore_alone(2)] have "(restore_runs restore_after key = None) =
        (restore_runs (system_restore sys) key = None)" by blast
    with assms(2,3) restore_alone have False by simp
    then show ?thesis ..
  next
    case (restore_marker marker restore_after sip_after)
    from sip_step_marker_safe[OF restore_marker(3)] restore_marker
    show ?thesis by simp
  next
    case full_cluster_restart
    with assms(3) show ?thesis by simp
  qed simp_all
qed

theorem link_restore_snapshot_in_data:
  assumes "system_reachable sys" and "restore_runs (system_restore sys) key = Some run"
  shows "finalized sys (restore_run_snapshot run)"
  using assms
proof (induction arbitrary: key run rule: system.reachable.induct)
  case (reachable_initial state)
  then show ?case by (simp add: system_initial_def restore_initial_def)
next
  case (reachable_step state state')
  from reachable_step(2) obtain participants where step: "system_step participants state state'"
    by (auto simp: system_any_step_def)
  have reach': "system_reachable state'" using reachable_step(1,2) by (rule system.reachable_step)
  from restore_run_source[OF step reachable_step.prems]
  show ?case
  proof (elim disjE exE conjE)
    fix run0
    assume run0: "restore_runs (system_restore state) key = Some run0"
      and snap: "restore_run_snapshot run0 = restore_run_snapshot run"
    from reachable_step.IH[OF run0] snap
    have "finalized state (restore_run_snapshot run0)" by simp
    from restoring_snapshot_stays(1)[OF reachable_step(1) reach' step run0 this] snap
    show ?thesis by simp
  next
    assume none: "restore_runs (system_restore state) key = None"
      and member: "restore_run_snapshot run \<in> snapshots (restore_run_data run)"
      and at: "repository_data_at (system_store (system_common state)) (safe_generation (system_sip state))
                = Some (restore_run_data run)"
    from new_run_frame[OF step none reachable_step.prems] at member
    show ?thesis by (simp add: finalized_def)
  qed
qed

subsection \<open>The marker task creates shards only for the safe data, and a started restore never misses an object\<close>

text \<open>
  The task's check (A26, @{const restore_task_checks}) is what the restore component's start guard
  needs: a snapshot found in the data at the safe generation is restorable there, in every reachable
  state (@{thm created_snapshot_restorable}). So the component's guard that the snapshot is
  restorable in the data the master read adds no assumption to a restore whose task passed the check.
\<close>

theorem restore_task_check_restorable:
  assumes "system_reachable sys"
    and "repository_data_at (system_store (system_common sys)) (safe_generation (system_sip sys)) = Some data"
    and "snapshot_id \<in> snapshots data"
  shows "restorable_data (system_store (system_common sys)) data snapshot_id"
proof -
  from assms(2,3) have "finalized sys snapshot_id" by (auto simp: finalized_def)
  from System_Snapshot_Safety.created_snapshot_restorable[OF assms(1) this] assms(2)
  show ?thesis by (auto simp: restorable_def)
qed

text \<open>
  No shard restore exists, and no in-use marker is set, for a restore whose resolved data was not the
  safe data when the marker task ran: every entry of @{const restore_runs} that is new in a step
  holds the data at the safe generation, no root lies above it, and the snapshot is in it. (A restore
  whose master read stale data stays a read record, and fails there or waits: it has no shard.)
\<close>

theorem restore_shards_only_after_task_check:
  assumes "system_step participants sys sys'"
    and "restore_runs (system_restore sys') key = Some run"
    and "restore_runs (system_restore sys) key = None"
  shows "repository_data_at (system_store (system_common sys)) (safe_generation (system_sip sys))
           = Some (restore_run_data run)
         \<and> pending_generation (system_metadata (system_common sys))
             = generation (system_metadata (system_common sys))
         \<and> restore_run_snapshot run \<in> snapshots (restore_run_data run)"
  using restore_run_source[OF assms(1,2)] assms(3) by auto

text \<open>
  RS-G2 strengthened: a restore whose marker is set never finds an object missing. Every blob its
  next step reads, the shard-level @{text "snap-"} blob of a shard and every data blob it names, is
  in the store (@{thm restore_reads_present_blobs}), so the read that would fail the restore with a
  missing object is not enabled. The residual is a read of a blob that is being overwritten
  (@{const restore_read_fails} through @{const read_blob_failed}, A23, JAVA-17: the file store's
  overwrite window on a derived name), which is a failure of the read and not a missing object.
\<close>

theorem restore_started_no_missing_object:
  assumes "system_reachable sys" and "restore_runs (system_restore sys) key = Some run"
    and "blob_name \<in> restore_run_next_reads run"
  shows "system_store (system_common sys) blob_name \<noteq> None"
  using restore_reads_present_blobs[OF assms] .


end
