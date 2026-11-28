theory Integrity_Step
  imports Protection_Invariants
begin

section \<open>Preservation of the integrity invariant by every step\<close>

text \<open>A restore step changes only the restore records, which no clause mentions.\<close>

lemma restore_step_preserves_integrity_invariant:
  assumes "integrity_invariant state"
    and "restore_step state state'"
  shows "integrity_invariant state'"
proof -
  note same = restore_step_fields[OF assms(2)]
  have "operation_integrity state' = operation_integrity state"
    by (rule operation_integrity_cong[OF same(3) same(1) same(5)])
  moreover have "shard_snapshot_integrity state' = shard_snapshot_integrity state"
    by (rule shard_snapshot_integrity_cong[OF same(3) same(1) same(4)])
  moreover have "in_progress_integrity state' = in_progress_integrity state"
    by (rule in_progress_integrity_cong[OF same(3) same(1) same(6)])
  moreover have "blobs_typed state' = blobs_typed state"
    by (rule blobs_typed_cong[OF same(1)])
  moreover have "safe_generation_intact state' = safe_generation_intact state"
    by (rule safe_generation_intact_cong[OF same(1)]) (simp add: same(2))
  moreover have "generation_not_corrupted state' = generation_not_corrupted state"
    using same(2) by (simp add: generation_not_corrupted_def)
  moreover have "snapshot_blobs_owned state' = snapshot_blobs_owned state"
    using same by (simp add: snapshot_blobs_owned_def)
  moreover have "no_blob_overwrite state' = no_blob_overwrite state"
    using same(9) by (simp add: no_blob_overwrite_def)
  ultimately show ?thesis
    using assms(1) by (simp add: integrity_invariant_def)
qed

subsection \<open>The cleanup's delete\<close>

text \<open>
  A shard snapshot record keeps its position's clause when one blob of a cleanup's kinds, other
  than the shard generation blobs the record names, is removed.
\<close>

lemma shard_position_integrity_delete:
  assumes "shard_position_integrity state operation"
    and "blob_store state' = (blob_store state)(removed := None)"
    and "snapshots_in_progress state' = snapshots_in_progress state"
    and "cleanup_blob removed"
    and "removed \<notin> shard_record_generation_blobs operation"
  shows "shard_position_integrity state' operation"
  using assms
proof (cases operation)
  case (Read_shard_generation snapshot index shard previous)
  with assms show ?thesis
    using shard_generation_blob_ok_delete[of "blob_store state" index shard previous removed]
    by (simp add: shard_pending_def)
next
  case (Write_shard_generation_blob snapshot index shard history)
  with assms show ?thesis
    by (auto simp: shard_pending_def stored_data_blobs_def present_blobs_def)
next
  case (Write_data_blobs snapshot index shard new files outstanding)
  with assms obtain listed where
    pending: "shard_pending state snapshot index shard"
    and content: "blob_store state (Shard_generation_blob index shard new)
                  = Some (Shard_generation_content listed)"
    and files: "files \<subseteq> listed"
    and covered: "stored_data_blobs index shard listed
                  \<subseteq> present_blobs (blob_store state) \<union> Data_blob index shard ` outstanding"
    and absent: "\<forall>uuid \<in> outstanding. blob_store state (Data_blob index shard uuid) = None"
    by auto
  from assms(5) Write_data_blobs have "removed \<noteq> Shard_generation_blob index shard new" by auto
  moreover have "stored_data_blobs index shard listed
                 \<subseteq> present_blobs (blob_store state') \<union> Data_blob index shard ` outstanding"
    using covered assms(2,4) by (auto simp: stored_data_blobs_def present_blobs_def)
  ultimately show ?thesis
    using Write_data_blobs assms(2,3) pending content files absent
    by (auto simp: shard_pending_def)
next
  case (Report_shard_generation snapshot index shard new)
  with assms show ?thesis
    using shard_generation_blob_ok_delete[of "blob_store state" index shard new removed]
      shard_snapshot_blob_ok_delete[of "blob_store state" index shard snapshot removed]
    by (simp add: shard_pending_def)
qed

text \<open>
  The delete of one blob of a pending cleanup's list. The blob is not protected, so no clause
  that names a blob, a root, or a generation depends on it.
\<close>

lemma delete_old_metadata_blob_preserves_integrity_invariant:
  assumes "generation_invariant state"
    and "integrity_invariant state"
    and "protection_invariant state"
    and "delete_old_metadata_blob state state'"
  shows "integrity_invariant state'"
proof -
  from assms(4) obtain outstanding blob_name response repository_store' where
    cleanup: "Delete_old_metadata_blobs outstanding \<in> cleanup_in_flight state"
    and member: "blob_name \<in> outstanding"
    and deleted: "(response, repository_store')
                  \<in> delete_blobs_ignoring_if_not_exists {blob_name} (blob_store state)"
    and state': "state' = state\<lparr>
      blob_store        := repository_store',
      cleanup_in_flight := add_cleanup
                             (outstanding - {blob_name})
                             (cleanup_in_flight state - {Delete_old_metadata_blobs outstanding})
    \<rparr>"
    unfolding delete_old_metadata_blob_def by blast
  from assms(3) cleanup member have kind: "cleanup_blob blob_name"
    and unprotected: "blob_name \<notin> protected_blobs state"
    and below: "\<And>old. blob_name = Index_generation_blob old
                  \<Longrightarrow> old < generation (repository_metadata state)"
    by (auto simp: protection_invariant_def cleanup_blobs_removable_def cleanup_blobs_superseded_def)
  have store: "blob_store state' = (blob_store state)(blob_name := None)"
    using delete_blobs_single[OF deleted] state' by simp
  have same: "\<And>other. other \<noteq> blob_name \<Longrightarrow> blob_store state' other = blob_store state other"
    using store by simp
  have gone: "blob_store state' blob_name = None" using store by simp
  have absent_stays: "\<And>other. blob_store state other = None \<Longrightarrow> blob_store state' other = None"
    using store by simp
  have present_stays: "\<And>other. other \<noteq> blob_name \<Longrightarrow> blob_store state other \<noteq> None
                        \<Longrightarrow> blob_store state' other \<noteq> None"
    using same by simp
  have metadata: "repository_metadata state' = repository_metadata state"
    and progress: "snapshots_in_progress state' = snapshots_in_progress state"
    and in_flight: "in_flight state' = in_flight state"
    and records: "shard_in_flight state' = shard_in_flight state"
    and fin: "finalized state' = finalized state"
    and overwritten: "blob_overwritten state' = blob_overwritten state"
    using state' by simp_all
  have not_root: "blob_name \<noteq> Index_generation_blob (generation (repository_metadata state))"
    using unprotected protected_blobs_root[of state] by blast
  have not_referenced: "blob_name \<notin> referenced_blobs
      (existing_repository_data (blob_store state) (generation (repository_metadata state)))"
    using unprotected protected_blobs_referenced[of state] by blast
  from assms(2) obtain
    intact0: "safe_generation_intact state"
    and operation0: "operation_integrity state"
    and shard0: "shard_snapshot_integrity state"
    and progress0: "in_progress_integrity state"
    and typed0: "blobs_typed state"
    and owned0: "snapshot_blobs_owned state"
    and overwrite0: "no_blob_overwrite state"
    and corrupted0: "generation_not_corrupted state"
    by (rule integrity_invariantE)
  have intact': "safe_generation_intact state'"
  proof -
    from intact0 obtain repository_data where
      read: "repository_data_at (blob_store state) (generation (repository_metadata state))
             = Some repository_data"
      by (auto simp: safe_generation_intact_def intact_def)
    then have "existing_repository_data (blob_store state) (generation (repository_metadata state))
               = repository_data"
      by (simp add: existing_repository_data_def)
    with not_referenced have "blob_name \<notin> referenced_blobs repository_data" by simp
    from intact_delete[OF intact0[unfolded safe_generation_intact_def] read kind this not_root]
    show ?thesis using store metadata by (simp add: safe_generation_intact_def)
  qed
  have corrupted': "generation_not_corrupted state'"
    using corrupted0 metadata by (simp add: generation_not_corrupted_def)
  have operation': "operation_integrity state'"
    unfolding operation_integrity_def
  proof (intro allI impI)
    fix operation
    assume op': "in_flight state' = Some operation"
    with in_flight have op: "in_flight state = Some operation" by simp
    from operation0 op have old: "finalize_integrity state operation"
      by (simp add: operation_integrity_def)
    from generation_invariant_operation[OF assms(1) op]
    have generation: "generation (repository_metadata state) = finalize_expected_generation operation"
      by simp
    have protected_op: "finalize_protected_blobs operation \<subseteq> protected_blobs state"
      by (rule protected_blobs_finalize[OF op])
    show "finalize_integrity state' operation"
    proof (cases operation)
      case (Get_repository_data snapshot generations expected)
      with old show ?thesis
        using absent_stays progress by (auto simp: in_progress_matches_def)
    next
      case (Write_metadata_blobs snapshot generations expected existing metas outstanding')
      with old obtain
        matches: "in_progress_matches state snapshot generations"
        and read: "repository_data_at (blob_store state) expected = Some existing"
        and absent: "\<forall>blob_name \<in> outstanding'. blob_store state blob_name = None"
        and present: "snapshot_metadata_blobs snapshot metas - outstanding'
                      \<subseteq> present_blobs (blob_store state)"
        by auto
      from generation Write_metadata_blobs have "expected = generation (repository_metadata state)"
        by simp
      with not_root have root: "blob_name \<noteq> Index_generation_blob expected" by simp
      from read root same have "repository_data_at (blob_store state') expected = Some existing"
        by (auto simp: repository_data_at_def split: if_splits)
      moreover have "snapshot_metadata_blobs snapshot metas - outstanding'
                     \<subseteq> present_blobs (blob_store state')"
      proof
        fix other
        assume other_in: "other \<in> snapshot_metadata_blobs snapshot metas - outstanding'"
        with present have "other \<in> present_blobs (blob_store state)" by blast
        moreover from other_in kind have "other \<noteq> blob_name"
          by (auto simp: snapshot_metadata_blobs_def)
        ultimately show "other \<in> present_blobs (blob_store state')"
          using same by (auto simp: present_blobs_def)
      qed
      ultimately show ?thesis
        using Write_metadata_blobs matches absent absent_stays progress
        by (auto simp: in_progress_matches_def)
    next
      case (Write_index_gen snapshot protocol)
      with old have statuses: "\<exists>statuses. snapshots_in_progress state snapshot = Some statuses
                                          \<and> all_shards_succeeded statuses"
        and integrity: "protocol_integrity state protocol"
        by auto
      have "protocol_integrity state' protocol"
        unfolding protocol_integrity_def
      proof (intro conjI allI impI)
        fix repository_data
        assume data: "operation_repository_data protocol = Some repository_data"
        have "referenced_blobs repository_data \<subseteq> protected_blobs state"
          using protected_op data Write_index_gen
          by (auto simp: finalize_protected_blobs_protocol)
        with unprotected have not_referenced: "blob_name \<notin> referenced_blobs repository_data" by blast
        from integrity data have "reachable_blobs (blob_store state) repository_data
                                  \<subseteq> present_blobs (blob_store state)"
          by (auto simp: protocol_integrity_def)
        moreover have "blob_name \<notin> reachable_blobs (blob_store state) repository_data"
          using kind not_referenced reachable_blobs_cleanup_blob by blast
        ultimately show "reachable_blobs (blob_store state') repository_data
                         \<subseteq> present_blobs (blob_store state')"
          using store reachable_blobs_delete[OF kind not_referenced]
          by (auto simp: present_blobs_def)
      next
        assume written: "index_blob_written protocol"
        with integrity obtain repository_data new where
          data: "operation_repository_data protocol = Some repository_data"
          and claimed: "claimed_generation protocol = Some new"
          and root: "blob_store state (Index_generation_blob new)
                     = Some (Repository_data_blob repository_data)"
          by (auto simp: protocol_integrity_def)
        from generation_invariant_claim[OF assms(1) _ claimed, of snapshot] op Write_index_gen
        have "expected_generation protocol < new" by simp
        moreover from generation Write_index_gen have
          "generation (repository_metadata state) = expected_generation protocol" by simp
        ultimately have "generation (repository_metadata state) < new" by simp
        with below have "blob_name \<noteq> Index_generation_blob new" by auto
        with same root data claimed show
          "\<exists>repository_data new. operation_repository_data protocol = Some repository_data
                                 \<and> claimed_generation protocol = Some new
                                 \<and> blob_store state' (Index_generation_blob new)
                                   = Some (Repository_data_blob repository_data)"
          by auto
      next
        from integrity show "safe_blob_missing (blob_store state') protocol"
          using absent_stays by (cases protocol) (auto simp: protocol_integrity_def)
      qed
      with statuses Write_index_gen progress show ?thesis by simp
    qed
  qed
  have shard': "shard_snapshot_integrity state'"
    unfolding shard_snapshot_integrity_def
  proof (intro allI impI)
    fix key operation
    assume "shard_in_flight state' key = Some operation"
    with records have in_flight_record: "shard_in_flight state key = Some operation" by simp
    from shard0 in_flight_record have old: "shard_snapshot_integrity_at state key operation"
      by (rule shard_snapshot_integrity_at_in_flight)
    from in_flight_record have "operation \<in> ran (shard_in_flight state)" by (rule ranI)
    from protected_blobs_shard_record[OF this] unprotected
    have "blob_name \<notin> shard_record_generation_blobs operation" by blast
    from old shard_position_integrity_delete[of state operation state' blob_name,
        OF _ store progress kind this]
    show "shard_snapshot_integrity_at state' key operation"
      by (simp add: shard_snapshot_integrity_at_def)
  qed
  have progress': "in_progress_integrity state'"
  proof -
    from progress0 have
      one: "\<forall>snapshot other. snapshots_in_progress state snapshot \<noteq> None
              \<longrightarrow> snapshots_in_progress state other \<noteq> None \<longrightarrow> snapshot = other"
      and notfin: "\<forall>snapshot. snapshots_in_progress state snapshot \<noteq> None
                     \<longrightarrow> snapshot \<notin> finalized state"
      and init: "\<forall>snapshot statuses index shard uuid.
          snapshots_in_progress state snapshot = Some statuses
          \<longrightarrow> statuses (index, shard) = Some (Shard_init (Shard_generation uuid))
          \<longrightarrow> shard_generation_blob_ok (blob_store state) index shard uuid"
      and succ: "\<forall>snapshot statuses index shard reported.
          snapshots_in_progress state snapshot = Some statuses
          \<longrightarrow> statuses (index, shard) = Some (Shard_success reported)
          \<longrightarrow> shard_snapshot_blob_ok (blob_store state) index shard snapshot
            \<and> (\<forall>uuid. reported = Shard_generation uuid
                 \<longrightarrow> shard_generation_blob_ok (blob_store state) index shard uuid)"
      by (simp_all add: in_progress_integrity_def)
    have protected_generation: "\<And>snapshot statuses index shard uuid.
        snapshots_in_progress state snapshot = Some statuses
        \<Longrightarrow> (statuses (index, shard) = Some (Shard_init (Shard_generation uuid))
           \<or> statuses (index, shard) = Some (Shard_success (Shard_generation uuid)))
        \<Longrightarrow> blob_name \<noteq> Shard_generation_blob index shard uuid"
    proof -
      fix snapshot statuses index shard uuid
      assume "snapshots_in_progress state snapshot = Some statuses"
        "statuses (index, shard) = Some (Shard_init (Shard_generation uuid))
         \<or> statuses (index, shard) = Some (Shard_success (Shard_generation uuid))"
      then have "Shard_generation_blob index shard uuid \<in> status_generation_blobs statuses"
        and "statuses \<in> ran (snapshots_in_progress state)"
        by (auto simp: status_generation_blobs_def ran_def)
      with protected_blobs_status unprotected show "blob_name \<noteq> Shard_generation_blob
                                                                    index
                                                                    shard
                                                                    uuid"
        by blast
    qed
    show ?thesis
      unfolding in_progress_integrity_def
    proof (intro conjI allI impI)
      fix snapshot other
      assume "snapshots_in_progress state' snapshot \<noteq> None"
        "snapshots_in_progress state' other \<noteq> None"
      with one progress show "snapshot = other" by simp
    next
      fix snapshot
      assume "snapshots_in_progress state' snapshot \<noteq> None"
      with notfin progress fin show "snapshot \<notin> finalized state'" by simp
    next
      fix snapshot statuses index shard uuid
      assume assigned: "snapshots_in_progress state' snapshot = Some statuses"
        "statuses (index, shard) = Some (Shard_init (Shard_generation uuid))"
      from assigned(1) progress have current: "snapshots_in_progress state snapshot = Some statuses"
        by simp
      from init current assigned(2) have ok: "shard_generation_blob_ok
                                                  (blob_store state)
                                                  index
                                                  shard
                                                  uuid"
        by blast
      from protected_generation[OF current] assigned(2)
      have "blob_name \<noteq> Shard_generation_blob index shard uuid"
        by blast
      from shard_generation_blob_ok_delete[OF ok kind this] store
      show "shard_generation_blob_ok (blob_store state') index shard uuid" by simp
    next
      fix snapshot statuses index shard reported
      assume "snapshots_in_progress state' snapshot = Some statuses"
        "statuses (index, shard) = Some (Shard_success reported)"
      with progress succ have "shard_snapshot_blob_ok (blob_store state) index shard snapshot"
        by auto
      from shard_snapshot_blob_ok_delete[OF this kind] store
      show "shard_snapshot_blob_ok (blob_store state') index shard snapshot" by simp
    next
      fix snapshot statuses index shard reported uuid
      assume assigned: "snapshots_in_progress state' snapshot = Some statuses"
        "statuses (index, shard) = Some (Shard_success reported)"
        and reported: "reported = Shard_generation uuid"
      from assigned(1) progress have current: "snapshots_in_progress state snapshot = Some statuses"
        by simp
      from succ current assigned(2) reported have
        ok: "shard_generation_blob_ok (blob_store state) index shard uuid" by blast
      from protected_generation[OF current] assigned(2) reported
      have "blob_name \<noteq> Shard_generation_blob index shard uuid" by blast
      from shard_generation_blob_ok_delete[OF ok kind this] store
      show "shard_generation_blob_ok (blob_store state') index shard uuid" by simp
    qed
  qed
  have typed': "blobs_typed state'"
    using typed0 store by (auto simp: blobs_typed_def split: if_splits)
  have owned': "snapshot_blobs_owned state'"
  proof (rule snapshot_blobs_owned_step[OF owned0])
    show "\<And>other snapshot. blob_snapshot other = Some snapshot
            \<Longrightarrow> blob_store state' other = blob_store state other"
    proof -
      fix other snapshot
      assume named: "blob_snapshot other = Some snapshot"
      from kind have "blob_snapshot blob_name = None" by (cases blob_name) simp_all
      with named have "other \<noteq> blob_name" by auto
      then show "blob_store state' other = blob_store state other" by (rule same)
    qed
    show "snapshots_in_progress state' = snapshots_in_progress state" by (rule progress)
    show "finalized state' = finalized state" by (rule fin)
    show "in_flight state' = None \<Longrightarrow> in_flight state = None" using in_flight by simp
    show "\<And>key operation. shard_in_flight state key = Some operation \<Longrightarrow> shard_snapshot_written operation
            \<Longrightarrow> \<exists>operation'. shard_in_flight state' key = Some operation'
                           \<and> shard_snapshot_target operation' = shard_snapshot_target operation
                           \<and> shard_snapshot_written operation'"
      using records by auto
  qed
  have overwrite': "no_blob_overwrite state'"
    using overwrite0 overwritten by (simp add: no_blob_overwrite_def)
  from intact' corrupted' operation' shard' progress' typed' owned' overwrite'
  show ?thesis by (rule integrity_invariantI)
qed

theorem system_step_preserves_integrity_invariant:
  assumes "generation_invariant state"
    and "integrity_invariant state"
    and "protection_invariant state"
    and "system_step state state'"
  shows "integrity_invariant state'"
  using assms unfolding system_step_def
  by (blast intro:
      start_snapshot_preserves_integrity_invariant
      start_snapshot_shard_preserves_integrity_invariant
      read_shard_generation_preserves_integrity_invariant
      write_shard_generation_blob_preserves_integrity_invariant
      write_data_blob_preserves_integrity_invariant
      write_shard_snapshot_blob_preserves_integrity_invariant
      report_shard_generation_preserves_integrity_invariant
      start_finalize_snapshot_preserves_integrity_invariant
      get_repository_data_preserves_integrity_invariant
      write_metadata_blob_preserves_integrity_invariant
      start_write_index_gen_preserves_integrity_invariant
      set_pending_generation_preserves_integrity_invariant
      ensure_safe_generation_exists_preserves_integrity_invariant
      mark_repo_corrupted_preserves_integrity_invariant
      write_index_blob_preserves_integrity_invariant
      write_index_latest_preserves_integrity_invariant
      set_safe_generation_preserves_integrity_invariant
      delete_old_metadata_blob_preserves_integrity_invariant
      restore_step_preserves_integrity_invariant)

end
