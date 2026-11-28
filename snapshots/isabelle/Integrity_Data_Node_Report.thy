theory Integrity_Data_Node_Report
  imports Integrity_Data_Node_Writes
begin

section \<open>Preservation of the integrity invariant by the data node's report\<close>

text \<open>
  The last rule of @{text snapshotShard}: the report to the master, which changes the cluster state
  and removes the shard's record.
\<close>

text \<open>
  The report records the success of a shard whose shard snapshot is complete. Nothing is finalizing
  then, because a finalize requires every shard done while this shard is still assigned.
\<close>

lemma report_shard_generation_preserves_integrity_invariant:
  assumes "integrity_invariant state"
    and "report_shard_generation state state'"
  shows "integrity_invariant state'"
proof -
  from assms(2) obtain snapshot index shard new succeeded in_progress' where
    in_flight: "shard_in_flight state (index, shard) = Some (Report_shard_generation
                                                                 snapshot
                                                                 index
                                                                 shard
                                                                 new)"
    and task: "(succeeded, in_progress') =
        report_shard_success_task
            snapshot
            index
            shard
            (Shard_generation new)
            (snapshots_in_progress state)"
    and state': "state' = state\<lparr>
      snapshots_in_progress := in_progress',
      shard_in_flight       := (shard_in_flight state)((index, shard) := None)
    \<rparr>"
    by (auto simp: report_shard_generation_def)
  from assms(1) obtain
    intact0: "safe_generation_intact state"
    and corrupted0: "generation_not_corrupted state"
    and operation0: "operation_integrity state"
    and shard0: "shard_snapshot_integrity state"
    and progress0: "in_progress_integrity state"
    and typed0: "blobs_typed state"
    and owned0: "snapshot_blobs_owned state"
    and overwrite0: "no_blob_overwrite state"
    by (rule integrity_invariantE)
  from shard_snapshot_integrity_at_in_flight[OF shard0 in_flight]
  have old: "shard_pending state snapshot index shard
             \<and> shard_generation_blob_ok (blob_store state) index shard new
             \<and> shard_snapshot_blob_ok (blob_store state) index shard snapshot"
    by (simp add: shard_snapshot_integrity_at_def)
  then obtain statuses previous where
    entry: "snapshots_in_progress state snapshot = Some statuses"
    and status: "statuses (index, shard) = Some (Shard_init previous)"
    and generation_ok: "shard_generation_blob_ok (blob_store state) index shard new"
    and snapshot_ok: "shard_snapshot_blob_ok (blob_store state) index shard snapshot"
    by (auto simp: shard_pending_def)
  from task entry status have in_progress': "in_progress' = (snapshots_in_progress state)
      (snapshot \<mapsto> statuses((index, shard) \<mapsto> Shard_success (Shard_generation new)))"
    by (simp add: report_shard_success_task_def)
  have no_operation: "in_flight state = None"
  proof (cases "in_flight state")
    case (Some operation)
    from operation_integrity_in_progress[OF operation0 Some]
    obtain finalizing_statuses where
      finalizing: "snapshots_in_progress state (finalizing_snapshot operation) = Some finalizing_statuses"
      and succeeded: "all_shards_succeeded finalizing_statuses"
      by blast
    from progress0 entry finalizing have same: "finalizing_snapshot operation = snapshot"
      by (auto simp: in_progress_integrity_def)
    with finalizing entry have "finalizing_statuses = statuses" by simp
    with succeeded status show ?thesis by (auto simp: all_shards_succeeded_def)
  qed simp
  have unchanged: "blob_store state' = blob_store state" "finalized state' = finalized state"
    "in_flight state' = in_flight state"
    "generation (repository_metadata state') = generation (repository_metadata state)"
    using state' by simp_all
  have intact': "safe_generation_intact state'"
    using safe_generation_intact_cong[of state' state] intact0 unchanged by simp
  have corrupted': "generation_not_corrupted state'"
    using corrupted0 state' by (simp add: generation_not_corrupted_def)
  have operation': "operation_integrity state'"
    using no_operation unchanged by (simp add: operation_integrity_def)
  have shard': "shard_snapshot_integrity state'"
    unfolding shard_snapshot_integrity_def
  proof (intro allI impI)
    fix other operation
    assume "shard_in_flight state' other = Some operation"
    with state' have other: "other \<noteq> (index, shard)" "shard_in_flight state other = Some operation"
      by (auto split: if_splits)
    show "shard_snapshot_integrity_at state' other operation"
      by (rule shard_snapshot_integrity_other_key[OF shard0 other(2,1)])
        (use unchanged(1) store_extends_refl entry in
           \<open>auto simp: in_progress' state' shard_pending_def split: if_splits\<close>)
  qed
  have typed': "blobs_typed state'"
    using blobs_typed_cong[of state' state] typed0 unchanged by simp
  have overwrite': "no_blob_overwrite state'"
    using overwrite0 state' by (simp add: no_blob_overwrite_def)
  have progress': "in_progress_integrity state'"
  proof -
    from progress0 have
      one: "\<forall>snapshot other. snapshots_in_progress state snapshot \<noteq> None
        \<longrightarrow> snapshots_in_progress state other \<noteq> None \<longrightarrow> snapshot = other"
      and not_finalized: "\<forall>snapshot. snapshots_in_progress state snapshot \<noteq> None
          \<longrightarrow> snapshot \<notin> finalized state"
      and init: "\<forall>snapshot statuses index shard uuid.
          snapshots_in_progress state snapshot = Some statuses
          \<longrightarrow> statuses (index, shard) = Some (Shard_init (Shard_generation uuid))
          \<longrightarrow> shard_generation_blob_ok (blob_store state) index shard uuid"
      and success: "\<forall>snapshot statuses index shard reported.
          snapshots_in_progress state snapshot = Some statuses
          \<longrightarrow> statuses (index, shard) = Some (Shard_success reported)
          \<longrightarrow> shard_snapshot_blob_ok (blob_store state) index shard snapshot
            \<and> (\<forall>uuid. reported = Shard_generation uuid
                 \<longrightarrow> shard_generation_blob_ok (blob_store state) index shard uuid)"
      by (simp_all add: in_progress_integrity_def)
    have one': "\<forall>snapshot other. snapshots_in_progress state' snapshot \<noteq> None
        \<longrightarrow> snapshots_in_progress state' other \<noteq> None \<longrightarrow> snapshot = other"
      using one entry state' in_progress' by (auto split: if_splits)
    have not_finalized': "\<forall>snapshot. snapshots_in_progress state' snapshot \<noteq> None
        \<longrightarrow> snapshot \<notin> finalized state'"
      using not_finalized entry state' in_progress' by auto
    have init': "\<forall>snapshot statuses' index' shard' uuid.
        snapshots_in_progress state' snapshot = Some statuses'
        \<longrightarrow> statuses' (index', shard') = Some (Shard_init (Shard_generation uuid))
        \<longrightarrow> shard_generation_blob_ok (blob_store state') index' shard' uuid"
    proof (intro allI impI)
      fix snapshot' statuses' index' shard' uuid
      assume "snapshots_in_progress state' snapshot' = Some statuses'"
        and init_status: "statuses' (index', shard') = Some (Shard_init (Shard_generation uuid))"
      show "shard_generation_blob_ok (blob_store state') index' shard' uuid"
      proof (cases "snapshot' = snapshot")
        case True
        with \<open>snapshots_in_progress state' snapshot' = Some statuses'\<close> state' in_progress'
        have statuses': "statuses' = statuses((index, shard) \<mapsto> Shard_success (Shard_generation new))"
          by simp
        with init_status have "(index', shard') \<noteq> (index, shard)"
          by (auto split: if_splits)
        with statuses' init_status have "statuses (index', shard') = Some (Shard_init (Shard_generation uuid))"
          by auto
        from init[rule_format, OF entry this] unchanged(1)
        show ?thesis by simp
      next
        case False
        with \<open>snapshots_in_progress state' snapshot' = Some statuses'\<close> state' in_progress'
        have "snapshots_in_progress state snapshot' = Some statuses'" by simp
        from init[rule_format, OF this init_status] unchanged(1)
        show ?thesis by simp
      qed
    qed
    have success': "\<forall>snapshot' statuses' index' shard' reported.
        snapshots_in_progress state' snapshot' = Some statuses'
        \<longrightarrow> statuses' (index', shard') = Some (Shard_success reported)
        \<longrightarrow> shard_snapshot_blob_ok (blob_store state') index' shard' snapshot'
          \<and> (\<forall>uuid. reported = Shard_generation uuid
               \<longrightarrow> shard_generation_blob_ok (blob_store state') index' shard' uuid)"
    proof (intro allI impI)
      fix snapshot' statuses' index' shard' reported
      assume "snapshots_in_progress state' snapshot' = Some statuses'"
        and success_status: "statuses' (index', shard') = Some (Shard_success reported)"
      show "shard_snapshot_blob_ok (blob_store state') index' shard' snapshot'
            \<and> (\<forall>uuid. reported = Shard_generation uuid
                 \<longrightarrow> shard_generation_blob_ok (blob_store state') index' shard' uuid)"
      proof (cases "snapshot' = snapshot")
        case True
        with \<open>snapshots_in_progress state' snapshot' = Some statuses'\<close> state' in_progress'
        have statuses': "statuses' = statuses((index, shard) \<mapsto> Shard_success (Shard_generation new))"
          by simp
        show ?thesis
        proof (cases "(index', shard') = (index, shard)")
          case True
          with statuses' success_status have "reported = Shard_generation new" by simp
          with True \<open>snapshot' = snapshot\<close> generation_ok snapshot_ok unchanged(1)
          show ?thesis
            by auto
        next
          case False
          with statuses' success_status have "statuses (index', shard') = Some (Shard_success reported)"
            by auto
          from success[rule_format, OF entry this] \<open>snapshot' = snapshot\<close> unchanged(1)
          show ?thesis by simp
        qed
      next
        case False
        with \<open>snapshots_in_progress state' snapshot' = Some statuses'\<close> state' in_progress'
        have "snapshots_in_progress state snapshot' = Some statuses'" by simp
        from success[rule_format, OF this success_status] unchanged(1)
        show ?thesis by simp
      qed
    qed
    from one' not_finalized' init' success' unchanged(2)
    show ?thesis
      by (simp add: in_progress_integrity_def)
  qed
  have owned': "snapshot_blobs_owned state'"
  proof -
    from owned0 have
      part1: "\<forall>blob_name named. blob_store state blob_name \<noteq> None
          \<longrightarrow> blob_snapshot blob_name = Some named
          \<longrightarrow> named \<in> finalized state \<or> snapshots_in_progress state named \<noteq> None"
      and part2: "\<forall>index shard named.
          blob_store state (Shard_snapshot_blob index shard named) \<noteq> None
          \<longrightarrow> named \<in> finalized state
            \<or> (\<exists>statuses reported. snapshots_in_progress state named = Some statuses
                                   \<and> statuses (index, shard) = Some (Shard_success reported))
            \<or> (\<exists>operation. shard_in_flight state (index, shard) = Some operation
                           \<and> shard_snapshot_target operation = (named, index, shard)
                           \<and> shard_snapshot_written operation)"
      and part3: "in_flight state = None
          \<longrightarrow> (\<forall>snapshot. snapshots_in_progress state snapshot \<noteq> None
                \<longrightarrow> blob_store state (Snapshot_info_blob snapshot) = None
                  \<and> blob_store state (Global_metadata_blob snapshot) = None)"
      by (simp_all add: snapshot_blobs_owned_def)
    have dom: "\<And>named. (snapshots_in_progress state' named \<noteq> None)
                         = (snapshots_in_progress state named \<noteq> None)"
      using entry state' in_progress' by auto
    have part1': "\<forall>blob_name named. blob_store state' blob_name \<noteq> None
          \<longrightarrow> blob_snapshot blob_name = Some named
          \<longrightarrow> named \<in> finalized state' \<or> snapshots_in_progress state' named \<noteq> None"
      using part1 dom unchanged by metis
    have part2': "\<forall>index' shard' named.
          blob_store state' (Shard_snapshot_blob index' shard' named) \<noteq> None
          \<longrightarrow> named \<in> finalized state'
            \<or> (\<exists>statuses reported. snapshots_in_progress state' named = Some statuses
                                   \<and> statuses (index', shard') = Some (Shard_success reported))
            \<or> (\<exists>operation. shard_in_flight state' (index', shard') = Some operation
                           \<and> shard_snapshot_target operation = (named, index', shard')
                           \<and> shard_snapshot_written operation)"
    proof (intro allI impI)
      fix index' shard' named
      assume "blob_store state' (Shard_snapshot_blob index' shard' named) \<noteq> None"
      with unchanged(1) have "blob_store state (Shard_snapshot_blob index' shard' named) \<noteq> None"
        by simp
      from part2[rule_format, OF this] show
        "named \<in> finalized state'
         \<or> (\<exists>statuses reported. snapshots_in_progress state' named = Some statuses
                                \<and> statuses (index', shard') = Some (Shard_success reported))
         \<or> (\<exists>operation. shard_in_flight state' (index', shard') = Some operation
                        \<and> shard_snapshot_target operation = (named, index', shard')
                        \<and> shard_snapshot_written operation)"
      proof (elim disjE exE conjE)
        assume "named \<in> finalized state"
        then show ?thesis using unchanged(2) by simp
      next
        fix statuses' reported
        assume "snapshots_in_progress state named = Some statuses'"
          "statuses' (index', shard') = Some (Shard_success reported)"
        then show ?thesis using entry state' in_progress' status
          by (cases "named = snapshot") auto
      next
        fix operation
        assume "shard_in_flight state (index', shard') = Some operation"
          "shard_snapshot_target operation = (named, index', shard')"
          "shard_snapshot_written operation"
        then show ?thesis
        proof (cases "(index', shard') = (index, shard)")
          case True
          then have key: "index' = index" "shard' = shard" by simp_all
          from in_flight key \<open>shard_in_flight state (index', shard') = Some operation\<close>
          have "operation = Report_shard_generation snapshot index shard new" by simp
          with key \<open>shard_snapshot_target operation = (named, index', shard')\<close>
          have "named = snapshot" by simp
          with key show ?thesis using state' in_progress' by auto
        next
          case False
          with state' show ?thesis using \<open>shard_in_flight state (index', shard') = Some operation\<close>
            \<open>shard_snapshot_target operation = (named, index', shard')\<close>
            \<open>shard_snapshot_written operation\<close> by auto
        qed
      qed
    qed
    have part3': "in_flight state' = None
          \<longrightarrow> (\<forall>snapshot'. snapshots_in_progress state' snapshot' \<noteq> None
                \<longrightarrow> blob_store state' (Snapshot_info_blob snapshot') = None
                  \<and> blob_store state' (Global_metadata_blob snapshot') = None)"
      using part3 dom unchanged no_operation by metis
    from part1' part2' part3' show ?thesis by (simp add: snapshot_blobs_owned_def)
  qed
  from intact' corrupted' operation' shard' progress' typed' owned' overwrite'
  show ?thesis
    by (rule integrity_invariantI)
qed

end
