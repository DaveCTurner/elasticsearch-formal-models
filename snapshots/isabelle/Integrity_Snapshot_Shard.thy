theory Integrity_Snapshot_Shard
  imports Integrity_Invariants
begin

section \<open>Preservation of the integrity invariant by the start of a snapshot\<close>

text \<open>
  The rules that start a snapshot and its shard snapshot and the read of the shard generation,
  with the helper lemmas about the blobs each operation has still to write, which the later
  theories use for every write.
\<close>


text \<open>
  Starting a snapshot adds the only entry of @{const snapshots_in_progress}. No operation is in
  flight then, because an operation in flight has its snapshot in progress. The shard has the
  generation that the safe generation's repository data records, whose blob is complete because the
  safe generation is intact.
\<close>

lemma start_snapshot_preserves_integrity_invariant:
  assumes "integrity_invariant state"
    and "start_snapshot state state'"
  shows "integrity_invariant state'"
proof -
  from assms(2) obtain snapshot index shard repository_data in_progress' where
    empty: "\<forall>other. snapshots_in_progress state other = None"
    and fresh: "snapshot \<notin> finalized state"
    and read: "repository_data_at (blob_store state) (generation (repository_metadata state))
               = Some repository_data"
    and task: "(True, in_progress') = create_snapshot_task
                                          snapshot
                                          (Map.empty((index, shard) \<mapsto>
                                             Shard_init (case shard_generations
                                                                  repository_data
                                                                  index
                                                                  shard of
                                                           Some previous \<Rightarrow> previous | None \<Rightarrow> New_shard_generation)))
                                          (snapshots_in_progress state)"
    and state': "state' = state\<lparr>snapshots_in_progress := in_progress'\<rparr>"
    by (auto simp: start_snapshot_def)
  obtain previous where
    previous: "previous = (case shard_generations repository_data index shard of
                             Some previous \<Rightarrow> previous | None \<Rightarrow> New_shard_generation)"
    by blast
  from task empty have in_progress': "in_progress' = (snapshots_in_progress state)
      (snapshot \<mapsto> Map.empty((index, shard) \<mapsto> Shard_init previous))"
    by (simp add: create_snapshot_task_def previous)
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
  have no_operation: "in_flight state = None"
  proof (cases "in_flight state")
    case (Some operation)
    from operation_integrity_in_progress[OF operation0 Some] empty
    show ?thesis by simp
  qed simp
  have no_shard: "shard_in_flight state = None"
  proof (cases "shard_in_flight state")
    case (Some operation)
    obtain target_snapshot target_index target_shard where
      target: "shard_snapshot_target operation = (target_snapshot, target_index, target_shard)"
      by (cases "shard_snapshot_target operation") auto
    from shard_snapshot_integrity_pending_in_flight[OF shard0 Some target]
    have "snapshots_in_progress state target_snapshot \<noteq> None" by (rule shard_pending_in_progress)
    with empty show ?thesis by simp
  qed simp
  have present: "reachable_blobs (blob_store state) repository_data \<subseteq> present_blobs (blob_store state)"
    using intact0 read by (auto simp: safe_generation_intact_def intact_def)
  have ok_previous: "\<forall>uuid. previous = Shard_generation uuid
                       \<longrightarrow> shard_generation_blob_ok (blob_store state) index shard uuid"
  proof (intro allI impI)
    fix uuid
    assume "previous = Shard_generation uuid"
    then have "shard_generations repository_data index shard = Some (Shard_generation uuid)"
      by (cases "shard_generations repository_data index shard") (auto simp: previous)
    from shard_generation_blob_ok_reachable[OF present this] typed0
    show "shard_generation_blob_ok (blob_store state) index shard uuid"
      by (simp add: blobs_typed_def)
  qed
  have progress': "in_progress_integrity state'"
    unfolding in_progress_integrity_def state' in_progress'
    using fresh empty ok_previous by auto
  have owned': "snapshot_blobs_owned state'"
  proof -
    from owned0 have
      named: "\<And>blob_name named. blob_store state blob_name \<noteq> None
          \<Longrightarrow> blob_snapshot blob_name = Some named
          \<Longrightarrow> named \<in> finalized state \<or> snapshots_in_progress state named \<noteq> None"
      and shard_blob: "\<And>index shard named.
          blob_store state (Shard_snapshot_blob index shard named) \<noteq> None
          \<Longrightarrow> named \<in> finalized state
            \<or> (\<exists>statuses reported. snapshots_in_progress state named = Some statuses
                                   \<and> statuses (index, shard) = Some (Shard_success reported))
            \<or> (\<exists>operation. shard_in_flight state = Some operation
                           \<and> shard_snapshot_target operation = (named, index, shard)
                           \<and> shard_snapshot_written operation)"
      by (auto simp: snapshot_blobs_owned_def)
    have "blob_store state (Snapshot_info_blob snapshot) = None"
      using named[of "Snapshot_info_blob snapshot" snapshot] fresh empty
      by (cases "blob_store state (Snapshot_info_blob snapshot)") auto
    moreover have "blob_store state (Global_metadata_blob snapshot) = None"
      using named[of "Global_metadata_blob snapshot" snapshot] fresh empty
      by (cases "blob_store state (Global_metadata_blob snapshot)") auto
    ultimately have absent: "blob_store state (Snapshot_info_blob snapshot) = None
                             \<and> blob_store state (Global_metadata_blob snapshot) = None" by blast
    show ?thesis
      unfolding snapshot_blobs_owned_def state' in_progress'
      using named shard_blob absent empty no_shard no_operation
      by auto
  qed
  show ?thesis
    using intact0 corrupted0 typed0 overwrite0 progress' owned' no_operation no_shard
    by (intro integrity_invariantI)
      (auto simp: safe_generation_intact_def generation_not_corrupted_def operation_integrity_def
         shard_snapshot_integrity_def blobs_typed_def no_blob_overwrite_def state')
qed

text \<open>
  Starting the shard snapshot on the data node changes only the data node's record. The record's
  first position is sound because the shard is assigned and, if it reads, its previous generation
  blob is complete by the cluster-state clause.
\<close>

lemma start_snapshot_shard_preserves_integrity_invariant:
  assumes "integrity_invariant state"
    and "start_snapshot_shard state state'"
  shows "integrity_invariant state'"
proof -
  from assms(2) obtain snapshot index shard statuses previous where
    no_shard: "shard_in_flight state = None"
    and entry: "snapshots_in_progress state snapshot = Some statuses"
    and status: "statuses (index, shard) = Some (Shard_init previous)"
    and state': "state' = state\<lparr>
      shard_in_flight := Some (initial_shard_position snapshot index shard previous)\<rparr>"
    by (auto simp: start_snapshot_shard_def)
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
  have pending: "shard_pending state snapshot index shard"
    using entry status by (auto simp: shard_pending_def)
  have position: "shard_snapshot_integrity_at state (initial_shard_position
                                                         snapshot
                                                         index
                                                         shard
                                                         previous)"
  proof (cases previous)
    case New_shard_generation
    with pending show ?thesis by (simp add: stored_data_blobs_def)
  next
    case (Shard_generation uuid)
    with progress0 entry status pending show ?thesis
      by (auto simp: in_progress_integrity_def)
  qed
  have shard': "shard_snapshot_integrity state'"
    unfolding shard_snapshot_integrity_def
  proof (intro allI impI)
    fix operation
    assume "shard_in_flight state' = Some operation"
    with state' have "operation = initial_shard_position snapshot index shard previous" by simp
    with position shard_snapshot_integrity_at_cong[of state' state operation] state'
    show "shard_snapshot_integrity_at state' operation" by simp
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
            \<or> (\<exists>operation. shard_in_flight state = Some operation
                           \<and> shard_snapshot_target operation = (named, index, shard)
                           \<and> shard_snapshot_written operation)"
      and part3: "in_flight state = None
          \<longrightarrow> (\<forall>snapshot. snapshots_in_progress state snapshot \<noteq> None
                \<longrightarrow> blob_store state (Snapshot_info_blob snapshot) = None
                  \<and> blob_store state (Global_metadata_blob snapshot) = None)"
      by (simp_all add: snapshot_blobs_owned_def)
    have part2': "\<forall>index shard named.
          blob_store state' (Shard_snapshot_blob index shard named) \<noteq> None
          \<longrightarrow> named \<in> finalized state'
            \<or> (\<exists>statuses reported. snapshots_in_progress state' named = Some statuses
                                   \<and> statuses (index, shard) = Some (Shard_success reported))
            \<or> (\<exists>operation. shard_in_flight state' = Some operation
                           \<and> shard_snapshot_target operation = (named, index, shard)
                           \<and> shard_snapshot_written operation)"
    proof (intro allI impI)
      fix index shard named
      assume "blob_store state' (Shard_snapshot_blob index shard named) \<noteq> None"
      with part2 no_shard state' show
        "named \<in> finalized state'
         \<or> (\<exists>statuses reported. snapshots_in_progress state' named = Some statuses
                                \<and> statuses (index, shard) = Some (Shard_success reported))
         \<or> (\<exists>operation. shard_in_flight state' = Some operation
                        \<and> shard_snapshot_target operation = (named, index, shard)
                        \<and> shard_snapshot_written operation)"
        by auto
    qed
    show ?thesis
      unfolding snapshot_blobs_owned_def
      using part1 part3 part2' state' by simp
  qed
  have intact': "safe_generation_intact state'"
    using safe_generation_intact_cong[of state' state] intact0 state' by simp
  have corrupted': "generation_not_corrupted state'"
    using corrupted0 state' by (simp add: generation_not_corrupted_def)
  have operation': "operation_integrity state'"
    using operation_integrity_cong[of state' state] operation0 state' by simp
  have progress': "in_progress_integrity state'"
    using in_progress_integrity_cong[of state' state] progress0 state' by simp
  have typed': "blobs_typed state'"
    using blobs_typed_cong[of state' state] typed0 state' by simp
  have overwrite': "no_blob_overwrite state'"
    using overwrite0 state' by (simp add: no_blob_overwrite_def)
  show ?thesis
    by (rule integrity_invariantI[OF intact' corrupted' operation' shard' progress' typed' owned'
          overwrite'])
qed

text \<open>
  Reading the previous shard generation blob leaves the store as it is. The history it returns is
  the content of a blob whose data blobs are present, because the clause of the position says that
  the blob is complete.
\<close>

lemma read_shard_generation_preserves_integrity_invariant:
  assumes "integrity_invariant state"
    and "read_shard_generation state state'"
  shows "integrity_invariant state'"
proof -
  from assms(2) obtain snapshot index shard previous history repository_store' where
    in_flight: "shard_in_flight state = Some (Read_shard_generation snapshot index shard previous)"
    and read: "(Blob_content (Shard_generation_content history), repository_store') \<in>
        read_blob (Shard_generation_blob index shard previous) (blob_store state)"
    and state': "state' = state\<lparr>
      blob_store      := repository_store',
      shard_in_flight := Some (Write_shard_generation_blob snapshot index shard history)
    \<rparr>"
    by (auto simp: read_shard_generation_def)
  from read_blob_store[OF read] have store: "repository_store' = blob_store state" .
  from read have content: "blob_store state (Shard_generation_blob index shard previous)
                           = Some (Shard_generation_content history)"
    by (simp add: read_blob_def split: option.splits)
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
  from shard0 in_flight have old: "shard_snapshot_integrity_at state
      (Read_shard_generation snapshot index shard previous)"
    by (simp add: shard_snapshot_integrity_def)
  then have pending: "shard_pending state snapshot index shard"
    and ok: "shard_generation_blob_ok (blob_store state) index shard previous"
    by simp_all
  from ok content have "stored_data_blobs index shard history \<subseteq> present_blobs (blob_store state)"
    by (auto simp: shard_generation_blob_ok_def)
  with pending have new: "shard_snapshot_integrity_at state
      (Write_shard_generation_blob snapshot index shard history)"
    by simp
  have unchanged: "snapshots_in_progress state' = snapshots_in_progress state"
    "blob_store state' = blob_store state" "in_flight state' = in_flight state"
    "finalized state' = finalized state"
    "generation (repository_metadata state') = generation (repository_metadata state)"
    using state' store by simp_all
  have shard': "shard_snapshot_integrity state'"
    unfolding shard_snapshot_integrity_def
  proof (intro allI impI)
    fix operation
    assume "shard_in_flight state' = Some operation"
    with state' have "operation = Write_shard_generation_blob snapshot index shard history" by simp
    with new shard_snapshot_integrity_at_cong[of state' state operation] unchanged
    show "shard_snapshot_integrity_at state' operation" by simp
  qed
  have owned': "snapshot_blobs_owned state'"
    by (rule snapshot_blobs_owned_step[OF owned0 _ unchanged(1) unchanged(4)])
      (use state' store in_flight unchanged(3) in simp_all)
  show ?thesis
    by (rule integrity_invariantI)
      (use safe_generation_intact_cong[of state' state] intact0 unchanged
         corrupted0 state' operation_integrity_cong[of state' state] operation0
         in_progress_integrity_cong[of state' state] progress0
         blobs_typed_cong[of state' state] typed0 overwrite0 shard' owned' in
         \<open>simp_all add: generation_not_corrupted_def no_blob_overwrite_def\<close>)
qed

subsection \<open>Writes by the data node\<close>

text \<open>The blobs the master writes or reads: the root blobs and the snapshot's metadata blobs.\<close>

primrec master_blob :: "blob_name \<Rightarrow> bool"
  where "master_blob (Index_generation_blob root_generation) = True"
  | "master_blob Index_latest_blob = True"
  | "master_blob (Snapshot_info_blob snapshot) = True"
  | "master_blob (Global_metadata_blob snapshot) = True"
  | "master_blob (Index_metadata_blob index uuid) = True"
  | "master_blob (Shard_generation_blob index shard uuid) = False"
  | "master_blob (Shard_snapshot_blob index shard snapshot) = False"
  | "master_blob (Data_blob index shard uuid) = False"

text \<open>The blob the root-blob protocol requires to stay absent.\<close>

primrec protocol_absent_names :: "write_index_gen \<Rightarrow> blob_name set"
  where "protocol_absent_names (Set_pending_generation repository_data expected) = {}"
  | "protocol_absent_names (Ensure_safe_generation_exists repository_data expected new) = {}"
  | "protocol_absent_names (Mark_repo_corrupted expected) = {Index_generation_blob expected}"
  | "protocol_absent_names (Write_index_blob repository_data expected new) = {}"
  | "protocol_absent_names (Write_index_latest repository_data expected new) = {}"
  | "protocol_absent_names (Set_safe_generation repository_data expected new) = {}"

text \<open>The blobs a finalize requires to stay absent: those it has still to write.\<close>

primrec finalize_absent_names :: "finalize_snapshot \<Rightarrow> blob_name set"
  where "finalize_absent_names (Get_repository_data snapshot generations expected) =
    {Snapshot_info_blob snapshot, Global_metadata_blob snapshot}"
  | "finalize_absent_names (Write_metadata_blobs
                                snapshot
                                generations
                                expected
                                existing
                                metas
                                outstanding)
     =
      outstanding"
  | "finalize_absent_names (Write_index_gen snapshot protocol) = protocol_absent_names protocol"

lemma master_blob_finalize_absent:
  assumes "outstanding_confined operation"
    and "blob_name \<in> finalize_absent_names operation"
  shows "master_blob blob_name"
proof (cases operation)
  case (Get_repository_data snapshot generations expected)
  with assms show ?thesis by auto
next
  case (Write_metadata_blobs snapshot generations expected existing metas outstanding)
  with assms show ?thesis
    by (auto simp: snapshot_metadata_blobs_def subset_iff)
next
  case (Write_index_gen snapshot protocol)
  with assms show ?thesis by (cases protocol) auto
qed

text \<open>
  A write that creates a blob that is absent, and that no step of the master's finalize waits for,
  preserves the finalize's clauses.
\<close>

lemma finalize_integrity_extends:
  assumes "finalize_integrity state operation"
    and "store_extends (blob_store state) (blob_store state')"
    and "snapshots_in_progress state' = snapshots_in_progress state"
    and "\<And>blob_name. blob_store state blob_name = None \<Longrightarrow> blob_store state' blob_name \<noteq> None
           \<Longrightarrow> blob_name \<notin> finalize_absent_names operation"
  shows "finalize_integrity state' operation"
proof (cases operation)
  case (Get_repository_data snapshot generations expected)
  have absent: "\<And>blob_name. blob_name \<in> {Snapshot_info_blob snapshot, Global_metadata_blob snapshot}
                  \<Longrightarrow> blob_store state blob_name = None \<Longrightarrow> blob_store state' blob_name = None"
  proof -
    fix blob_name
    assume member: "blob_name \<in> {Snapshot_info_blob snapshot, Global_metadata_blob snapshot}"
      and none: "blob_store state blob_name = None"
    from member Get_repository_data have "blob_name \<in> finalize_absent_names operation" by simp
    with assms(4)[of blob_name] none show "blob_store state' blob_name = None"
      by (cases "blob_store state' blob_name") auto
  qed
  from assms(1,3) Get_repository_data absent show ?thesis
    by (simp add: in_progress_matches_def)
next
  case (Write_metadata_blobs snapshot generations expected existing metas outstanding)
  note case_ = this
  from assms(1) case_ have
    matches: "in_progress_matches state snapshot generations"
    and read: "repository_data_at (blob_store state) expected = Some existing"
    and absent: "\<forall>blob_name \<in> outstanding. blob_store state blob_name = None"
    and present: "snapshot_metadata_blobs snapshot metas - outstanding \<subseteq> present_blobs (blob_store state)"
    by simp_all
  have absent': "\<forall>blob_name \<in> outstanding. blob_store state' blob_name = None"
  proof
    fix blob_name
    assume member: "blob_name \<in> outstanding"
    with absent have "blob_store state blob_name = None" by blast
    with assms(4)[of blob_name] member case_ show "blob_store state' blob_name = None"
      by (cases "blob_store state' blob_name") auto
  qed
  from matches assms(3) have "in_progress_matches state' snapshot generations"
    by (simp add: in_progress_matches_def)
  moreover from repository_data_at_extends[OF assms(2) read] have
    "repository_data_at (blob_store state') expected = Some existing" .
  moreover from present store_extends_present[OF assms(2)] have
    "snapshot_metadata_blobs snapshot metas - outstanding \<subseteq> present_blobs (blob_store state')"
    by blast
  ultimately show ?thesis using absent' case_ by simp
next
  case (Write_index_gen snapshot protocol)
  from assms(1) Write_index_gen have
    progress: "\<exists>statuses. snapshots_in_progress state snapshot = Some statuses
                          \<and> all_shards_succeeded statuses"
    and integrity: "protocol_integrity state protocol"
    by simp_all
  from integrity have
    refs: "\<forall>repository_data. operation_repository_data protocol = Some repository_data
             \<longrightarrow> reachable_blobs (blob_store state) repository_data
                 \<subseteq> present_blobs (blob_store state)"
    and written: "index_blob_written protocol
                  \<longrightarrow> (\<exists>repository_data new.
                         operation_repository_data protocol = Some repository_data
                         \<and> claimed_generation protocol = Some new
                         \<and> blob_store state (Index_generation_blob new)
                           = Some (Repository_data_blob repository_data))"
    and missing: "safe_blob_missing (blob_store state) protocol"
    by (simp_all add: protocol_integrity_def)
  have refs': "\<forall>repository_data. operation_repository_data protocol = Some repository_data
             \<longrightarrow> reachable_blobs (blob_store state') repository_data
                 \<subseteq> present_blobs (blob_store state')"
    using refs reachable_blobs_present_extends[OF assms(2)] by blast
  have written': "index_blob_written protocol
                  \<longrightarrow> (\<exists>repository_data new.
                         operation_repository_data protocol = Some repository_data
                         \<and> claimed_generation protocol = Some new
                         \<and> blob_store state' (Index_generation_blob new)
                           = Some (Repository_data_blob repository_data))"
    using written assms(2) by (auto simp: store_extends_def)
  have missing': "safe_blob_missing (blob_store state') protocol"
  proof (cases protocol)
    case (Mark_repo_corrupted expected)
    with missing have "expected \<noteq> empty_repo_gen"
      "blob_store state (Index_generation_blob expected) = None" by simp_all
    moreover from assms(4)[of "Index_generation_blob expected"] Mark_repo_corrupted
      Write_index_gen
    have "blob_store state' (Index_generation_blob expected) = None"
      by (cases "blob_store state' (Index_generation_blob expected)") (use calculation in auto)
    ultimately show ?thesis using Mark_repo_corrupted by simp
  qed (use missing in simp_all)
  from progress assms(3) refs' written' missing' Write_index_gen
  show ?thesis
    by (simp add: protocol_integrity_def)
qed

text \<open>
  A fresh UUID names no blob: every UUID in a blob's name has been used, and the fresh one has not.
\<close>

lemma fresh_uuid_blob_absent:
  assumes "generation_invariant state"
    and "uuid \<notin> used_uuids state"
    and "blob_uuid blob_name = Some uuid"
  shows "blob_store state blob_name = None"
proof (rule ccontr)
  assume "blob_store state blob_name \<noteq> None"
  with assms(3) have "uuid \<in> stored_uuids (blob_store state)" by (auto simp: stored_uuids_def)
  with generation_invariant_stored_uuids[OF assms(1)] assms(2)
  show False by blast
qed

text \<open>A store that only grows keeps the cluster-state clauses, because blobs stay complete.\<close>

lemma in_progress_integrity_extends:
  assumes "in_progress_integrity state"
    and "store_extends (blob_store state) (blob_store state')"
    and "snapshots_in_progress state' = snapshots_in_progress state"
    and "finalized state' = finalized state"
  shows "in_progress_integrity state'"
proof -
  from assms(1) have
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
  have init': "\<forall>snapshot statuses index shard uuid.
        snapshots_in_progress state' snapshot = Some statuses
        \<longrightarrow> statuses (index, shard) = Some (Shard_init (Shard_generation uuid))
        \<longrightarrow> shard_generation_blob_ok (blob_store state') index shard uuid"
  proof (intro allI impI)
    fix snapshot statuses index shard uuid
    assume "snapshots_in_progress state' snapshot = Some statuses"
      "statuses (index, shard) = Some (Shard_init (Shard_generation uuid))"
    with assms(3) have "snapshots_in_progress state snapshot = Some statuses" by simp
    from init[rule_format, OF this \<open>statuses (index, shard) = _\<close>]
    show "shard_generation_blob_ok (blob_store state') index shard uuid"
      by (rule shard_generation_blob_ok_extends[OF assms(2)])
  qed
  have success': "\<forall>snapshot statuses index shard reported.
        snapshots_in_progress state' snapshot = Some statuses
        \<longrightarrow> statuses (index, shard) = Some (Shard_success reported)
        \<longrightarrow> shard_snapshot_blob_ok (blob_store state') index shard snapshot
          \<and> (\<forall>uuid. reported = Shard_generation uuid
               \<longrightarrow> shard_generation_blob_ok (blob_store state') index shard uuid)"
  proof (intro allI impI)
    fix snapshot statuses index shard reported
    assume "snapshots_in_progress state' snapshot = Some statuses"
      "statuses (index, shard) = Some (Shard_success reported)"
    with assms(3) have "snapshots_in_progress state snapshot = Some statuses" by simp
    from success[rule_format, OF this \<open>statuses (index, shard) = _\<close>]
    show "shard_snapshot_blob_ok (blob_store state') index shard snapshot
          \<and> (\<forall>uuid. reported = Shard_generation uuid
               \<longrightarrow> shard_generation_blob_ok (blob_store state') index shard uuid)"
      using shard_generation_blob_ok_extends[OF assms(2)] shard_snapshot_blob_ok_extends[OF assms(2)]
      by blast
  qed
  from one not_finalized assms(3,4) init' success'
  show ?thesis
    by (simp add: in_progress_integrity_def)
qed

text \<open>
  A write of the data node creates a blob that is absent, and none of the master's blobs. It leaves
  the clauses of the safe generation, of the master's operation, of the snapshots in progress and
  of the blob contents intact.
\<close>

lemma data_node_write_integrity:
  assumes "generation_invariant state"
    and "integrity_invariant state"
    and "blob_store state' = (blob_store state)(blob_name \<mapsto> content)"
    and "blob_store state blob_name = None"
    and "content_fits blob_name content"
    and "\<not> master_blob blob_name"
    and "repository_metadata state' = repository_metadata state"
    and "snapshots_in_progress state' = snapshots_in_progress state"
    and "finalized state' = finalized state"
    and "in_flight state' = in_flight state"
  shows "safe_generation_intact state'
         \<and> generation_not_corrupted state'
         \<and> operation_integrity state'
         \<and> in_progress_integrity state'
         \<and> blobs_typed state'"
proof -
  from assms(2) obtain
    intact0: "safe_generation_intact state"
    and corrupted0: "generation_not_corrupted state"
    and operation0: "operation_integrity state"
    and progress0: "in_progress_integrity state"
    and typed0: "blobs_typed state"
    by (rule integrity_invariantE)
  have extends: "store_extends (blob_store state) (blob_store state')"
    using assms(3,4) store_extends_write by simp
  have intact': "safe_generation_intact state'"
    using intact0 intact_extends[OF _ extends] assms(7)
    by (simp add: safe_generation_intact_def)
  have corrupted': "generation_not_corrupted state'"
    using corrupted0 assms(7) by (simp add: generation_not_corrupted_def)
  have operation': "operation_integrity state'"
    unfolding operation_integrity_def
  proof (intro allI impI)
    fix operation
    assume "in_flight state' = Some operation"
    with assms(10) have in_flight: "in_flight state = Some operation" by simp
    with operation0 have old: "finalize_integrity state operation"
      by (simp add: operation_integrity_def)
    from assms(1) in_flight have confined: "outstanding_confined operation"
      by (rule generation_invariant_confined)
    show "finalize_integrity state' operation"
    proof (rule finalize_integrity_extends[OF old extends assms(8)])
      fix name
      assume "blob_store state name = None" "blob_store state' name \<noteq> None"
      with assms(3) have "name = blob_name" by (auto split: if_splits)
      with assms(6) master_blob_finalize_absent[OF confined]
      show "name \<notin> finalize_absent_names operation"
        by blast
    qed
  qed
  have progress': "in_progress_integrity state'"
    by (rule in_progress_integrity_extends[OF progress0 extends assms(8,9)])
  have typed': "blobs_typed state'"
    using typed0 assms(3,5) by (auto simp: blobs_typed_def split: if_splits)
  from intact' corrupted' operation' progress' typed'
  show ?thesis by blast
qed

end
