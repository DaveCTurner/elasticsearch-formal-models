theory Integrity_Invariants
  imports Generation_Invariants
begin

section \<open>Integrity invariants\<close>

text \<open>
  The root blob the repository's safe generation names is intact, and the corruption detector
  never fires. They rest on the write-before-reference order: every operation in flight has
  written the blobs it will reference before it references them, and the new root blob is written
  before the safe generation moves to it. The clauses say, for each position of the data node's
  shard snapshot and of the master's finalize, what has been written by then, and which blobs
  that operation still has to write are absent, so that its writes create blobs and never
  replace one.
\<close>

subsection \<open>Clauses\<close>

text \<open>The safe generation is intact.\<close>

definition safe_generation_intact :: "system_state \<Rightarrow> bool"
  where "safe_generation_intact state =
    intact (blob_store state) (generation (repository_metadata state))"

text \<open>The safe generation is never the corrupted sentinel.\<close>

definition generation_not_corrupted :: "system_state \<Rightarrow> bool"
  where "generation_not_corrupted state =
    (generation (repository_metadata state) \<noteq> corrupted_repo_gen)"

text \<open>
  What the root-blob protocol relies on at each position. The blobs its @{type repository_data}
  references are present. After its root blob is written, that blob holds the data. At the
  position that follows a missing safe-generation blob, the blob is missing and the generation is
  not the empty one.
\<close>

text \<open>At the position after a missing safe-generation blob, the blob is missing.\<close>

primrec safe_blob_missing :: "repository_blob_store \<Rightarrow> write_index_gen \<Rightarrow> bool"
  where "safe_blob_missing repository_store (Set_pending_generation repository_data expected) = True"
  | "safe_blob_missing repository_store (Ensure_safe_generation_exists repository_data expected new) =
    True"
  | "safe_blob_missing repository_store (Mark_repo_corrupted expected) =
    (expected \<noteq> empty_repo_gen
     \<and> repository_store (Index_generation_blob expected) = None)"
  | "safe_blob_missing repository_store (Write_index_blob repository_data expected new) = True"
  | "safe_blob_missing repository_store (Write_index_latest repository_data expected new) = True"
  | "safe_blob_missing repository_store (Set_safe_generation repository_data expected new) = True"

definition protocol_integrity :: "system_state \<Rightarrow> write_index_gen \<Rightarrow> bool"
  where "protocol_integrity state position =
    ((\<forall>repository_data.
        operation_repository_data position = Some repository_data
        \<longrightarrow> reachable_blobs (blob_store state) repository_data \<subseteq> present_blobs (blob_store state))
     \<and> (index_blob_written position
        \<longrightarrow> (\<exists>repository_data new.
               operation_repository_data position = Some repository_data
               \<and> claimed_generation position = Some new
               \<and> blob_store state (Index_generation_blob new)
                 = Some (Repository_data_blob repository_data)))
     \<and> safe_blob_missing (blob_store state) position)"

text \<open>
  The snapshot is in progress and every shard of it has reported success, with the generations the
  finalize captured.
\<close>

definition in_progress_matches ::
  "system_state \<Rightarrow> snapshot_id \<Rightarrow> (index_id \<times> shard_id \<Rightarrow> shard_generation option) \<Rightarrow> bool"
  where "in_progress_matches state snapshot generations =
    (\<exists>statuses. snapshots_in_progress state snapshot = Some statuses
                \<and> all_shards_succeeded statuses
                \<and> generations = success_generations statuses)"

text \<open>
  The finalize at each position. At every position the snapshot is in progress with every shard
  done. Before the metadata is written the root metadata blobs are absent. While it is being
  written, the existing data is the data at the expected generation, the blobs still to write are
  absent, and the others are present. At the protocol positions the clauses of the protocol hold.
\<close>

primrec finalize_integrity :: "system_state \<Rightarrow> finalize_snapshot \<Rightarrow> bool"
  where "finalize_integrity state (Get_repository_data snapshot generations expected) =
    (in_progress_matches state snapshot generations
     \<and> blob_store state (Snapshot_info_blob snapshot) = None
     \<and> blob_store state (Global_metadata_blob snapshot) = None)"
  | "finalize_integrity state (Write_metadata_blobs
                                   snapshot
                                   generations
                                   expected
                                   existing
                                   metas
                                   outstanding)
     =
    (in_progress_matches state snapshot generations
     \<and> repository_data_at (blob_store state) expected = Some existing
     \<and> (\<forall>blob_name \<in> outstanding. blob_store state blob_name = None)
     \<and> snapshot_metadata_blobs snapshot metas - outstanding \<subseteq> present_blobs (blob_store state))"
  | "finalize_integrity state (Write_index_gen snapshot protocol) =
    ((\<exists>statuses. snapshots_in_progress state snapshot = Some statuses
                 \<and> all_shards_succeeded statuses)
     \<and> protocol_integrity state protocol)"

definition operation_integrity :: "system_state \<Rightarrow> bool"
  where "operation_integrity state =
    (\<forall>operation. in_flight state = Some operation \<longrightarrow> finalize_integrity state operation)"

text \<open>The shard is assigned to a data node: its status in cluster state is still @{const Shard_init}.\<close>

definition shard_pending :: "system_state \<Rightarrow> snapshot_id \<Rightarrow> index_id \<Rightarrow> shard_id \<Rightarrow> bool"
  where "shard_pending state snapshot index shard =
    (\<exists>statuses previous. snapshots_in_progress state snapshot = Some statuses
                         \<and> statuses (index, shard) = Some (Shard_init previous))"

text \<open>
  The shard snapshot at each position. At every position the shard is still assigned. Before the
  new generation blob is written, the history it will list is present, as is the previous
  generation blob when it is read. After it is written, the blob lists the new files and the history,
  and every stored data blob it lists is present or still outstanding, and the outstanding ones are
  absent. When the shard snapshot is complete, both the new generation blob and the shard-level
  @{text "snap-"} blob are complete.
\<close>

primrec shard_snapshot_integrity_at :: "system_state \<Rightarrow> snapshot_shard \<Rightarrow> bool"
  where "shard_snapshot_integrity_at state (Read_shard_generation snapshot index shard previous) =
    (shard_pending state snapshot index shard
     \<and> shard_generation_blob_ok (blob_store state) index shard previous)"
  | "shard_snapshot_integrity_at state (Write_shard_generation_blob snapshot index shard history) =
    (shard_pending state snapshot index shard
     \<and> stored_data_blobs index shard history \<subseteq> present_blobs (blob_store state))"
  | "shard_snapshot_integrity_at state (Write_data_blobs snapshot index shard new files outstanding) =
    (shard_pending state snapshot index shard
     \<and> (\<exists>listed. blob_store state (Shard_generation_blob index shard new)
                 = Some (Shard_generation_content listed)
                 \<and> files \<subseteq> listed
                 \<and> stored_data_blobs index shard listed
                   \<subseteq> present_blobs (blob_store state) \<union> Data_blob index shard ` outstanding)
     \<and> (\<forall>uuid \<in> outstanding. blob_store state (Data_blob index shard uuid) = None))"
  | "shard_snapshot_integrity_at state (Report_shard_generation snapshot index shard new) =
    (shard_pending state snapshot index shard
     \<and> shard_generation_blob_ok (blob_store state) index shard new
     \<and> shard_snapshot_blob_ok (blob_store state) index shard snapshot)"

definition shard_snapshot_integrity :: "system_state \<Rightarrow> bool"
  where "shard_snapshot_integrity state =
    (\<forall>operation. shard_in_flight state = Some operation
       \<longrightarrow> shard_snapshot_integrity_at state operation)"

text \<open>
  The snapshots in progress. At most one snapshot is in progress, and it is not finalized. A shard
  that is assigned a previous generation has that generation's blob complete, and a shard that
  has reported success has its shard-level @{text "snap-"} blob and its new generation blob
  complete.
\<close>

definition in_progress_integrity :: "system_state \<Rightarrow> bool"
  where "in_progress_integrity state =
    ((\<forall>snapshot other. snapshots_in_progress state snapshot \<noteq> None
        \<longrightarrow> snapshots_in_progress state other \<noteq> None \<longrightarrow> snapshot = other)
     \<and> (\<forall>snapshot. snapshots_in_progress state snapshot \<noteq> None
          \<longrightarrow> snapshot \<notin> finalized state)
     \<and> (\<forall>snapshot statuses index shard uuid.
          snapshots_in_progress state snapshot = Some statuses
          \<longrightarrow> statuses (index, shard) = Some (Shard_init (Shard_generation uuid))
          \<longrightarrow> shard_generation_blob_ok (blob_store state) index shard uuid)
     \<and> (\<forall>snapshot statuses index shard reported.
          snapshots_in_progress state snapshot = Some statuses
          \<longrightarrow> statuses (index, shard) = Some (Shard_success reported)
          \<longrightarrow> shard_snapshot_blob_ok (blob_store state) index shard snapshot
            \<and> (\<forall>uuid. reported = Shard_generation uuid
                 \<longrightarrow> shard_generation_blob_ok (blob_store state) index shard uuid)))"

text \<open>Every blob holds content of the kind its name says.\<close>

definition blobs_typed :: "system_state \<Rightarrow> bool"
  where "blobs_typed state =
    (\<forall>blob_name content. blob_store state blob_name = Some content
       \<longrightarrow> content_fits blob_name content)"

text \<open>
  Blobs named after a snapshot exist only for a snapshot that is in progress or finalized. The
  shard snapshot blob of a shard exists only if the shard has reported success, the snapshot is
  finalized, or the data node has just written it. While nothing is finalizing a snapshot in
  progress, its root metadata blobs are absent. Together with the freshness of UUIDs, this is
  what makes every write of the model create a blob that is absent.
\<close>

definition snapshot_blobs_owned :: "system_state \<Rightarrow> bool"
  where "snapshot_blobs_owned state =
    ((\<forall>blob_name snapshot. blob_store state blob_name \<noteq> None
        \<longrightarrow> blob_snapshot blob_name = Some snapshot
        \<longrightarrow> snapshot \<in> finalized state \<or> snapshots_in_progress state snapshot \<noteq> None)
     \<and> (\<forall>index shard snapshot.
          blob_store state (Shard_snapshot_blob index shard snapshot) \<noteq> None
          \<longrightarrow> snapshot \<in> finalized state
            \<or> (\<exists>statuses reported. snapshots_in_progress state snapshot = Some statuses
                                   \<and> statuses (index, shard) = Some (Shard_success reported))
            \<or> (\<exists>operation. shard_in_flight state = Some operation
                           \<and> shard_snapshot_target operation = (snapshot, index, shard)
                           \<and> shard_snapshot_written operation))
     \<and> (in_flight state = None
        \<longrightarrow> (\<forall>snapshot. snapshots_in_progress state snapshot \<noteq> None
              \<longrightarrow> blob_store state (Snapshot_info_blob snapshot) = None
                \<and> blob_store state (Global_metadata_blob snapshot) = None)))"

text \<open>No write that may replace a blob ever found its target present.\<close>

definition no_blob_overwrite :: "system_state \<Rightarrow> bool"
  where "no_blob_overwrite state = (\<not> blob_overwritten state)"

definition integrity_invariant :: "system_state \<Rightarrow> bool"
  where "integrity_invariant state =
    (safe_generation_intact state
     \<and> generation_not_corrupted state
     \<and> operation_integrity state
     \<and> shard_snapshot_integrity state
     \<and> in_progress_integrity state
     \<and> blobs_typed state
     \<and> snapshot_blobs_owned state
     \<and> no_blob_overwrite state)"

lemmas integrity_clause_defs = integrity_invariant_def safe_generation_intact_def
  generation_not_corrupted_def operation_integrity_def shard_snapshot_integrity_def
  in_progress_integrity_def blobs_typed_def snapshot_blobs_owned_def no_blob_overwrite_def

lemma integrity_invariant_initial:
  "initial_state state \<Longrightarrow> integrity_invariant state"
  by (simp add: initial_state_def integrity_clause_defs initial_repository_metadata_def
      intact_def repository_data_at_def reachable_blobs_empty corrupted_repo_gen_def
      empty_repo_gen_def present_blobs_def)

lemma integrity_invariantE:
  assumes "integrity_invariant state"
  obtains "safe_generation_intact state" "generation_not_corrupted state" "operation_integrity state"
    "shard_snapshot_integrity state" "in_progress_integrity state" "blobs_typed state"
    "snapshot_blobs_owned state" "no_blob_overwrite state"
  using assms by (simp add: integrity_invariant_def)

lemma integrity_invariantI:
  "safe_generation_intact state \<Longrightarrow> generation_not_corrupted state \<Longrightarrow> operation_integrity state
    \<Longrightarrow> shard_snapshot_integrity state \<Longrightarrow> in_progress_integrity state \<Longrightarrow> blobs_typed state
    \<Longrightarrow> snapshot_blobs_owned state \<Longrightarrow> no_blob_overwrite state \<Longrightarrow> integrity_invariant state"
  by (simp add: integrity_invariant_def)

subsection \<open>Helper lemmas\<close>

text \<open>An operation in flight has its snapshot in progress, with every shard done.\<close>

lemma finalize_integrity_in_progress:
  "finalize_integrity state operation
    \<Longrightarrow> \<exists>statuses. snapshots_in_progress state (finalizing_snapshot operation) = Some statuses
                 \<and> all_shards_succeeded statuses"
  by (cases operation) (auto simp: in_progress_matches_def)

lemma operation_integrity_in_progress:
  "operation_integrity state \<Longrightarrow> in_flight state = Some operation
    \<Longrightarrow> \<exists>statuses. snapshots_in_progress state (finalizing_snapshot operation) = Some statuses
                 \<and> all_shards_succeeded statuses"
  by (auto simp: operation_integrity_def dest: finalize_integrity_in_progress)

lemma shard_snapshot_integrity_pending:
  "shard_snapshot_integrity_at state operation
    \<Longrightarrow> shard_snapshot_target operation = (snapshot, index, shard)
    \<Longrightarrow> shard_pending state snapshot index shard"
  by (cases operation) auto

lemma shard_snapshot_integrity_pending_in_flight:
  "shard_snapshot_integrity state \<Longrightarrow> shard_in_flight state = Some operation
    \<Longrightarrow> shard_snapshot_target operation = (snapshot, index, shard)
    \<Longrightarrow> shard_pending state snapshot index shard"
  by (auto simp: shard_snapshot_integrity_def dest: shard_snapshot_integrity_pending)

lemma shard_pending_in_progress:
  "shard_pending state snapshot index shard \<Longrightarrow> snapshots_in_progress state snapshot \<noteq> None"
  by (auto simp: shard_pending_def)

text \<open>With the finalize intact, the existing data it holds is the intact safe generation's data.\<close>

lemma existing_data_reachable:
  assumes "safe_generation_intact state"
    and "generation (repository_metadata state) = expected"
    and "repository_data_at (blob_store state) expected = Some existing"
  shows "reachable_blobs (blob_store state) existing \<subseteq> present_blobs (blob_store state)"
  using assms by (auto simp: safe_generation_intact_def intact_def)

text \<open>The clauses of the operations depend only on the blob store and the snapshots in progress.\<close>

lemma shard_snapshot_integrity_at_cong:
  "snapshots_in_progress state' = snapshots_in_progress state \<Longrightarrow> blob_store state' = blob_store state
    \<Longrightarrow> shard_snapshot_integrity_at state' operation = shard_snapshot_integrity_at state operation"
  by (cases operation) (simp_all add: shard_pending_def)

lemma finalize_integrity_cong:
  "snapshots_in_progress state' = snapshots_in_progress state \<Longrightarrow> blob_store state' = blob_store state
    \<Longrightarrow> finalize_integrity state' operation = finalize_integrity state operation"
  by (cases operation) (simp_all add: in_progress_matches_def protocol_integrity_def)

lemma operation_integrity_cong:
  assumes "snapshots_in_progress state' = snapshots_in_progress state"
    and "blob_store state' = blob_store state"
    and "in_flight state' = in_flight state"
  shows "operation_integrity state' = operation_integrity state"
  using assms finalize_integrity_cong[OF assms(1,2)] by (simp add: operation_integrity_def)

lemma shard_snapshot_integrity_cong:
  assumes "snapshots_in_progress state' = snapshots_in_progress state"
    and "blob_store state' = blob_store state"
    and "shard_in_flight state' = shard_in_flight state"
  shows "shard_snapshot_integrity state' = shard_snapshot_integrity state"
  using assms shard_snapshot_integrity_at_cong[OF assms(1,2)]
  by (simp add: shard_snapshot_integrity_def)

lemma in_progress_integrity_cong:
  assumes "snapshots_in_progress state' = snapshots_in_progress state"
    and "blob_store state' = blob_store state"
    and "finalized state' = finalized state"
  shows "in_progress_integrity state' = in_progress_integrity state"
  using assms by (simp add: in_progress_integrity_def)

lemma blobs_typed_cong:
  "blob_store state' = blob_store state \<Longrightarrow> blobs_typed state' = blobs_typed state"
  by (simp add: blobs_typed_def)

lemma safe_generation_intact_cong:
  "blob_store state' = blob_store state
    \<Longrightarrow> generation (repository_metadata state') = generation (repository_metadata state)
    \<Longrightarrow> safe_generation_intact state' = safe_generation_intact state"
  by (simp add: safe_generation_intact_def)

text \<open>
  A step that leaves every blob named after a snapshot alone, keeps the cluster state and the
  master's record, and does not drop a record that has written its @{text "snap-"} blob, preserves
  the ownership clause.
\<close>

lemma snapshot_blobs_owned_step:
  assumes "snapshot_blobs_owned state"
    and "\<And>blob_name snapshot. blob_snapshot blob_name = Some snapshot
           \<Longrightarrow> blob_store state' blob_name = blob_store state blob_name"
    and "snapshots_in_progress state' = snapshots_in_progress state"
    and "finalized state' = finalized state"
    and "in_flight state' = None \<Longrightarrow> in_flight state = None"
    and "\<And>operation. shard_in_flight state = Some operation \<Longrightarrow> shard_snapshot_written operation
           \<Longrightarrow> \<exists>operation'. shard_in_flight state' = Some operation'
                          \<and> shard_snapshot_target operation' = shard_snapshot_target operation
                          \<and> shard_snapshot_written operation'"
  shows "snapshot_blobs_owned state'"
proof -
  from assms(1) have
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
    assume present': "blob_store state' (Shard_snapshot_blob index shard named) \<noteq> None"
    from assms(2)[of "Shard_snapshot_blob index shard named" named] present'
    have "blob_store state (Shard_snapshot_blob index shard named) \<noteq> None" by simp
    from part2[rule_format, OF this] assms(3,4)
    show "named \<in> finalized state'
          \<or> (\<exists>statuses reported. snapshots_in_progress state' named = Some statuses
                                 \<and> statuses (index, shard) = Some (Shard_success reported))
          \<or> (\<exists>operation. shard_in_flight state' = Some operation
                         \<and> shard_snapshot_target operation = (named, index, shard)
                         \<and> shard_snapshot_written operation)"
      using assms(6) by metis
  qed
  have part1': "\<forall>blob_name named. blob_store state' blob_name \<noteq> None
        \<longrightarrow> blob_snapshot blob_name = Some named
        \<longrightarrow> named \<in> finalized state' \<or> snapshots_in_progress state' named \<noteq> None"
  proof (intro allI impI)
    fix blob_name named
    assume present': "blob_store state' blob_name \<noteq> None"
      and named: "blob_snapshot blob_name = Some named"
    from assms(2)[OF named] present' have "blob_store state blob_name \<noteq> None" by simp
    from part1[rule_format, OF this named] assms(3,4)
    show "named \<in> finalized state' \<or> snapshots_in_progress state' named \<noteq> None" by simp
  qed
  have part3': "in_flight state' = None
        \<longrightarrow> (\<forall>snapshot. snapshots_in_progress state' snapshot \<noteq> None
              \<longrightarrow> blob_store state' (Snapshot_info_blob snapshot) = None
                \<and> blob_store state' (Global_metadata_blob snapshot) = None)"
  proof (intro impI allI)
    fix snapshot
    assume idle': "in_flight state' = None" "snapshots_in_progress state' snapshot \<noteq> None"
    from idle'(1) have "in_flight state = None" by (rule assms(5))
    moreover from idle'(2) assms(3) have "snapshots_in_progress state snapshot \<noteq> None" by simp
    ultimately have this: "in_flight state = None" "snapshots_in_progress state snapshot \<noteq> None"
      by simp_all
    from part3[rule_format, OF this(1) this(2)] assms(2)[of "Snapshot_info_blob snapshot" snapshot]
      assms(2)[of "Global_metadata_blob snapshot" snapshot]
    show "blob_store state' (Snapshot_info_blob snapshot) = None
          \<and> blob_store state' (Global_metadata_blob snapshot) = None" by simp
  qed
  from part1' part2' part3' show ?thesis by (simp add: snapshot_blobs_owned_def)
qed

subsection \<open>Preservation by each rule\<close>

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
  from assms(2) obtain snapshot index shard previous history blob_store' where
    in_flight: "shard_in_flight state = Some (Read_shard_generation snapshot index shard previous)"
    and read: "(Blob_content (Shard_generation_content history), blob_store') \<in>
        read_blob (Shard_generation_blob index shard previous) (blob_store state)"
    and state': "state' = state\<lparr>
      blob_store      := blob_store',
      shard_in_flight := Some (Write_shard_generation_blob snapshot index shard history)
    \<rparr>"
    by (auto simp: read_shard_generation_def)
  from read_blob_store[OF read] have store: "blob_store' = blob_store state" .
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

text \<open>
  The new shard generation blob is written under a fresh UUID, so it creates a blob. It lists the
  history, whose data blobs are present, and the new files, which are outstanding and absent, again
  because their UUIDs are fresh.
\<close>

lemma write_shard_generation_blob_preserves_integrity_invariant:
  assumes "generation_invariant state"
    and "integrity_invariant state"
    and "write_shard_generation_blob state state'"
  shows "integrity_invariant state'"
proof -
  from assms(3) obtain snapshot index shard history new files response blob_store' where
    in_flight: "shard_in_flight state = Some (Write_shard_generation_blob
                                                  snapshot
                                                  index
                                                  shard
                                                  history)"
    and fresh: "new \<notin> used_uuids state"
    and fresh_files: "data_file_uuid ` files \<inter> used_uuids state = {}"
    and written: "(response, blob_store') \<in>
        write_blob
            False
            (Shard_generation_blob index shard new)
            (Shard_generation_content (history \<union> files))
            (blob_store state)"
    and state': "state' = state\<lparr>
      blob_store       := blob_store',
      shard_in_flight  := Some (Write_data_blobs
                                    snapshot
                                    index
                                    shard
                                    new
                                    files
                                    {uuid. Stored_file uuid \<in> files}),
      blob_overwritten := (blob_overwritten state
                           \<or> blob_store state (Shard_generation_blob index shard new) \<noteq> None),
      used_uuids       := used_uuids state \<union> insert new (data_file_uuid ` files)
    \<rparr>"
    by (auto simp: write_shard_generation_blob_def)
  from write_blob_overwrite[OF written]
  have store: "blob_store' = (blob_store state)
                  (Shard_generation_blob index shard new \<mapsto> Shard_generation_content (history \<union> files))"
    by simp
  have absent: "blob_store state (Shard_generation_blob index shard new) = None"
    by (rule fresh_uuid_blob_absent[OF assms(1) fresh]) simp
  from assms(2) obtain
    shard0: "shard_snapshot_integrity state"
    and owned0: "snapshot_blobs_owned state"
    and overwrite0: "no_blob_overwrite state"
    by (rule integrity_invariantE)
  from shard0 in_flight have old: "shard_pending state snapshot index shard
                                   \<and> stored_data_blobs index shard history \<subseteq> present_blobs (blob_store state)"
    by (simp add: shard_snapshot_integrity_def)
  have store': "blob_store state' = (blob_store state)
        (Shard_generation_blob index shard new \<mapsto> Shard_generation_content (history \<union> files))"
    using state' store by simp
  have common: "safe_generation_intact state'
                \<and> generation_not_corrupted state'
                \<and> operation_integrity state'
                \<and> in_progress_integrity state'
                \<and> blobs_typed state'"
    by (rule data_node_write_integrity[OF assms(1,2) store' absent])
      (use state' in \<open>simp_all add: content_fits_def\<close>)
  have extends: "store_extends (blob_store state) (blob_store state')"
    using store' absent store_extends_write by simp
  have shard': "shard_snapshot_integrity state'"
    unfolding shard_snapshot_integrity_def
  proof (intro allI impI)
    fix operation
    assume "shard_in_flight state' = Some operation"
    with state' have operation: "operation = Write_data_blobs
                                                 snapshot
                                                 index
                                                 shard
                                                 new
                                                 files
                                                 {uuid. Stored_file uuid \<in> files}"
      by simp
    have pending: "shard_pending state' snapshot index shard"
      using old state' by (simp add: shard_pending_def)
    have listed: "stored_data_blobs index shard (history \<union> files)
        \<subseteq> present_blobs (blob_store state')
           \<union> Data_blob index shard ` {uuid. Stored_file uuid \<in> files}"
      using old store_extends_present[OF extends]
      by (auto simp: stored_data_blobs_def)
    have outstanding: "\<forall>uuid \<in> {uuid. Stored_file uuid \<in> files}.
        blob_store state' (Data_blob index shard uuid) = None"
    proof
      fix uuid
      assume "uuid \<in> {uuid. Stored_file uuid \<in> files}"
      then have "uuid \<notin> used_uuids state"
        using fresh_files by (auto simp: image_iff)
      from fresh_uuid_blob_absent[OF assms(1) this, of "Data_blob index shard uuid"]
      show "blob_store state' (Data_blob index shard uuid) = None" using store' by simp
    qed
    show "shard_snapshot_integrity_at state' operation"
      using operation pending listed outstanding store' by auto
  qed
  have owned': "snapshot_blobs_owned state'"
  proof (rule snapshot_blobs_owned_step[OF owned0])
    fix blob_name snapshot'
    assume "blob_snapshot blob_name = Some snapshot'"
    then show "blob_store state' blob_name = blob_store state blob_name"
      using store' by auto
  next
    show "snapshots_in_progress state' = snapshots_in_progress state" using state' by simp
    show "finalized state' = finalized state" using state' by simp
    show "in_flight state' = None \<Longrightarrow> in_flight state = None" using state' by simp
  next
    fix operation
    assume "shard_in_flight state = Some operation" "shard_snapshot_written operation"
    with in_flight show "\<exists>operation'. shard_in_flight state' = Some operation'
                                      \<and> shard_snapshot_target operation' = shard_snapshot_target operation
                                      \<and> shard_snapshot_written operation'"
      by simp
  qed
  have overwrite': "no_blob_overwrite state'"
    using overwrite0 state' absent by (simp add: no_blob_overwrite_def)
  from common shard' owned' overwrite' show ?thesis
    by (blast intro: integrity_invariantI)
qed

text \<open>
  An upload writes one outstanding data blob, which is absent by the clause of the position. The
  blob leaves the outstanding set and enters the store, so the generation blob's listed data blobs
  stay present or outstanding.
\<close>

lemma write_data_blob_preserves_integrity_invariant:
  assumes "generation_invariant state"
    and "integrity_invariant state"
    and "write_data_blob state state'"
  shows "integrity_invariant state'"
proof -
  from assms(3) obtain snapshot index shard new files outstanding uuid response blob_store' where
    in_flight: "shard_in_flight state = Some (Write_data_blobs
                                                  snapshot
                                                  index
                                                  shard
                                                  new
                                                  files
                                                  outstanding)"
    and member: "uuid \<in> outstanding"
    and written: "(response, blob_store') \<in>
        write_blob False (Data_blob index shard uuid) Data_content (blob_store state)"
    and state': "state' = state\<lparr>
      blob_store       := blob_store',
      shard_in_flight  := Some (Write_data_blobs
                                    snapshot
                                    index
                                    shard
                                    new
                                    files
                                    (outstanding - {uuid})),
      blob_overwritten := (blob_overwritten state
                           \<or> blob_store state (Data_blob index shard uuid) \<noteq> None)
    \<rparr>"
    by (auto simp: write_data_blob_def)
  from write_blob_overwrite[OF written]
  have store: "blob_store' = (blob_store state)(Data_blob index shard uuid \<mapsto> Data_content)"
    by simp
  from assms(2) obtain
    shard0: "shard_snapshot_integrity state"
    and owned0: "snapshot_blobs_owned state"
    and overwrite0: "no_blob_overwrite state"
    by (rule integrity_invariantE)
  from shard0 in_flight have old: "shard_pending state snapshot index shard
                                   \<and> (\<exists>listed. blob_store state (Shard_generation_blob
                                                                     index
                                                                     shard
                                                                     new)
                                               =
                                                Some (Shard_generation_content listed)
                                               \<and> files \<subseteq> listed
                                               \<and> stored_data_blobs index shard listed
                                                 \<subseteq> present_blobs (blob_store state) \<union> Data_blob index shard ` outstanding)
                                   \<and> (\<forall>uuid \<in> outstanding. blob_store state (Data_blob
                                                                                 index
                                                                                 shard
                                                                                 uuid)
                                                           =
                                                            None)"
    by (simp add: shard_snapshot_integrity_def)
  then have absent: "blob_store state (Data_blob index shard uuid) = None" using member by blast
  have store': "blob_store state' = (blob_store state)(Data_blob index shard uuid \<mapsto> Data_content)"
    using state' store by simp
  have common: "safe_generation_intact state'
                \<and> generation_not_corrupted state'
                \<and> operation_integrity state'
                \<and> in_progress_integrity state'
                \<and> blobs_typed state'"
    by (rule data_node_write_integrity[OF assms(1,2) store' absent])
      (use state' in \<open>simp_all add: content_fits_def\<close>)
  have shard': "shard_snapshot_integrity state'"
    unfolding shard_snapshot_integrity_def
  proof (intro allI impI)
    fix operation
    assume "shard_in_flight state' = Some operation"
    with state' have operation: "operation = Write_data_blobs
                                                 snapshot
                                                 index
                                                 shard
                                                 new
                                                 files
                                                 (outstanding - {uuid})"
      by simp
    from old obtain listed where
      listed: "blob_store state (Shard_generation_blob index shard new)
               = Some (Shard_generation_content listed)"
      "files \<subseteq> listed"
      "stored_data_blobs index shard listed
       \<subseteq> present_blobs (blob_store state) \<union> Data_blob index shard ` outstanding"
      by blast
    have pending: "shard_pending state' snapshot index shard"
      using old state' by (simp add: shard_pending_def)
    have listed': "blob_store state' (Shard_generation_blob index shard new)
                   = Some (Shard_generation_content listed)"
      using listed(1) store' by simp
    have covered: "stored_data_blobs index shard listed
        \<subseteq> present_blobs (blob_store state')
           \<union> Data_blob index shard ` (outstanding - {uuid})"
    proof
      fix name
      assume "name \<in> stored_data_blobs index shard listed"
      with listed(3) have "name \<in> present_blobs (blob_store state)
                           \<or> name \<in> Data_blob index shard ` outstanding" by blast
      then show "name \<in> present_blobs (blob_store state')
                   \<union> Data_blob index shard ` (outstanding - {uuid})"
        using store' by (auto simp: present_blobs_def image_iff)
    qed
    have outstanding': "\<forall>other \<in> outstanding - {uuid}.
        blob_store state' (Data_blob index shard other) = None"
      using old store' by auto
    show "shard_snapshot_integrity_at state' operation"
      using operation pending listed' listed(2) covered outstanding' by auto
  qed
  have owned': "snapshot_blobs_owned state'"
  proof (rule snapshot_blobs_owned_step[OF owned0])
    fix blob_name snapshot'
    assume "blob_snapshot blob_name = Some snapshot'"
    then show "blob_store state' blob_name = blob_store state blob_name"
      using store' by auto
  next
    show "snapshots_in_progress state' = snapshots_in_progress state" using state' by simp
    show "finalized state' = finalized state" using state' by simp
    show "in_flight state' = None \<Longrightarrow> in_flight state = None" using state' by simp
  next
    fix operation
    assume "shard_in_flight state = Some operation" "shard_snapshot_written operation"
    with in_flight show "\<exists>operation'. shard_in_flight state' = Some operation'
                                      \<and> shard_snapshot_target operation' = shard_snapshot_target operation
                                      \<and> shard_snapshot_written operation'"
      by simp
  qed
  have overwrite': "no_blob_overwrite state'"
    using overwrite0 state' absent by (simp add: no_blob_overwrite_def)
  from common shard' owned' overwrite' show ?thesis
    by (blast intro: integrity_invariantI)
qed

text \<open>
  The shard-level @{text "snap-"} blob is absent: a blob of that name exists only for a shard that
  reported, a finalized snapshot, or a data node that has written it, and none holds here. Once it is
  written the shard snapshot is complete, since the generation blob lists the files it lists.
\<close>

lemma write_shard_snapshot_blob_preserves_integrity_invariant:
  assumes "generation_invariant state"
    and "integrity_invariant state"
    and "write_shard_snapshot_blob state state'"
  shows "integrity_invariant state'"
proof -
  from assms(3) obtain snapshot index shard new files response blob_store' where
    in_flight: "shard_in_flight state = Some (Write_data_blobs snapshot index shard new files {})"
    and written: "(response, blob_store') \<in>
        write_blob
            False
            (Shard_snapshot_blob index shard snapshot)
            (Shard_snapshot_content files)
            (blob_store state)"
    and state': "state' = state\<lparr>
      blob_store       := blob_store',
      shard_in_flight  := Some (Report_shard_generation snapshot index shard new),
      blob_overwritten := (blob_overwritten state
                           \<or> blob_store state (Shard_snapshot_blob index shard snapshot) \<noteq> None)
    \<rparr>"
    by (auto simp: write_shard_snapshot_blob_def)
  from write_blob_overwrite[OF written]
  have store: "blob_store' = (blob_store state)
                  (Shard_snapshot_blob index shard snapshot \<mapsto> Shard_snapshot_content files)"
    by simp
  from assms(2) obtain
    shard0: "shard_snapshot_integrity state"
    and progress0: "in_progress_integrity state"
    and owned0: "snapshot_blobs_owned state"
    and overwrite0: "no_blob_overwrite state"
    by (rule integrity_invariantE)
  from shard0 in_flight have old: "shard_pending state snapshot index shard
                                   \<and> (\<exists>listed. blob_store state (Shard_generation_blob
                                                                     index
                                                                     shard
                                                                     new)
                                               =
                                                Some (Shard_generation_content listed)
                                               \<and> files \<subseteq> listed
                                               \<and> stored_data_blobs index shard listed
                                                 \<subseteq> present_blobs (blob_store state) \<union> Data_blob index shard ` {})"
    by (simp add: shard_snapshot_integrity_def)
  then obtain statuses previous listed where
    entry: "snapshots_in_progress state snapshot = Some statuses"
    and status: "statuses (index, shard) = Some (Shard_init previous)"
    and listed: "blob_store state (Shard_generation_blob index shard new)
                 = Some (Shard_generation_content listed)"
    "files \<subseteq> listed"
    "stored_data_blobs index shard listed \<subseteq> present_blobs (blob_store state)"
    by (auto simp: shard_pending_def)
  have not_finalized: "snapshot \<notin> finalized state"
    using progress0 entry by (auto simp: in_progress_integrity_def)
  have absent: "blob_store state (Shard_snapshot_blob index shard snapshot) = None"
  proof (rule ccontr)
    assume "blob_store state (Shard_snapshot_blob index shard snapshot) \<noteq> None"
    from owned0[unfolded snapshot_blobs_owned_def, THEN conjunct2, THEN conjunct1,
        rule_format, OF this]
    show False using not_finalized entry status in_flight by auto
  qed
  have store': "blob_store state' = (blob_store state)
        (Shard_snapshot_blob index shard snapshot \<mapsto> Shard_snapshot_content files)"
    using state' store by simp
  have common: "safe_generation_intact state'
                \<and> generation_not_corrupted state'
                \<and> operation_integrity state'
                \<and> in_progress_integrity state'
                \<and> blobs_typed state'"
    by (rule data_node_write_integrity[OF assms(1,2) store' absent])
      (use state' in \<open>simp_all add: content_fits_def\<close>)
  have extends: "store_extends (blob_store state) (blob_store state')"
    using store' absent store_extends_write by simp
  have shard': "shard_snapshot_integrity state'"
    unfolding shard_snapshot_integrity_def
  proof (intro allI impI)
    fix operation
    assume "shard_in_flight state' = Some operation"
    with state' have operation: "operation = Report_shard_generation snapshot index shard new" by simp
    have pending: "shard_pending state' snapshot index shard"
      using entry status state' by (auto simp: shard_pending_def)
    have generation_ok: "shard_generation_blob_ok (blob_store state') index shard new"
      using listed store' store_extends_present[OF extends]
      by (auto simp: shard_generation_blob_ok_def)
    have snapshot_ok: "shard_snapshot_blob_ok (blob_store state') index shard snapshot"
      using listed store' store_extends_present[OF extends]
      by (auto simp: shard_snapshot_blob_ok_def stored_data_blobs_def subset_iff)
    show "shard_snapshot_integrity_at state' operation"
      using operation pending generation_ok snapshot_ok by simp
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
    have part1': "\<forall>blob_name named. blob_store state' blob_name \<noteq> None
          \<longrightarrow> blob_snapshot blob_name = Some named
          \<longrightarrow> named \<in> finalized state' \<or> snapshots_in_progress state' named \<noteq> None"
    proof (intro allI impI)
      fix blob_name named
      assume present': "blob_store state' blob_name \<noteq> None"
        and named: "blob_snapshot blob_name = Some named"
      show "named \<in> finalized state' \<or> snapshots_in_progress state' named \<noteq> None"
      proof (cases "blob_name = Shard_snapshot_blob index shard snapshot")
        case True
        with named have "named = snapshot" by simp
        with entry state' show ?thesis by simp
      next
        case False
        from store' have "blob_store state' blob_name = blob_store state blob_name"
          by (simp only: store') (rule fun_upd_other[OF False])
        with present' have "blob_store state blob_name \<noteq> None" by simp
        from part1[rule_format, OF this named] state'
        show ?thesis by simp
      qed
    qed
    have part2': "\<forall>index' shard' named.
          blob_store state' (Shard_snapshot_blob index' shard' named) \<noteq> None
          \<longrightarrow> named \<in> finalized state'
            \<or> (\<exists>statuses reported. snapshots_in_progress state' named = Some statuses
                                   \<and> statuses (index', shard') = Some (Shard_success reported))
            \<or> (\<exists>operation. shard_in_flight state' = Some operation
                           \<and> shard_snapshot_target operation = (named, index', shard')
                           \<and> shard_snapshot_written operation)"
    proof (intro allI impI)
      fix index' shard' named
      assume present': "blob_store state' (Shard_snapshot_blob index' shard' named) \<noteq> None"
      show "named \<in> finalized state'
            \<or> (\<exists>statuses reported. snapshots_in_progress state' named = Some statuses
                                   \<and> statuses (index', shard') = Some (Shard_success reported))
            \<or> (\<exists>operation. shard_in_flight state' = Some operation
                           \<and> shard_snapshot_target operation = (named, index', shard')
                           \<and> shard_snapshot_written operation)"
      proof (cases "Shard_snapshot_blob index' shard' named
                    = Shard_snapshot_blob index shard snapshot")
        case True
        then show ?thesis using state' by auto
      next
        case False
        from store' have "blob_store state' (Shard_snapshot_blob index' shard' named)
                                 = blob_store state (Shard_snapshot_blob index' shard' named)"
          by (simp only: store') (rule fun_upd_other[OF False])
        with present' have "blob_store state (Shard_snapshot_blob index' shard' named) \<noteq> None"
          by simp
        from part2[rule_format, OF this] state' in_flight
        show ?thesis by auto
      qed
    qed
    have part3': "in_flight state' = None
          \<longrightarrow> (\<forall>snapshot'. snapshots_in_progress state' snapshot' \<noteq> None
                \<longrightarrow> blob_store state' (Snapshot_info_blob snapshot') = None
                  \<and> blob_store state' (Global_metadata_blob snapshot') = None)"
      using part3 store' state' by auto
    from part1' part2' part3' show ?thesis by (simp add: snapshot_blobs_owned_def)
  qed
  have overwrite': "no_blob_overwrite state'"
    using overwrite0 state' absent by (simp add: no_blob_overwrite_def)
  from common shard' owned' overwrite' show ?thesis
    by (blast intro: integrity_invariantI)
qed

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
    in_flight: "shard_in_flight state = Some (Report_shard_generation snapshot index shard new)"
    and task: "(succeeded, in_progress') =
        report_shard_success_task
            snapshot
            index
            shard
            (Shard_generation new)
            (snapshots_in_progress state)"
    and state': "state' = state\<lparr>snapshots_in_progress := in_progress', shard_in_flight := None\<rparr>"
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
  from shard0 in_flight have old: "shard_pending state snapshot index shard
                                   \<and> shard_generation_blob_ok (blob_store state) index shard new
                                   \<and> shard_snapshot_blob_ok (blob_store state) index shard snapshot"
    by (simp add: shard_snapshot_integrity_def)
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
    using state' by (simp add: shard_snapshot_integrity_def)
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
            \<or> (\<exists>operation. shard_in_flight state = Some operation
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
            \<or> (\<exists>operation. shard_in_flight state' = Some operation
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
         \<or> (\<exists>operation. shard_in_flight state' = Some operation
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
        assume "shard_in_flight state = Some operation"
          "shard_snapshot_target operation = (named, index', shard')"
        with in_flight have "named = snapshot" "index' = index" "shard' = shard" by simp_all
        then show ?thesis using state' in_progress' by auto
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

subsection \<open>Writes by the master\<close>

text \<open>
  A write of the master, which creates only blobs that the master names, keeps the clauses of the
  safe generation, of the data node's shard snapshot and of the snapshots in progress.
\<close>

lemma shard_snapshot_integrity_extends:
  assumes "shard_snapshot_integrity state"
    and "store_extends (blob_store state) (blob_store state')"
    and "snapshots_in_progress state' = snapshots_in_progress state"
    and "shard_in_flight state' = shard_in_flight state"
    and "\<And>blob_name. blob_store state blob_name = None \<Longrightarrow> blob_store state' blob_name \<noteq> None
           \<Longrightarrow> master_blob blob_name"
  shows "shard_snapshot_integrity state'"
  unfolding shard_snapshot_integrity_def
proof (intro allI impI)
  fix operation
  assume "shard_in_flight state' = Some operation"
  with assms(4) have in_flight: "shard_in_flight state = Some operation" by simp
  with assms(1) have old: "shard_snapshot_integrity_at state operation"
    by (simp add: shard_snapshot_integrity_def)
  have present: "present_blobs (blob_store state) \<subseteq> present_blobs (blob_store state')"
    by (rule store_extends_present[OF assms(2)])
  show "shard_snapshot_integrity_at state' operation"
  proof (cases operation)
    case (Read_shard_generation snapshot index shard previous)
    with old show ?thesis
      using shard_generation_blob_ok_extends[OF assms(2)] assms(3)
      by (simp add: shard_pending_def)
  next
    case (Write_shard_generation_blob snapshot index shard history)
    with old show ?thesis using present assms(3) by (auto simp: shard_pending_def)
  next
    case (Write_data_blobs snapshot index shard new files outstanding)
    from old Write_data_blobs obtain listed where
      pending: "shard_pending state snapshot index shard"
      and content: "blob_store state (Shard_generation_blob index shard new)
                    = Some (Shard_generation_content listed)"
      and files: "files \<subseteq> listed"
      and covered: "stored_data_blobs index shard listed
                    \<subseteq> present_blobs (blob_store state) \<union> Data_blob index shard ` outstanding"
      and absent: "\<forall>uuid \<in> outstanding. blob_store state (Data_blob index shard uuid) = None"
      by auto
    from content assms(2) have content': "blob_store state' (Shard_generation_blob index shard new)
                                            = Some (Shard_generation_content listed)"
      by (simp add: store_extends_def)
    have absent': "\<forall>uuid \<in> outstanding. blob_store state' (Data_blob index shard uuid) = None"
    proof
      fix uuid
      assume "uuid \<in> outstanding"
      with absent have "blob_store state (Data_blob index shard uuid) = None" by blast
      with assms(5)[of "Data_blob index shard uuid"] show "blob_store state' (Data_blob
                                                                                  index
                                                                                  shard
                                                                                  uuid)
                                                           =
                                                            None"
        by (cases "blob_store state' (Data_blob index shard uuid)") auto
    qed
    from pending assms(3) have "shard_pending state' snapshot index shard"
      by (simp add: shard_pending_def)
    with Write_data_blobs content' files covered present absent'
    show ?thesis
      by auto
  next
    case (Report_shard_generation snapshot index shard new)
    with old show ?thesis
      using shard_generation_blob_ok_extends[OF assms(2)] shard_snapshot_blob_ok_extends[OF assms(2)]
        assms(3)
      by (simp add: shard_pending_def)
  qed
qed

lemma master_write_integrity:
  assumes "integrity_invariant state"
    and "store_extends (blob_store state) (blob_store state')"
    and "\<And>blob_name. blob_store state blob_name = None \<Longrightarrow> blob_store state' blob_name \<noteq> None
           \<Longrightarrow> master_blob blob_name"
    and "snapshots_in_progress state' = snapshots_in_progress state"
    and "finalized state' = finalized state"
    and "shard_in_flight state' = shard_in_flight state"
    and "generation (repository_metadata state') = generation (repository_metadata state)"
  shows "safe_generation_intact state'
         \<and> in_progress_integrity state'
         \<and> shard_snapshot_integrity state'"
proof -
  from assms(1) obtain
    intact0: "safe_generation_intact state"
    and shard0: "shard_snapshot_integrity state"
    and progress0: "in_progress_integrity state"
    by (rule integrity_invariantE)
  have "safe_generation_intact state'"
    using intact0 intact_extends[OF _ assms(2)] assms(7) by (simp add: safe_generation_intact_def)
  moreover have "in_progress_integrity state'"
    by (rule in_progress_integrity_extends[OF progress0 assms(2,4,5)])
  moreover have "shard_snapshot_integrity state'"
    by (rule shard_snapshot_integrity_extends[OF shard0 assms(2,4,6) assms(3)])
  ultimately show ?thesis by blast
qed

text \<open>
  A step of the master's record that touches no blob, no cluster state and no data node record,
  and does not make the master idle, preserves the ownership clause.
\<close>

lemma snapshot_blobs_owned_idle:
  assumes "snapshot_blobs_owned state"
    and "blob_store state' = blob_store state"
    and "snapshots_in_progress state' = snapshots_in_progress state"
    and "finalized state' = finalized state"
    and "shard_in_flight state' = shard_in_flight state"
    and "in_flight state' = None \<Longrightarrow> in_flight state = None"
  shows "snapshot_blobs_owned state'"
  using assms
proof -
  from assms(1) have
    part3: "in_flight state = None
        \<longrightarrow> (\<forall>snapshot. snapshots_in_progress state snapshot \<noteq> None
              \<longrightarrow> blob_store state (Snapshot_info_blob snapshot) = None
                \<and> blob_store state (Global_metadata_blob snapshot) = None)"
    by (simp add: snapshot_blobs_owned_def)
  have "in_flight state' = None
        \<longrightarrow> (\<forall>snapshot. snapshots_in_progress state' snapshot \<noteq> None
              \<longrightarrow> blob_store state' (Snapshot_info_blob snapshot) = None
                \<and> blob_store state' (Global_metadata_blob snapshot) = None)"
    using part3 assms(2,3,6) by auto
  with assms(1,2,3,4,5) show ?thesis
    by (simp add: snapshot_blobs_owned_def)
qed

subsection \<open>Preservation by the rules of @{text finalizeSnapshot}\<close>

text \<open>
  Starting the finalize: the root metadata blobs of the snapshot are absent, because nothing was
  finalizing and a blob named after a snapshot in progress exists only for a shard snapshot.
\<close>

lemma start_finalize_snapshot_preserves_integrity_invariant:
  assumes "integrity_invariant state"
    and "start_finalize_snapshot state state'"
  shows "integrity_invariant state'"
proof -
  from assms(2) obtain snapshot statuses where
    idle: "in_flight state = None"
    and entry: "snapshots_in_progress state snapshot = Some statuses"
    and succeeded: "all_shards_succeeded statuses"
    and state': "state' = state\<lparr>in_flight := Some (Get_repository_data
                                                       snapshot
                                                       (success_generations statuses)
                                                       (generation (repository_metadata state)))\<rparr>"
    by (auto simp: start_finalize_snapshot_def)
  from assms(1) obtain
    intact0: "safe_generation_intact state"
    and corrupted0: "generation_not_corrupted state"
    and shard0: "shard_snapshot_integrity state"
    and progress0: "in_progress_integrity state"
    and typed0: "blobs_typed state"
    and owned0: "snapshot_blobs_owned state"
    and overwrite0: "no_blob_overwrite state"
    by (rule integrity_invariantE)
  from owned0 idle entry have absent: "blob_store state (Snapshot_info_blob snapshot) = None
                                       \<and> blob_store state (Global_metadata_blob snapshot) = None"
    by (auto simp: snapshot_blobs_owned_def)
  have unchanged: "snapshots_in_progress state' = snapshots_in_progress state"
    "blob_store state' = blob_store state" "finalized state' = finalized state"
    "shard_in_flight state' = shard_in_flight state"
    "generation (repository_metadata state') = generation (repository_metadata state)"
    using state' by simp_all
  have operation': "operation_integrity state'"
    using state' entry succeeded absent
    by (auto simp: operation_integrity_def in_progress_matches_def)
  have intact': "safe_generation_intact state'"
    using safe_generation_intact_cong[of state' state] intact0 unchanged by simp
  have corrupted': "generation_not_corrupted state'"
    using corrupted0 state' by (simp add: generation_not_corrupted_def)
  have shard': "shard_snapshot_integrity state'"
    using shard_snapshot_integrity_cong[of state' state] shard0 unchanged by simp
  have progress': "in_progress_integrity state'"
    using in_progress_integrity_cong[of state' state] progress0 unchanged by simp
  have typed': "blobs_typed state'"
    using blobs_typed_cong[of state' state] typed0 unchanged by simp
  have owned': "snapshot_blobs_owned state'"
    by (rule snapshot_blobs_owned_idle[OF owned0 unchanged(2,1,3,4)]) (simp add: state')
  have overwrite': "no_blob_overwrite state'"
    using overwrite0 state' by (simp add: no_blob_overwrite_def)
  from intact' corrupted' operation' shard' progress' typed' owned' overwrite'
  show ?thesis
    by (rule integrity_invariantI)
qed

text \<open>
  Reading the existing data leaves the store as it is. The metadata blobs the finalize will write
  are absent: the root ones by the clause of the position, and the index ones because their UUIDs
  are fresh.
\<close>

lemma get_repository_data_preserves_integrity_invariant:
  assumes "generation_invariant state"
    and "integrity_invariant state"
    and "get_repository_data state state'"
  shows "integrity_invariant state'"
proof -
  from assms(3) obtain snapshot generations expected existing metas blob_store' where
    in_flight: "in_flight state = Some (Get_repository_data snapshot generations expected)"
    and read: "if expected = empty_repo_gen
               then existing = empty_repository_data \<and> blob_store' = blob_store state
               else (Blob_content (Repository_data_blob existing), blob_store') \<in>
                      read_blob (Index_generation_blob expected) (blob_store state)"
    and fresh: "\<forall>index uuid. metas index = Some uuid \<longrightarrow> uuid \<notin> used_uuids state"
    and state': "state' = state\<lparr>
      blob_store := blob_store',
      in_flight  := Some (Write_metadata_blobs
                              snapshot
                              generations
                              expected
                              existing
                              metas
                              (snapshot_metadata_blobs snapshot metas)),
      used_uuids := used_uuids state \<union> {uuid. \<exists>index. metas index = Some uuid}
    \<rparr>"
    by (auto simp: get_repository_data_def)
  from read read_blob_store have store: "blob_store' = blob_store state"
    by (auto split: if_splits)
  have data: "repository_data_at (blob_store state) expected = Some existing"
  proof (cases "expected = empty_repo_gen")
    case True
    with read show ?thesis by (simp add: repository_data_at_def)
  next
    case False
    with read have "(Blob_content (Repository_data_blob existing), blob_store') \<in>
        read_blob (Index_generation_blob expected) (blob_store state)" by simp
    then have "blob_store state (Index_generation_blob expected)
               = Some (Repository_data_blob existing)"
      by (simp add: read_blob_def split: option.splits)
    with False show ?thesis by (simp add: repository_data_at_def)
  qed
  from assms(2) obtain
    intact0: "safe_generation_intact state"
    and corrupted0: "generation_not_corrupted state"
    and operation0: "operation_integrity state"
    and shard0: "shard_snapshot_integrity state"
    and progress0: "in_progress_integrity state"
    and typed0: "blobs_typed state"
    and owned0: "snapshot_blobs_owned state"
    and overwrite0: "no_blob_overwrite state"
    by (rule integrity_invariantE)
  from operation0 in_flight have old: "in_progress_matches state snapshot generations
                                       \<and> blob_store state (Snapshot_info_blob snapshot) = None
                                       \<and> blob_store state (Global_metadata_blob snapshot) = None"
    by (simp add: operation_integrity_def)
  have unchanged: "snapshots_in_progress state' = snapshots_in_progress state"
    "blob_store state' = blob_store state" "finalized state' = finalized state"
    "shard_in_flight state' = shard_in_flight state"
    "generation (repository_metadata state') = generation (repository_metadata state)"
    using state' store by simp_all
  have outstanding: "\<forall>blob_name \<in> snapshot_metadata_blobs snapshot metas.
      blob_store state blob_name = None"
  proof
    fix blob_name
    assume "blob_name \<in> snapshot_metadata_blobs snapshot metas"
    then consider "blob_name = Snapshot_info_blob snapshot" | "blob_name = Global_metadata_blob snapshot"
      | index uuid where "blob_name = Index_metadata_blob index uuid" "metas index = Some uuid"
      by (auto simp: snapshot_metadata_blobs_def)
    then show "blob_store state blob_name = None"
    proof cases
      case 1 with old show ?thesis by simp
    next
      case 2 with old show ?thesis by simp
    next
      case (3 index uuid)
      with fresh have "uuid \<notin> used_uuids state" by blast
      from fresh_uuid_blob_absent[OF assms(1) this, of blob_name] 3
      show ?thesis by simp
    qed
  qed
  have operation': "operation_integrity state'"
    using state' old data outstanding unchanged(1,2)
    by (auto simp: operation_integrity_def in_progress_matches_def)
  have intact': "safe_generation_intact state'"
    using safe_generation_intact_cong[of state' state] intact0 unchanged by simp
  have corrupted': "generation_not_corrupted state'"
    using corrupted0 unchanged(5) by (simp add: generation_not_corrupted_def)
  have shard': "shard_snapshot_integrity state'"
    using shard_snapshot_integrity_cong[of state' state] shard0 unchanged by simp
  have progress': "in_progress_integrity state'"
    using in_progress_integrity_cong[of state' state] progress0 unchanged by simp
  have typed': "blobs_typed state'"
    using blobs_typed_cong[of state' state] typed0 unchanged by simp
  have owned': "snapshot_blobs_owned state'"
    by (rule snapshot_blobs_owned_idle[OF owned0 unchanged(2,1,3,4)]) (simp add: state')
  have overwrite': "no_blob_overwrite state'"
    using overwrite0 state' by (simp add: no_blob_overwrite_def)
  from intact' corrupted' operation' shard' progress' typed' owned' overwrite'
  show ?thesis
    by (rule integrity_invariantI)
qed

text \<open>
  Each write of a metadata blob creates a blob that is outstanding, hence absent, and moves it from
  the outstanding set to the store.
\<close>

lemma write_metadata_blob_preserves_integrity_invariant:
  assumes "generation_invariant state"
    and "integrity_invariant state"
    and "write_metadata_blob state state'"
  shows "integrity_invariant state'"
proof -
  from assms(3) obtain snapshot generations expected existing metas outstanding blob_name response
      blob_store' where
    in_flight: "in_flight state = Some (Write_metadata_blobs
                                            snapshot
                                            generations
                                            expected
                                            existing
                                            metas
                                            outstanding)"
    and member: "blob_name \<in> outstanding"
    and written: "(response, blob_store') \<in>
        write_blob False blob_name (metadata_blob_content blob_name) (blob_store state)"
    and state': "state' = state\<lparr>
      blob_store       := blob_store',
      in_flight        := Some (Write_metadata_blobs
                                    snapshot
                                    generations
                                    expected
                                    existing
                                    metas
                                    (outstanding - {blob_name})),
      blob_overwritten := (blob_overwritten state \<or> blob_store state blob_name \<noteq> None)
    \<rparr>"
    by (auto simp: write_metadata_blob_def)
  from write_blob_overwrite[OF written]
  have store: "blob_store' = (blob_store state)(blob_name \<mapsto> metadata_blob_content blob_name)"
    by simp
  from generation_invariant_confined[OF assms(1) in_flight]
  have confined: "outstanding \<subseteq> snapshot_metadata_blobs snapshot metas" by simp
  from assms(2) obtain
    corrupted0: "generation_not_corrupted state"
    and operation0: "operation_integrity state"
    and typed0: "blobs_typed state"
    and owned0: "snapshot_blobs_owned state"
    and overwrite0: "no_blob_overwrite state"
    by (rule integrity_invariantE)
  from operation0 in_flight have old: "in_progress_matches state snapshot generations
                                       \<and> repository_data_at (blob_store state) expected = Some existing
                                       \<and> (\<forall>blob_name \<in> outstanding. blob_store state blob_name = None)
                                       \<and> snapshot_metadata_blobs snapshot metas - outstanding \<subseteq> present_blobs (blob_store state)"
    by (simp add: operation_integrity_def)
  then have absent: "blob_store state blob_name = None" using member by blast
  have store': "blob_store state' = (blob_store state)(blob_name \<mapsto> metadata_blob_content blob_name)"
    using state' store by simp
  have extends: "store_extends (blob_store state) (blob_store state')"
    using store' absent store_extends_write by simp
  have master: "master_blob blob_name"
    using master_blob_finalize_absent[of "Write_metadata_blobs
                                              snapshot
                                              generations
                                              expected
                                              existing
                                              metas
                                              outstanding" blob_name] confined member
    by simp
  have written_names: "\<And>name. blob_store state name = None \<Longrightarrow> blob_store state' name \<noteq> None
                         \<Longrightarrow> master_blob name"
    using store' master by (auto split: if_splits)
  have unchanged: "snapshots_in_progress state' = snapshots_in_progress state"
    "finalized state' = finalized state" "shard_in_flight state' = shard_in_flight state"
    "generation (repository_metadata state') = generation (repository_metadata state)"
    using state' by simp_all
  from master_write_integrity[OF assms(2) extends written_names unchanged]
  have intact': "safe_generation_intact state'" and progress': "in_progress_integrity state'"
    and shard': "shard_snapshot_integrity state'" by simp_all
  have corrupted': "generation_not_corrupted state'"
    using corrupted0 unchanged(4) by (simp add: generation_not_corrupted_def)
  have typed': "blobs_typed state'"
    using typed0 store' metadata_blob_content_fits[of blob_name snapshot metas] member confined
    by (auto simp: blobs_typed_def split: if_splits)
  have operation': "operation_integrity state'"
  proof -
    have "in_progress_matches state' snapshot generations"
      using old unchanged(1) by (simp add: in_progress_matches_def)
    moreover have "repository_data_at (blob_store state') expected = Some existing"
      using repository_data_at_extends[OF extends] old by blast
    moreover have "\<forall>other \<in> outstanding - {blob_name}. blob_store state' other = None"
      using old store' by auto
    moreover have "snapshot_metadata_blobs snapshot metas - (outstanding - {blob_name})
                   \<subseteq> present_blobs (blob_store state')"
      using old store_extends_present[OF extends] store'
      by (auto simp: present_blobs_def)
    ultimately show ?thesis using state' by (simp add: operation_integrity_def)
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
      by (simp_all add: snapshot_blobs_owned_def)
    from old have in_progress: "snapshots_in_progress state snapshot \<noteq> None"
      by (auto simp: in_progress_matches_def)
    have named_blob: "\<And>named. blob_snapshot blob_name = Some named \<Longrightarrow> named = snapshot"
      using member confined by (auto simp: snapshot_metadata_blobs_def subset_iff)
    have not_shard_blob: "\<And>index shard named. blob_name \<noteq> Shard_snapshot_blob index shard named"
      using member confined by (auto simp: snapshot_metadata_blobs_def subset_iff)
    have part1': "\<forall>name named. blob_store state' name \<noteq> None
          \<longrightarrow> blob_snapshot name = Some named
          \<longrightarrow> named \<in> finalized state' \<or> snapshots_in_progress state' named \<noteq> None"
    proof (intro allI impI)
      fix name named
      assume present': "blob_store state' name \<noteq> None" and named: "blob_snapshot name = Some named"
      show "named \<in> finalized state' \<or> snapshots_in_progress state' named \<noteq> None"
      proof (cases "name = blob_name")
        case True
        with named named_blob have "named = snapshot" by simp
        with in_progress unchanged show ?thesis by simp
      next
        case False
        from store' have "blob_store state' name = blob_store state name"
          by (simp only: store') (rule fun_upd_other[OF False])
        with present' have "blob_store state name \<noteq> None" by simp
        from part1[rule_format, OF this named] unchanged
        show ?thesis by simp
      qed
    qed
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
      assume present': "blob_store state' (Shard_snapshot_blob index shard named) \<noteq> None"
      from not_shard_blob[of index shard named] have "Shard_snapshot_blob index shard named \<noteq> blob_name"
        by simp
      with store' have "blob_store state' (Shard_snapshot_blob index shard named)
                         = blob_store state (Shard_snapshot_blob index shard named)"
        by (simp only: store') (rule fun_upd_other)
      with present' have "blob_store state (Shard_snapshot_blob index shard named) \<noteq> None" by simp
      from part2[rule_format, OF this] unchanged show
        "named \<in> finalized state'
         \<or> (\<exists>statuses reported. snapshots_in_progress state' named = Some statuses
                                \<and> statuses (index, shard) = Some (Shard_success reported))
         \<or> (\<exists>operation. shard_in_flight state' = Some operation
                        \<and> shard_snapshot_target operation = (named, index, shard)
                        \<and> shard_snapshot_written operation)"
        by simp
    qed
    have part3': "in_flight state' = None
          \<longrightarrow> (\<forall>snapshot'. snapshots_in_progress state' snapshot' \<noteq> None
                \<longrightarrow> blob_store state' (Snapshot_info_blob snapshot') = None
                  \<and> blob_store state' (Global_metadata_blob snapshot') = None)"
      using state' by simp
    from part1' part2' part3' show ?thesis by (simp add: snapshot_blobs_owned_def)
  qed
  have overwrite': "no_blob_overwrite state'"
    using overwrite0 state' absent by (simp add: no_blob_overwrite_def)
  from intact' corrupted' operation' shard' progress' typed' owned' overwrite'
  show ?thesis
    by (rule integrity_invariantI)
qed

subsection \<open>Preservation by the rules of @{text writeIndexGen}\<close>

text \<open>
  A step that only moves the master's record to a position of the root-blob protocol, with no
  change to the store, the cluster state of the snapshots or the safe generation, preserves every
  clause once the new position's clause holds.
\<close>

lemma protocol_move_integrity:
  assumes "integrity_invariant state"
    and "in_flight state' = Some (Write_index_gen snapshot position)"
    and "snapshots_in_progress state' = snapshots_in_progress state"
    and "blob_store state' = blob_store state"
    and "finalized state' = finalized state"
    and "shard_in_flight state' = shard_in_flight state"
    and "generation (repository_metadata state') = generation (repository_metadata state)"
    and "blob_overwritten state' = blob_overwritten state"
    and "\<exists>statuses. snapshots_in_progress state snapshot = Some statuses
                    \<and> all_shards_succeeded statuses"
    and "protocol_integrity state position"
  shows "integrity_invariant state'"
proof -
  from assms(1) obtain
    intact0: "safe_generation_intact state"
    and corrupted0: "generation_not_corrupted state"
    and shard0: "shard_snapshot_integrity state"
    and progress0: "in_progress_integrity state"
    and typed0: "blobs_typed state"
    and owned0: "snapshot_blobs_owned state"
    and overwrite0: "no_blob_overwrite state"
    by (rule integrity_invariantE)
  have operation': "operation_integrity state'"
    using assms(2,3,4,9,10)
    by (auto simp: operation_integrity_def protocol_integrity_def)
  have intact': "safe_generation_intact state'"
    using safe_generation_intact_cong[of state' state] intact0 assms(4,7) by simp
  have corrupted': "generation_not_corrupted state'"
    using corrupted0 assms(7) by (simp add: generation_not_corrupted_def)
  have shard': "shard_snapshot_integrity state'"
    using shard_snapshot_integrity_cong[of state' state] shard0 assms(3,4,6) by simp
  have progress': "in_progress_integrity state'"
    using in_progress_integrity_cong[of state' state] progress0 assms(3,4,5) by simp
  have typed': "blobs_typed state'"
    using blobs_typed_cong[of state' state] typed0 assms(4) by simp
  have owned': "snapshot_blobs_owned state'"
    by (rule snapshot_blobs_owned_idle[OF owned0 assms(4,3,5,6)]) (simp add: assms(2))
  have overwrite': "no_blob_overwrite state'"
    using overwrite0 assms(8) by (simp add: no_blob_overwrite_def)
  from intact' corrupted' operation' shard' progress' typed' owned' overwrite'
  show ?thesis
    by (rule integrity_invariantI)
qed

lemma set_pending_generation_preserves_integrity_invariant:
  assumes "integrity_invariant state"
    and "set_pending_generation state state'"
  shows "integrity_invariant state'"
proof -
  from assms(2) obtain snapshot repository_data expected new metadata' where
    in_flight: "in_flight state = Some (Write_index_gen snapshot
                                          (Set_pending_generation repository_data expected))"
    and task: "(new, metadata') = set_pending_generation_task (repository_metadata state)"
    and state': "state' = state\<lparr>
      repository_metadata := metadata',
      in_flight           := Some (Write_index_gen snapshot
                                     (Ensure_safe_generation_exists repository_data expected new))
    \<rparr>"
    by (auto simp: set_pending_generation_def)
  from task have "generation metadata' = generation (repository_metadata state)"
    by (simp add: set_pending_generation_task_def)
  from assms(1) in_flight have old: "(\<exists>statuses. snapshots_in_progress state snapshot = Some statuses
                                                 \<and> all_shards_succeeded statuses)
                                     \<and> protocol_integrity state (Set_pending_generation repository_data expected)"
    by (auto simp: integrity_invariant_def operation_integrity_def)
  show ?thesis
    by (rule protocol_move_integrity[OF assms(1)])
      (use state' old task in \<open>auto simp: protocol_integrity_def set_pending_generation_task_def\<close>)
qed

text \<open>
  The existence check does not change the store. If the expected generation's blob is missing the
  operation moves to the detector with that fact recorded.
\<close>

lemma ensure_safe_generation_exists_preserves_integrity_invariant:
  assumes "integrity_invariant state"
    and "ensure_safe_generation_exists state state'"
  shows "integrity_invariant state'"
proof -
  from assms(2) obtain snapshot repository_data expected new where
    in_flight: "in_flight state = Some (Write_index_gen snapshot
                                          (Ensure_safe_generation_exists
                                               repository_data
                                               expected
                                               new))"
    by (auto simp: ensure_safe_generation_exists_def)
  from assms(1) in_flight have old: "(\<exists>statuses. snapshots_in_progress state snapshot = Some statuses
                                                 \<and> all_shards_succeeded statuses)
                                     \<and> protocol_integrity state (Ensure_safe_generation_exists
                                                                     repository_data
                                                                     expected
                                                                     new)"
    by (auto simp: integrity_invariant_def operation_integrity_def)
  from assms(2) in_flight obtain position' where
    in_flight': "in_flight state' = Some (Write_index_gen snapshot position')"
    and unchanged: "blob_store state' = blob_store state"
    "repository_metadata state' = repository_metadata state"
    "snapshots_in_progress state' = snapshots_in_progress state"
    "finalized state' = finalized state" "shard_in_flight state' = shard_in_flight state"
    "blob_overwritten state' = blob_overwritten state"
    and position': "position' = Write_index_blob repository_data expected new
                    \<or> (position' = Mark_repo_corrupted expected
                       \<and> expected \<noteq> empty_repo_gen
                       \<and> blob_store state (Index_generation_blob expected) = None)"
    by (auto simp: ensure_safe_generation_exists_def blob_exists_def split: if_splits)
  have "protocol_integrity state position'"
    using old position' by (auto simp: protocol_integrity_def)
  moreover have "protocol_integrity state' position' = protocol_integrity state position'"
    using unchanged(1) by (simp add: protocol_integrity_def)
  show ?thesis
    by (rule protocol_move_integrity[OF assms(1) in_flight'])
      (use unchanged old calculation in \<open>simp_all add: protocol_integrity_def\<close>)
qed

text \<open>
  The new @{type repository_data} references only present blobs: the old data's blobs are present
  because the safe generation is intact, the snapshot's metadata blobs have all been written, and
  every successful shard wrote complete shard blobs before it reported.
\<close>

lemma start_write_index_gen_preserves_integrity_invariant:
  assumes "generation_invariant state"
    and "integrity_invariant state"
    and "start_write_index_gen state state'"
  shows "integrity_invariant state'"
proof -
  from assms(3) obtain snapshot generations expected existing metas where
    in_flight: "in_flight state = Some (Write_metadata_blobs
                                            snapshot
                                            generations
                                            expected
                                            existing
                                            metas
                                            {})"
    and state': "state' = state\<lparr>
      in_flight := Some (Write_index_gen snapshot
                           (Set_pending_generation (add_snapshot snapshot generations metas existing)
                              expected))
    \<rparr>"
    by (auto simp: start_write_index_gen_def)
  from assms(2) obtain
    intact0: "safe_generation_intact state"
    and operation0: "operation_integrity state"
    and progress0: "in_progress_integrity state"
    by (rule integrity_invariantE)
  from operation0 in_flight have old: "in_progress_matches state snapshot generations
                                       \<and> repository_data_at (blob_store state) expected = Some existing
                                       \<and> snapshot_metadata_blobs snapshot metas \<subseteq> present_blobs (blob_store state)"
    by (simp add: operation_integrity_def)
  from generation_invariant_operation[OF assms(1) in_flight]
  have generation: "generation (repository_metadata state) = expected" by simp
  from old obtain statuses where
    entry: "snapshots_in_progress state snapshot = Some statuses"
    and succeeded: "all_shards_succeeded statuses"
    and generations: "generations = success_generations statuses"
    by (auto simp: in_progress_matches_def)
  have existing_present: "reachable_blobs (blob_store state) existing \<subseteq> present_blobs (blob_store state)"
    by (rule existing_data_reachable[OF intact0 generation]) (use old in blast)
  have shards: "\<And>index shard generation.
      generations (index, shard) = Some generation
      \<Longrightarrow> shard_snapshot_blob_ok (blob_store state) index shard snapshot
        \<and> (\<forall>uuid. generation = Shard_generation uuid
             \<longrightarrow> shard_generation_blob_ok (blob_store state) index shard uuid)"
  proof -
    fix index shard generation
    assume "generations (index, shard) = Some generation"
    with generations have "statuses (index, shard) = Some (Shard_success generation)"
      by (cases "statuses (index, shard)") (auto simp: success_generations_def split: shard_snapshot_status.splits)
    from progress0[unfolded in_progress_integrity_def, THEN conjunct2, THEN conjunct2, THEN conjunct2,
        rule_format, OF entry this]
    show "shard_snapshot_blob_ok (blob_store state) index shard snapshot
          \<and> (\<forall>uuid. generation = Shard_generation uuid
               \<longrightarrow> shard_generation_blob_ok (blob_store state) index shard uuid)" .
  qed
  have present: "reachable_blobs (blob_store state)
                   (add_snapshot snapshot generations metas existing)
                 \<subseteq> present_blobs (blob_store state)"
    by (rule reachable_blobs_add_snapshot[OF existing_present _ shards]) (use old in auto)
  have ex: "\<exists>statuses. snapshots_in_progress state snapshot = Some statuses
                       \<and> all_shards_succeeded statuses"
    using entry succeeded by blast
  have protocol: "protocol_integrity state (Set_pending_generation
                                              (add_snapshot snapshot generations metas existing)
                                              expected)"
    using present by (simp add: protocol_integrity_def)
  show ?thesis
    by (rule protocol_move_integrity[OF assms(2)])
      (use state' ex protocol in simp_all)
qed

text \<open>
  The corruption detector cannot fire: its position records the safe generation's blob missing,
  while the safe generation is intact, and so has its root blob.
\<close>

lemma mark_repo_corrupted_preserves_integrity_invariant:
  assumes "generation_invariant state"
    and "integrity_invariant state"
    and "mark_repo_corrupted state state'"
  shows "integrity_invariant state'"
proof -
  from assms(3) obtain snapshot expected where
    in_flight: "in_flight state = Some (Write_index_gen snapshot (Mark_repo_corrupted expected))"
    by (auto simp: mark_repo_corrupted_def)
  from generation_invariant_operation[OF assms(1) in_flight]
  have generation: "generation (repository_metadata state) = expected" by simp
  from assms(2) in_flight have missing: "expected \<noteq> empty_repo_gen
                                         \<and> blob_store state (Index_generation_blob expected) = None"
    by (auto simp: integrity_invariant_def operation_integrity_def protocol_integrity_def)
  from assms(2) generation missing have "blob_store state (Index_generation_blob expected) \<noteq> None"
    by (metis integrity_invariantE intact_root_present safe_generation_intact_def)
  with missing have False by simp
  then show ?thesis ..
qed

text \<open>
  The write of the new root blob creates a blob that is absent, since the claimed generation is
  above every existing root blob. The blob holds the data whose blobs are all present.
\<close>

lemma write_index_blob_preserves_integrity_invariant:
  assumes "generation_invariant state"
    and "integrity_invariant state"
    and "write_index_blob state state'"
  shows "integrity_invariant state'"
proof -
  from assms(3) obtain snapshot repository_data expected new response blob_store' where
    in_flight: "in_flight state = Some (Write_index_gen snapshot
                                          (Write_index_blob repository_data expected new))"
    and written: "(response, blob_store') \<in> write_blob
                                                True
                                                (Index_generation_blob new)
                                                (Repository_data_blob repository_data)
                                                (blob_store state)"
    and state': "state' = state\<lparr>
      blob_store               := blob_store',
      in_flight                := (case response of
                       Write_succeeded \<Rightarrow>
                         Some (Write_index_gen snapshot (Write_index_latest
                                                             repository_data
                                                             expected
                                                             new))
                     | Already_exists \<Rightarrow> None),
      index_blob_written_twice := (index_blob_written_twice state
                                   \<or> response = Already_exists)
    \<rparr>"
    by (auto simp: write_index_blob_def)
  from generation_invariant_claim[OF assms(1) in_flight, of new]
  have "\<forall>blob_generation. blob_store state (Index_generation_blob blob_generation) \<noteq> None
          \<longrightarrow> blob_generation < new"
    by simp
  then have absent: "blob_store state (Index_generation_blob new) = None" by blast
  from write_blob_create_if_absent_missing[OF written absent]
  have response: "response = Write_succeeded"
    and store: "blob_store' = (blob_store state)(Index_generation_blob new \<mapsto>
      Repository_data_blob repository_data)"
    by simp_all
  from assms(2) obtain
    corrupted0: "generation_not_corrupted state"
    and operation0: "operation_integrity state"
    and typed0: "blobs_typed state"
    and owned0: "snapshot_blobs_owned state"
    and overwrite0: "no_blob_overwrite state"
    by (rule integrity_invariantE)
  from operation0 in_flight have old: "(\<exists>statuses. snapshots_in_progress state snapshot = Some statuses
                                                   \<and> all_shards_succeeded statuses)
                                       \<and> protocol_integrity state (Write_index_blob
                                                                       repository_data
                                                                       expected
                                                                       new)"
    by (simp add: operation_integrity_def)
  have store': "blob_store state' = (blob_store state)(Index_generation_blob new \<mapsto>
      Repository_data_blob repository_data)"
    using state' store by simp
  have extends: "store_extends (blob_store state) (blob_store state')"
    using store' absent store_extends_write by simp
  have unchanged: "snapshots_in_progress state' = snapshots_in_progress state"
    "finalized state' = finalized state" "shard_in_flight state' = shard_in_flight state"
    "generation (repository_metadata state') = generation (repository_metadata state)"
    "blob_overwritten state' = blob_overwritten state"
    using state' by simp_all
  have written_names: "\<And>name. blob_store state name = None \<Longrightarrow> blob_store state' name \<noteq> None
                         \<Longrightarrow> master_blob name"
    using store' by (auto split: if_splits)
  from master_write_integrity[OF assms(2) extends written_names unchanged(1,2,3,4)]
  have intact': "safe_generation_intact state'" and progress': "in_progress_integrity state'"
    and shard': "shard_snapshot_integrity state'" by simp_all
  have corrupted': "generation_not_corrupted state'"
    using corrupted0 unchanged(4) by (simp add: generation_not_corrupted_def)
  have typed': "blobs_typed state'"
    using typed0 store' by (auto simp: blobs_typed_def content_fits_def split: if_splits)
  have operation': "operation_integrity state'"
  proof -
    from old have refs: "reachable_blobs (blob_store state) repository_data
                          \<subseteq> present_blobs (blob_store state)"
      by (simp add: protocol_integrity_def)
    from reachable_blobs_present_extends[OF extends refs]
    have refs': "reachable_blobs (blob_store state') repository_data
                  \<subseteq> present_blobs (blob_store state')" .
    have "protocol_integrity state' (Write_index_latest repository_data expected new)"
      using refs' store' by (simp add: protocol_integrity_def)
    then show ?thesis using state' response old unchanged(1)
      by (simp add: operation_integrity_def)
  qed
  have owned': "snapshot_blobs_owned state'"
  proof (rule snapshot_blobs_owned_step[OF owned0])
    fix blob_name snapshot'
    assume "blob_snapshot blob_name = Some snapshot'"
    then show "blob_store state' blob_name = blob_store state blob_name"
      using store' by (cases blob_name) auto
  next
    show "snapshots_in_progress state' = snapshots_in_progress state" using unchanged by simp
    show "finalized state' = finalized state" using unchanged by simp
    show "in_flight state' = None \<Longrightarrow> in_flight state = None" using state' response by simp
  next
    fix operation
    assume "shard_in_flight state = Some operation" "shard_snapshot_written operation"
    then show "\<exists>operation'. shard_in_flight state' = Some operation'
                            \<and> shard_snapshot_target operation' = shard_snapshot_target operation
                            \<and> shard_snapshot_written operation'"
      using unchanged by simp
  qed
  have overwrite': "no_blob_overwrite state'"
    using overwrite0 unchanged(5) by (simp add: no_blob_overwrite_def)
  from intact' corrupted' operation' shard' progress' typed' owned' overwrite'
  show ?thesis
    by (rule integrity_invariantI)
qed

text \<open>
  The best-effort write of @{text "index.latest"} overwrites a blob that no snapshot references, so
  it keeps the store growing in the sense of @{const store_extends}.
\<close>

lemma write_index_latest_preserves_integrity_invariant:
  assumes "integrity_invariant state"
    and "write_index_latest state state'"
  shows "integrity_invariant state'"
proof -
  from assms(2) obtain snapshot repository_data expected new response blob_store' where
    in_flight: "in_flight state = Some (Write_index_gen snapshot
                                          (Write_index_latest repository_data expected new))"
    and written: "(response, blob_store') \<in> write_blob
                                                False
                                                Index_latest_blob
                                                (Index_latest_generation new)
                                                (blob_store state)"
    and state': "state' = state\<lparr>
      blob_store := blob_store',
      in_flight  := Some (Write_index_gen snapshot (Set_safe_generation repository_data expected new))
    \<rparr>"
    by (auto simp: write_index_latest_def)
  from write_blob_overwrite[OF written]
  have store: "blob_store' = (blob_store state)(Index_latest_blob \<mapsto> Index_latest_generation new)"
    by simp
  from assms(1) obtain
    corrupted0: "generation_not_corrupted state"
    and operation0: "operation_integrity state"
    and typed0: "blobs_typed state"
    and owned0: "snapshot_blobs_owned state"
    and overwrite0: "no_blob_overwrite state"
    by (rule integrity_invariantE)
  from operation0 in_flight have old: "(\<exists>statuses. snapshots_in_progress state snapshot = Some statuses
                                                   \<and> all_shards_succeeded statuses)
                                       \<and> protocol_integrity state (Write_index_latest
                                                                       repository_data
                                                                       expected
                                                                       new)"
    by (simp add: operation_integrity_def)
  have store': "blob_store state' = (blob_store state)(Index_latest_blob \<mapsto> Index_latest_generation new)"
    using state' store by simp
  have extends: "store_extends (blob_store state) (blob_store state')"
    using store' store_extends_write_latest by simp
  have unchanged: "snapshots_in_progress state' = snapshots_in_progress state"
    "finalized state' = finalized state" "shard_in_flight state' = shard_in_flight state"
    "generation (repository_metadata state') = generation (repository_metadata state)"
    "blob_overwritten state' = blob_overwritten state"
    using state' by simp_all
  have written_names: "\<And>name. blob_store state name = None \<Longrightarrow> blob_store state' name \<noteq> None
                         \<Longrightarrow> master_blob name"
    using store' by (auto split: if_splits)
  from master_write_integrity[OF assms(1) extends written_names unchanged(1,2,3,4)]
  have intact': "safe_generation_intact state'" and progress': "in_progress_integrity state'"
    and shard': "shard_snapshot_integrity state'" by simp_all
  have corrupted': "generation_not_corrupted state'"
    using corrupted0 unchanged(4) by (simp add: generation_not_corrupted_def)
  have typed': "blobs_typed state'"
    using typed0 store' by (auto simp: blobs_typed_def content_fits_def split: if_splits)
  have operation': "operation_integrity state'"
  proof -
    from old obtain refs: "reachable_blobs (blob_store state) repository_data
                            \<subseteq> present_blobs (blob_store state)"
      and root: "blob_store state (Index_generation_blob new) = Some (Repository_data_blob repository_data)"
      by (auto simp: protocol_integrity_def)
    from reachable_blobs_present_extends[OF extends refs]
    have refs': "reachable_blobs (blob_store state') repository_data
                  \<subseteq> present_blobs (blob_store state')" .
    from root store' have root': "blob_store state' (Index_generation_blob new)
                                   = Some (Repository_data_blob repository_data)"
      by simp
    have "protocol_integrity state' (Set_safe_generation repository_data expected new)"
      using refs' root' by (simp add: protocol_integrity_def)
    then show ?thesis using state' old unchanged(1) by (simp add: operation_integrity_def)
  qed
  have owned': "snapshot_blobs_owned state'"
  proof (rule snapshot_blobs_owned_step[OF owned0])
    fix blob_name snapshot'
    assume "blob_snapshot blob_name = Some snapshot'"
    then show "blob_store state' blob_name = blob_store state blob_name"
      using store' by (cases blob_name) auto
  next
    show "snapshots_in_progress state' = snapshots_in_progress state" using unchanged by simp
    show "finalized state' = finalized state" using unchanged by simp
    show "in_flight state' = None \<Longrightarrow> in_flight state = None" using state' by simp
  next
    fix operation
    assume "shard_in_flight state = Some operation" "shard_snapshot_written operation"
    then show "\<exists>operation'. shard_in_flight state' = Some operation'
                            \<and> shard_snapshot_target operation' = shard_snapshot_target operation
                            \<and> shard_snapshot_written operation'"
      using unchanged by simp
  qed
  have overwrite': "no_blob_overwrite state'"
    using overwrite0 unchanged(5) by (simp add: no_blob_overwrite_def)
  from intact' corrupted' operation' shard' progress' typed' owned' overwrite'
  show ?thesis
    by (rule integrity_invariantI)
qed

text \<open>
  The final step makes the new generation the safe one, completes the snapshot and finalizes it.
  The new root blob holds data whose referenced blobs are present, so the new generation is
  intact. The snapshot was the only one in progress, so afterwards none is, and the snapshots whose
  blobs exist are all finalized.
\<close>

lemma set_safe_generation_preserves_integrity_invariant:
  assumes "generation_invariant state"
    and "integrity_invariant state"
    and "set_safe_generation state state'"
  shows "integrity_invariant state'"
proof -
  from assms(3) obtain snapshot repository_data expected new succeeded metadata' where
    in_flight: "in_flight state = Some (Write_index_gen snapshot
                                          (Set_safe_generation repository_data expected new))"
    and task: "(succeeded, metadata')
               = set_safe_generation_task expected new (repository_metadata state)"
    and state': "state' = state\<lparr>
      repository_metadata   := metadata',
      in_flight             := None,
      snapshots_in_progress := (if succeeded
                                then complete_snapshot_task snapshot (snapshots_in_progress state)
                                else snapshots_in_progress state),
      finalized             := (if succeeded then insert snapshot (finalized state)
                                else finalized state)
    \<rparr>"
    by (auto simp: set_safe_generation_def)
  from generation_invariant_operation[OF assms(1) in_flight]
    generation_invariant_claim[OF assms(1) in_flight, of new]
  have generation: "generation (repository_metadata state) = expected"
    and pending: "pending_generation (repository_metadata state) = new" by simp_all
  from assms(1) have at_least: "empty_repo_gen \<le> pending_generation (repository_metadata state)"
    by (simp add: generation_invariant_def pending_at_least_empty_def)
  from task generation pending have succeeded: "succeeded"
    and metadata': "metadata' = \<lparr>generation = new, pending_generation = new\<rparr>"
    by (simp_all add: set_safe_generation_task_def)
  from assms(2) obtain
    intact0: "safe_generation_intact state"
    and shard0: "shard_snapshot_integrity state"
    and progress0: "in_progress_integrity state"
    and typed0: "blobs_typed state"
    and owned0: "snapshot_blobs_owned state"
    and overwrite0: "no_blob_overwrite state"
    and operation0: "operation_integrity state"
    by (rule integrity_invariantE)
  from operation0 in_flight have old: "(\<exists>statuses. snapshots_in_progress state snapshot = Some statuses
                                                   \<and> all_shards_succeeded statuses)
                                       \<and> protocol_integrity state (Set_safe_generation
                                                                       repository_data
                                                                       expected
                                                                       new)"
    by (simp add: operation_integrity_def)
  then obtain statuses where
    entry: "snapshots_in_progress state snapshot = Some statuses"
    and succeeded_shards: "all_shards_succeeded statuses"
    and refs: "reachable_blobs (blob_store state) repository_data \<subseteq> present_blobs (blob_store state)"
    and root: "blob_store state (Index_generation_blob new) = Some (Repository_data_blob repository_data)"
    by (auto simp: protocol_integrity_def)
  from progress0 entry have one: "\<And>other. snapshots_in_progress state other \<noteq> None \<Longrightarrow> other = snapshot"
    by (auto simp: in_progress_integrity_def)
  have none': "\<And>other. snapshots_in_progress state' other = None"
  proof -
    fix other
    show "snapshots_in_progress state' other = None"
    proof (cases "other = snapshot")
      case True
      with state' succeeded show ?thesis by (simp add: complete_snapshot_task_def)
    next
      case False
      with one have "snapshots_in_progress state other = None" by blast
      with state' succeeded False show ?thesis by (simp add: complete_snapshot_task_def)
    qed
  qed
  have no_shard: "shard_in_flight state = None"
  proof (cases "shard_in_flight state")
    case (Some operation)
    obtain target_snapshot target_index target_shard where
      target: "shard_snapshot_target operation = (target_snapshot, target_index, target_shard)"
      by (cases "shard_snapshot_target operation") auto
    from shard_snapshot_integrity_pending_in_flight[OF shard0 Some target]
    obtain target_statuses previous where
      target_entry: "snapshots_in_progress state target_snapshot = Some target_statuses"
      and target_status: "target_statuses (target_index, target_shard) = Some (Shard_init previous)"
      by (auto simp: shard_pending_def)
    from one target_entry have "target_snapshot = snapshot" by simp
    with entry target_entry have "target_statuses = statuses" by simp
    with succeeded_shards target_status show ?thesis by (auto simp: all_shards_succeeded_def)
  qed simp
  have unchanged: "blob_store state' = blob_store state" "shard_in_flight state' = shard_in_flight state"
    "blob_overwritten state' = blob_overwritten state"
    using state' by simp_all
  have generation': "generation (repository_metadata state') = new"
    using state' metadata' by simp
  have intact': "safe_generation_intact state'"
  proof (cases "new = empty_repo_gen")
    case True
    then show ?thesis using generation' unchanged by (simp add: safe_generation_intact_def intact_empty_repo_gen)
  next
    case False
    with root have "repository_data_at (blob_store state) new = Some repository_data"
      by (simp add: repository_data_at_def)
    with refs show ?thesis
      using generation' unchanged by (auto simp: safe_generation_intact_def intact_def)
  qed
  have corrupted': "generation_not_corrupted state'"
    using generation' at_least pending
    by (simp add: generation_not_corrupted_def corrupted_repo_gen_def empty_repo_gen_def)
  have operation': "operation_integrity state'"
    using state' by (simp add: operation_integrity_def)
  have shard': "shard_snapshot_integrity state'"
    using state' no_shard by (simp add: shard_snapshot_integrity_def)
  have progress': "in_progress_integrity state'"
    using none' by (simp add: in_progress_integrity_def)
  have typed': "blobs_typed state'"
    using blobs_typed_cong[of state' state] typed0 unchanged by simp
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
      by (simp_all add: snapshot_blobs_owned_def)
    have fin: "finalized state' = insert snapshot (finalized state)"
      using state' succeeded by simp
    have part1': "\<forall>blob_name named. blob_store state' blob_name \<noteq> None
          \<longrightarrow> blob_snapshot blob_name = Some named
          \<longrightarrow> named \<in> finalized state' \<or> snapshots_in_progress state' named \<noteq> None"
    proof (intro allI impI)
      fix blob_name named
      assume "blob_store state' blob_name \<noteq> None" "blob_snapshot blob_name = Some named"
      with unchanged(1) have "blob_store state blob_name \<noteq> None" by simp
      from part1[rule_format, OF this \<open>blob_snapshot blob_name = Some named\<close>]
      show "named \<in> finalized state' \<or> snapshots_in_progress state' named \<noteq> None"
      proof
        assume "named \<in> finalized state"
        then show ?thesis using fin by simp
      next
        assume "snapshots_in_progress state named \<noteq> None"
        then have "named = snapshot" by (rule one)
        then show ?thesis using fin by simp
      qed
    qed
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
      with unchanged(1) have "blob_store state (Shard_snapshot_blob index shard named) \<noteq> None"
        by simp
      from part2[rule_format, OF this] show
        "named \<in> finalized state'
         \<or> (\<exists>statuses reported. snapshots_in_progress state' named = Some statuses
                                \<and> statuses (index, shard) = Some (Shard_success reported))
         \<or> (\<exists>operation. shard_in_flight state' = Some operation
                        \<and> shard_snapshot_target operation = (named, index, shard)
                        \<and> shard_snapshot_written operation)"
        using one fin no_shard by (auto simp: unchanged(2))
    qed
    have part3': "in_flight state' = None
          \<longrightarrow> (\<forall>snapshot'. snapshots_in_progress state' snapshot' \<noteq> None
                \<longrightarrow> blob_store state' (Snapshot_info_blob snapshot') = None
                  \<and> blob_store state' (Global_metadata_blob snapshot') = None)"
      using none' by simp
    from part1' part2' part3' show ?thesis by (simp add: snapshot_blobs_owned_def)
  qed
  have overwrite': "no_blob_overwrite state'"
    using overwrite0 unchanged(3) by (simp add: no_blob_overwrite_def)
  from intact' corrupted' operation' shard' progress' typed' owned' overwrite'
  show ?thesis
    by (rule integrity_invariantI)
qed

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

theorem system_step_preserves_integrity_invariant:
  assumes "generation_invariant state"
    and "integrity_invariant state"
    and "system_step state state'"
  shows "integrity_invariant state'"
proof -
  from assms(3) show ?thesis
    unfolding system_step_def
  proof (elim disjE)
    assume "start_snapshot state state'"
    then show ?thesis using assms(1,2) by (metis start_snapshot_preserves_integrity_invariant)
  next
    assume "start_snapshot_shard state state'"
    then show ?thesis using assms(1,2) by (metis start_snapshot_shard_preserves_integrity_invariant)
  next
    assume "read_shard_generation state state'"
    then show ?thesis using assms(1,2) by (metis read_shard_generation_preserves_integrity_invariant)
  next
    assume "write_shard_generation_blob state state'"
    then show ?thesis using assms(1,2) by (metis write_shard_generation_blob_preserves_integrity_invariant)
  next
    assume "write_data_blob state state'"
    then show ?thesis using assms(1,2) by (metis write_data_blob_preserves_integrity_invariant)
  next
    assume "write_shard_snapshot_blob state state'"
    then show ?thesis using assms(1,2) by (metis write_shard_snapshot_blob_preserves_integrity_invariant)
  next
    assume "report_shard_generation state state'"
    then show ?thesis using assms(1,2) by (metis report_shard_generation_preserves_integrity_invariant)
  next
    assume "start_finalize_snapshot state state'"
    then show ?thesis using assms(1,2) by (metis start_finalize_snapshot_preserves_integrity_invariant)
  next
    assume "get_repository_data state state'"
    then show ?thesis using assms(1,2) by (metis get_repository_data_preserves_integrity_invariant)
  next
    assume "write_metadata_blob state state'"
    then show ?thesis using assms(1,2) by (metis write_metadata_blob_preserves_integrity_invariant)
  next
    assume "start_write_index_gen state state'"
    then show ?thesis using assms(1,2) by (metis start_write_index_gen_preserves_integrity_invariant)
  next
    assume "set_pending_generation state state'"
    then show ?thesis using assms(1,2) by (metis set_pending_generation_preserves_integrity_invariant)
  next
    assume "ensure_safe_generation_exists state state'"
    then show ?thesis using assms(1,2) by (metis ensure_safe_generation_exists_preserves_integrity_invariant)
  next
    assume "mark_repo_corrupted state state'"
    then show ?thesis using assms(1,2) by (metis mark_repo_corrupted_preserves_integrity_invariant)
  next
    assume "write_index_blob state state'"
    then show ?thesis using assms(1,2) by (metis write_index_blob_preserves_integrity_invariant)
  next
    assume "write_index_latest state state'"
    then show ?thesis using assms(1,2) by (metis write_index_latest_preserves_integrity_invariant)
  next
    assume "set_safe_generation state state'"
    then show ?thesis using assms(1,2) by (metis set_safe_generation_preserves_integrity_invariant)
  next
    assume "restore_step state state'"
    then show ?thesis using assms(2) by (metis restore_step_preserves_integrity_invariant)
  qed
qed

end
