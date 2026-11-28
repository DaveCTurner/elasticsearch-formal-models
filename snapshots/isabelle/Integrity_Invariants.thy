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
  The shard snapshot at each position, for one record. At every position the shard is still assigned. Before the
  new generation blob is written, the history it will list is present, as is the previous
  generation blob when it is read. After it is written, the blob lists the history and the files of the
  snapshot, reused and new, and every stored data blob it lists is present or still outstanding.
  Only the new files are outstanding, and they are absent; the reused ones are present. When the shard snapshot is complete, both the new generation blob and the shard-level
  @{text "snap-"} blob are complete.
\<close>

primrec shard_position_integrity :: "system_state \<Rightarrow> snapshot_shard \<Rightarrow> bool"
  where "shard_position_integrity state (Read_shard_generation snapshot index shard previous) =
    (shard_pending state snapshot index shard
     \<and> shard_generation_blob_ok (blob_store state) index shard previous)"
  | "shard_position_integrity state (Write_shard_generation_blob snapshot index shard history) =
    (shard_pending state snapshot index shard
     \<and> stored_data_blobs index shard history \<subseteq> present_blobs (blob_store state))"
  | "shard_position_integrity state (Write_data_blobs snapshot index shard new files outstanding) =
    (shard_pending state snapshot index shard
     \<and> (\<exists>listed. blob_store state (Shard_generation_blob index shard new)
                 = Some (Shard_generation_content listed)
                 \<and> files \<subseteq> listed
                 \<and> stored_data_blobs index shard listed
                   \<subseteq> present_blobs (blob_store state) \<union> Data_blob index shard ` outstanding)
     \<and> (\<forall>uuid \<in> outstanding. blob_store state (Data_blob index shard uuid) = None))"
  | "shard_position_integrity state (Report_shard_generation snapshot index shard new) =
    (shard_pending state snapshot index shard
     \<and> shard_generation_blob_ok (blob_store state) index shard new
     \<and> shard_snapshot_blob_ok (blob_store state) index shard snapshot)"

text \<open>
  A shard snapshot record belongs to its own shard: every blob it names (the shard-level
  @{text "snap-"} blob, the new generation blob, the data blobs it has still to upload) is in the
  container of the shard whose key holds the record. A step of one shard therefore cannot write
  another shard's blobs, and cannot make another shard's outstanding blobs present.
\<close>

definition shard_record_own_shard :: "index_id \<times> shard_id \<Rightarrow> snapshot_shard \<Rightarrow> bool"
  where "shard_record_own_shard key operation =
    (\<forall>blob_name \<in> shard_record_blobs operation. blob_shard blob_name = Some key)"

text \<open>The record at a key is in its own shard and its position is sound.\<close>

definition shard_snapshot_integrity_at ::
  "system_state \<Rightarrow> index_id \<times> shard_id \<Rightarrow> snapshot_shard \<Rightarrow> bool"
  where "shard_snapshot_integrity_at state key operation =
    (shard_record_own_shard key operation \<and> shard_position_integrity state operation)"

definition shard_snapshot_integrity :: "system_state \<Rightarrow> bool"
  where "shard_snapshot_integrity state =
    (\<forall>key operation. shard_in_flight state key = Some operation
       \<longrightarrow> shard_snapshot_integrity_at state key operation)"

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
  finalized, or a shard snapshot record of that shard has just written it. While nothing is finalizing a snapshot in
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
            \<or> (\<exists>operation. shard_in_flight state (index, shard) = Some operation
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

text \<open>
  A finalize waits for every shard of its snapshot. While it is in flight, every shard the snapshot
  covers has reported success, whatever the number of its indices and shards, and the shard-level
  @{text "snap-"} blob of each is complete.
\<close>

lemma operation_integrity_all_shards_complete:
  assumes "integrity_invariant state"
    and "in_flight state = Some operation"
    and "snapshots_in_progress state (finalizing_snapshot operation) = Some statuses"
    and "statuses (index, shard) = Some status"
  shows "(\<exists>reported. status = Shard_success reported)
         \<and> shard_snapshot_blob_ok (blob_store state) index shard (finalizing_snapshot operation)"
proof -
  from assms(1) have operation0: "operation_integrity state" and progress0: "in_progress_integrity state"
    by (simp_all add: integrity_invariant_def)
  from operation_integrity_in_progress[OF operation0 assms(2)] assms(3)
  have succeeded: "all_shards_succeeded statuses" by simp
  with assms(4) obtain reported where status: "status = Shard_success reported"
    unfolding all_shards_succeeded_def by blast
  with progress0 assms(3,4) show ?thesis
    by (auto simp: in_progress_integrity_def)
qed

lemma shard_position_integrity_pending:
  "shard_position_integrity state operation
    \<Longrightarrow> shard_snapshot_target operation = (snapshot, index, shard)
    \<Longrightarrow> shard_pending state snapshot index shard"
  by (cases operation) auto

lemma shard_snapshot_integrity_pending_in_flight:
  "shard_snapshot_integrity state \<Longrightarrow> shard_in_flight state key = Some operation
    \<Longrightarrow> shard_snapshot_target operation = (snapshot, index, shard)
    \<Longrightarrow> shard_pending state snapshot index shard"
  by (cases key) (auto simp: shard_snapshot_integrity_def shard_snapshot_integrity_at_def
      dest: shard_position_integrity_pending)

lemma shard_snapshot_integrity_at_in_flight:
  "shard_snapshot_integrity state \<Longrightarrow> shard_in_flight state key = Some operation
    \<Longrightarrow> shard_snapshot_integrity_at state key operation"
  by (cases key) (simp add: shard_snapshot_integrity_def)

text \<open>A shard snapshot record names only blobs of its own shard's container.\<close>

lemma shard_snapshot_integrity_own_shard:
  "shard_snapshot_integrity state \<Longrightarrow> shard_in_flight state key = Some operation
    \<Longrightarrow> blob_name \<in> shard_record_blobs operation \<Longrightarrow> blob_shard blob_name = Some key"
  by (cases key)
    (auto simp: shard_snapshot_integrity_def shard_snapshot_integrity_at_def shard_record_own_shard_def)

text \<open>
  The record of a shard is made of the names of that shard, so a record built from an index and a
  shard satisfies the clause at the key of that index and shard.
\<close>

lemma shard_record_own_shard_target:
  "shard_snapshot_target operation = (snapshot, index, shard)
    \<Longrightarrow> shard_record_own_shard (index, shard) operation"
  by (cases operation) (auto simp: shard_record_own_shard_def)

text \<open>
  Deduplication. While the data blobs of a shard snapshot are being written, every stored file of
  the snapshot that is not outstanding is present: this holds for the reused files, which the
  snapshot never writes, and for the new files already written. A stored file whose blob is
  present is not outstanding, so a reused blob is never the target of an upload.
\<close>

lemma write_data_blobs_files_present:
  assumes "shard_position_integrity state (Write_data_blobs
                                               snapshot
                                               index
                                               shard
                                               new
                                               files
                                               outstanding)"
  shows "stored_data_blobs index shard files - Data_blob index shard ` outstanding
          \<subseteq> present_blobs (blob_store state)"
proof -
  from assms obtain listed where
    files: "files \<subseteq> listed"
    and covered: "stored_data_blobs index shard listed
                  \<subseteq> present_blobs (blob_store state) \<union> Data_blob index shard ` outstanding"
    by auto
  have "stored_data_blobs index shard files \<subseteq> stored_data_blobs index shard listed"
    using files by (auto simp: stored_data_blobs_def)
  with covered show ?thesis by blast
qed

lemma write_data_blobs_present_not_outstanding:
  assumes "shard_position_integrity state (Write_data_blobs
                                               snapshot
                                               index
                                               shard
                                               new
                                               files
                                               outstanding)"
    and "blob_store state (Data_blob index shard uuid) \<noteq> None"
  shows "uuid \<notin> outstanding"
  using assms by auto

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

lemma shard_position_integrity_cong:
  "snapshots_in_progress state' = snapshots_in_progress state \<Longrightarrow> blob_store state' = blob_store state
    \<Longrightarrow> shard_position_integrity state' operation = shard_position_integrity state operation"
  by (cases operation) (simp_all add: shard_pending_def)

lemma shard_snapshot_integrity_at_cong:
  "snapshots_in_progress state' = snapshots_in_progress state \<Longrightarrow> blob_store state' = blob_store state
    \<Longrightarrow> shard_snapshot_integrity_at state' key operation
      = shard_snapshot_integrity_at state key operation"
  unfolding shard_snapshot_integrity_at_def
  by (metis shard_position_integrity_cong)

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
    and "\<And>key operation. shard_in_flight state key = Some operation \<Longrightarrow> shard_snapshot_written operation
           \<Longrightarrow> \<exists>operation'. shard_in_flight state' key = Some operation'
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
          \<or> (\<exists>operation. shard_in_flight state (index, shard) = Some operation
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
          \<or> (\<exists>operation. shard_in_flight state' (index, shard) = Some operation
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
          \<or> (\<exists>operation. shard_in_flight state' (index, shard) = Some operation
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

end
