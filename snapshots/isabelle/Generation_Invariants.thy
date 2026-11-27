theory Generation_Invariants
  imports System
begin

section \<open>Generation invariants\<close>

text \<open>
  The discipline of the pending and safe generations and of the root blobs written under them:
  each claimed generation is above every root blob written so far, no root blob is written twice,
  and the finalize in flight agrees with the cluster state. The ghost set of used UUIDs contains
  every UUID that a blob name or an operation holds, so that a UUID chosen outside it is fresh.
\<close>

subsection \<open>Clauses\<close>

text \<open>The safe generation never exceeds the pending one.\<close>

definition generation_at_most_pending :: "system_state \<Rightarrow> bool"
  where "generation_at_most_pending state =
    (generation (repository_metadata state) \<le> pending_generation (repository_metadata state))"

text \<open>The pending generation is never below the empty generation.\<close>

definition pending_at_least_empty :: "system_state \<Rightarrow> bool"
  where "pending_at_least_empty state =
    (empty_repo_gen \<le> pending_generation (repository_metadata state))"

text \<open>No root blob exists above the pending generation.\<close>

definition index_blobs_not_above_pending :: "system_state \<Rightarrow> bool"
  where "index_blobs_not_above_pending state =
    (\<forall>blob_generation.
       blob_store state (Index_generation_blob blob_generation) \<noteq> None
       \<longrightarrow> blob_generation \<le> pending_generation (repository_metadata state))"

text \<open>
  The finalize in flight builds on the current safe generation, from its start. Once the
  root-blob protocol has claimed a generation, that generation is the pending one and is above the
  expected one. Until the protocol has written its root blob, every existing root blob is below
  its claimed generation (the claim is fresh).
\<close>

definition operation_generations :: "system_state \<Rightarrow> bool"
  where "operation_generations state =
    (\<forall>operation. in_flight state = Some operation
       \<longrightarrow> generation (repository_metadata state) = finalize_expected_generation operation
         \<and> (\<forall>position new. protocol_position operation = Some position
              \<longrightarrow> claimed_generation position = Some new
              \<longrightarrow> pending_generation (repository_metadata state) = new
                \<and> expected_generation position < new
                \<and> (index_blob_unwritten position
                   \<longrightarrow> (\<forall>blob_generation.
                          blob_store state (Index_generation_blob blob_generation) \<noteq> None
                          \<longrightarrow> blob_generation < new))))"

text \<open>The UUIDs in the names of the blobs of a store.\<close>

definition stored_uuids :: "repository_blob_store \<Rightarrow> uuid set"
  where "stored_uuids repository_store =
    {uuid. \<exists>blob_name. repository_store blob_name \<noteq> None \<and> blob_uuid blob_name = Some uuid}"

lemma stored_uuids_write:
  "stored_uuids (repository_store(blob_name \<mapsto> content))
    \<subseteq> stored_uuids repository_store \<union> set_option (blob_uuid blob_name)"
  by (auto simp: stored_uuids_def)

text \<open>
  Every UUID in the name of a blob in the store, and every UUID that an operation has chosen and
  not yet used for a write, is in the ghost set of used UUIDs.
\<close>

definition uuids_used :: "system_state \<Rightarrow> bool"
  where "uuids_used state =
    (stored_uuids (blob_store state) \<subseteq> used_uuids state
     \<and> (\<forall>operation. shard_in_flight state = Some operation
          \<longrightarrow> shard_chosen_uuids operation \<subseteq> used_uuids state)
     \<and> (\<forall>operation. in_flight state = Some operation
          \<longrightarrow> finalize_chosen_uuids operation \<subseteq> used_uuids state))"

text \<open>
  The finalize's outstanding metadata writes are confined to its own metadata blobs, so none of them
  writes a root blob @{text "index-<generation>"}.
\<close>

definition finalize_writes_confined :: "system_state \<Rightarrow> bool"
  where "finalize_writes_confined state =
    (\<forall>operation. in_flight state = Some operation \<longrightarrow> outstanding_confined operation)"

text \<open>No create-if-absent write of an existing root blob was ever attempted.\<close>

definition no_index_blob_overwrite :: "system_state \<Rightarrow> bool"
  where "no_index_blob_overwrite state = (\<not> index_blob_written_twice state)"

definition generation_invariant :: "system_state \<Rightarrow> bool"
  where "generation_invariant state =
    (generation_at_most_pending state
     \<and> pending_at_least_empty state
     \<and> index_blobs_not_above_pending state
     \<and> operation_generations state
     \<and> no_index_blob_overwrite state
     \<and> uuids_used state
     \<and> finalize_writes_confined state)"

lemmas generation_clause_defs = generation_invariant_def generation_at_most_pending_def
  pending_at_least_empty_def index_blobs_not_above_pending_def operation_generations_def
  no_index_blob_overwrite_def uuids_used_def finalize_writes_confined_def

lemma generation_invariant_initial:
  "initial_state state \<Longrightarrow> generation_invariant state"
  by (auto simp: initial_state_def generation_clause_defs stored_uuids_def initial_repository_metadata_def)

subsection \<open>Preservation by each rule\<close>

text \<open>
  A step that leaves the generations, the root blobs and the ghost flag alone, and only moves the
  finalize record to a position that agrees with the old one on the expected generation and on the
  root-blob protocol position, preserves the clauses about generations. The clause about UUIDs is
  shown by each rule.
\<close>

lemma generation_invariant_frame:
  assumes "generation_invariant state"
    and "repository_metadata state' = repository_metadata state"
    and "index_blob_written_twice state' = index_blob_written_twice state"
    and "\<And>blob_generation. blob_store state' (Index_generation_blob blob_generation)
           = blob_store state (Index_generation_blob blob_generation)"
    and "\<And>operation. in_flight state' = Some operation
           \<Longrightarrow> \<exists>previous. in_flight state = Some previous
                        \<and> finalize_expected_generation operation = finalize_expected_generation previous
                        \<and> protocol_position operation = protocol_position previous"
    and "stored_uuids (blob_store state') \<subseteq> used_uuids state'"
    and "\<And>operation. shard_in_flight state' = Some operation
           \<Longrightarrow> shard_chosen_uuids operation \<subseteq> used_uuids state'"
    and "\<And>operation. in_flight state' = Some operation
           \<Longrightarrow> finalize_chosen_uuids operation \<subseteq> used_uuids state'"
    and "\<And>operation. in_flight state' = Some operation \<Longrightarrow> outstanding_confined operation"
  shows "generation_invariant state'"
proof -
  have "operation_generations state'"
    unfolding operation_generations_def
  proof (intro allI impI)
    fix operation
    assume "in_flight state' = Some operation"
    from assms(5)[OF this] obtain previous where
      previous: "in_flight state = Some previous"
      "finalize_expected_generation operation = finalize_expected_generation previous"
      "protocol_position operation = protocol_position previous"
      by blast
    from assms(1) previous(1)
    have old: "generation (repository_metadata state) = finalize_expected_generation previous"
      "\<And>position new. protocol_position previous = Some position
         \<Longrightarrow> claimed_generation position = Some new
         \<Longrightarrow> pending_generation (repository_metadata state) = new
           \<and> expected_generation position < new
           \<and> (index_blob_unwritten position
              \<longrightarrow> (\<forall>blob_generation.
                     blob_store state (Index_generation_blob blob_generation) \<noteq> None
                     \<longrightarrow> blob_generation < new))"
      by (auto simp: generation_invariant_def operation_generations_def)
    show "generation (repository_metadata state') = finalize_expected_generation operation
          \<and> (\<forall>position new. protocol_position operation = Some position
               \<longrightarrow> claimed_generation position = Some new
               \<longrightarrow> pending_generation (repository_metadata state') = new
                 \<and> expected_generation position < new
                 \<and> (index_blob_unwritten position
                    \<longrightarrow> (\<forall>blob_generation.
                           blob_store state' (Index_generation_blob blob_generation) \<noteq> None
                           \<longrightarrow> blob_generation < new)))"
      using previous old assms(2,4) by auto
  qed
  moreover have "index_blobs_not_above_pending state'"
    using assms(1,2,4)
    by (auto simp: generation_invariant_def index_blobs_not_above_pending_def)
  moreover have "\<forall>operation. shard_in_flight state' = Some operation
                   \<longrightarrow> shard_chosen_uuids operation \<subseteq> used_uuids state'"
    using assms(7) by blast
  moreover have "\<forall>operation. in_flight state' = Some operation
                   \<longrightarrow> finalize_chosen_uuids operation \<subseteq> used_uuids state'"
    using assms(8) by blast
  moreover have "\<forall>operation. in_flight state' = Some operation \<longrightarrow> outstanding_confined operation"
    using assms(9) by blast
  ultimately show ?thesis
    using assms(1,2,3,6)
    by (simp add: generation_invariant_def generation_at_most_pending_def pending_at_least_empty_def
        no_index_blob_overwrite_def uuids_used_def finalize_writes_confined_def)
qed

text \<open>The same for a rule of the data node, which does not move the master's operation.\<close>

lemma generation_invariant_data_node_step:
  assumes "generation_invariant state"
    and "repository_metadata state' = repository_metadata state"
    and "in_flight state' = in_flight state"
    and "index_blob_written_twice state' = index_blob_written_twice state"
    and "\<And>blob_generation. blob_store state' (Index_generation_blob blob_generation)
           = blob_store state (Index_generation_blob blob_generation)"
    and "stored_uuids (blob_store state') \<subseteq> used_uuids state'"
    and "\<And>operation. shard_in_flight state' = Some operation
           \<Longrightarrow> shard_chosen_uuids operation \<subseteq> used_uuids state'"
    and "used_uuids state \<subseteq> used_uuids state'"
  shows "generation_invariant state'"
proof (rule generation_invariant_frame[OF assms(1,2,4,5)])
  fix operation
  assume "in_flight state' = Some operation"
  with assms(3) have "in_flight state = Some operation" by simp
  then show "\<exists>previous. in_flight state = Some previous
                        \<and> finalize_expected_generation operation = finalize_expected_generation previous
                        \<and> protocol_position operation = protocol_position previous"
    by blast
next
  show "stored_uuids (blob_store state') \<subseteq> used_uuids state'" by (rule assms(6))
next
  fix operation
  assume "shard_in_flight state' = Some operation"
  then show "shard_chosen_uuids operation \<subseteq> used_uuids state'" by (rule assms(7))
next
  fix operation
  assume "in_flight state' = Some operation"
  with assms(3) have "in_flight state = Some operation" by simp
  moreover from assms(1) have "\<And>operation. in_flight state = Some operation
                                 \<Longrightarrow> finalize_chosen_uuids operation \<subseteq> used_uuids state"
    by (simp add: generation_invariant_def uuids_used_def)
  ultimately show "finalize_chosen_uuids operation \<subseteq> used_uuids state'"
    using assms(8) by blast
next
  fix operation
  assume "in_flight state' = Some operation"
  with assms(1,3) show "outstanding_confined operation"
    by (simp add: generation_invariant_def finalize_writes_confined_def)
qed

lemma generation_invariant_stored_uuids:
  "generation_invariant state \<Longrightarrow> stored_uuids (blob_store state) \<subseteq> used_uuids state"
  by (simp add: generation_invariant_def uuids_used_def)

lemma generation_invariant_shard_chosen_uuids:
  "generation_invariant state \<Longrightarrow> shard_in_flight state = Some operation
    \<Longrightarrow> shard_chosen_uuids operation \<subseteq> used_uuids state"
  by (simp add: generation_invariant_def uuids_used_def)

lemma generation_invariant_finalize_chosen_uuids:
  "generation_invariant state \<Longrightarrow> in_flight state = Some operation
    \<Longrightarrow> finalize_chosen_uuids operation \<subseteq> used_uuids state"
  by (simp add: generation_invariant_def uuids_used_def)

lemma generation_invariant_confined:
  "generation_invariant state \<Longrightarrow> in_flight state = Some operation \<Longrightarrow> outstanding_confined operation"
  by (simp add: generation_invariant_def finalize_writes_confined_def)

lemma generation_invariant_operation:
  "generation_invariant state \<Longrightarrow> in_flight state = Some operation
    \<Longrightarrow> generation (repository_metadata state) = finalize_expected_generation operation"
  by (simp add: generation_invariant_def operation_generations_def)

lemma generation_invariant_claim:
  "generation_invariant state \<Longrightarrow> in_flight state = Some (Write_index_gen snapshot position)
    \<Longrightarrow> claimed_generation position = Some new
    \<Longrightarrow> pending_generation (repository_metadata state) = new
      \<and> expected_generation position < new
      \<and> (index_blob_unwritten position
         \<longrightarrow> (\<forall>blob_generation.
                blob_store state (Index_generation_blob blob_generation) \<noteq> None
                \<longrightarrow> blob_generation < new))"
  by (simp add: generation_invariant_def operation_generations_def)

subsection \<open>Preservation by each rule\<close>

lemma start_snapshot_preserves_generation_invariant:
  assumes "generation_invariant state"
    and "start_snapshot state state'"
  shows "generation_invariant state'"
proof -
  from assms(2) obtain in_progress' where state': "state' = state\<lparr>snapshots_in_progress := in_progress'\<rparr>"
    by (auto simp: start_snapshot_def)
  show ?thesis
    by (rule generation_invariant_data_node_step[OF assms(1)])
      (use state' generation_invariant_stored_uuids[OF assms(1)]
         generation_invariant_shard_chosen_uuids[OF assms(1)] in auto)
qed

lemma start_snapshot_shard_preserves_generation_invariant:
  assumes "generation_invariant state"
    and "start_snapshot_shard state state'"
  shows "generation_invariant state'"
proof -
  from assms(2) obtain snapshot index shard previous where
    state': "state' = state\<lparr>shard_in_flight := Some (initial_shard_position
                                                         snapshot
                                                         index
                                                         shard
                                                         previous)\<rparr>"
    by (auto simp: start_snapshot_shard_def)
  have "shard_chosen_uuids (initial_shard_position snapshot index shard previous) = {}"
    by (cases previous) simp_all
  then show ?thesis
    by (intro generation_invariant_data_node_step[OF assms(1)])
      (use state' generation_invariant_stored_uuids[OF assms(1)] in auto)
qed

lemma read_shard_generation_preserves_generation_invariant:
  assumes "generation_invariant state"
    and "read_shard_generation state state'"
  shows "generation_invariant state'"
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
  from read_blob_store[OF read] have "blob_store' = blob_store state" .
  then show ?thesis
    by (intro generation_invariant_data_node_step[OF assms(1)])
      (use state' generation_invariant_stored_uuids[OF assms(1)] in auto)
qed

lemma write_data_blob_preserves_generation_invariant:
  assumes "generation_invariant state"
    and "write_data_blob state state'"
  shows "generation_invariant state'"
proof -
  from assms(2) obtain snapshot index shard new_generation files outstanding uuid response
      blob_store' where
    in_flight: "shard_in_flight state = Some (Write_data_blobs
                                                  snapshot
                                                  index
                                                  shard
                                                  new_generation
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
                                    new_generation
                                    files
                                    (outstanding - {uuid})),
      blob_overwritten := (blob_overwritten state
                           \<or> blob_store state (Data_blob index shard uuid) \<noteq> None)
    \<rparr>"
    by (auto simp: write_data_blob_def)
  from write_blob_overwrite[OF written]
  have store: "blob_store' = (blob_store state)(Data_blob index shard uuid \<mapsto> Data_content)"
    by simp
  have "stored_uuids blob_store' \<subseteq> stored_uuids (blob_store state)
          \<union> set_option (blob_uuid (Data_blob index shard uuid))"
    unfolding store by (rule stored_uuids_write)
  moreover have "shard_chosen_uuids (Write_data_blobs
                                         snapshot
                                         index
                                         shard
                                         new_generation
                                         files
                                         outstanding) \<subseteq> used_uuids state"
    by (rule generation_invariant_shard_chosen_uuids[OF assms(1) in_flight])
  ultimately show ?thesis
    by (intro generation_invariant_data_node_step[OF assms(1)])
      (use state' store member generation_invariant_stored_uuids[OF assms(1)] in
         \<open>auto simp: subset_iff\<close>)
qed

lemma write_shard_snapshot_blob_preserves_generation_invariant:
  assumes "generation_invariant state"
    and "write_shard_snapshot_blob state state'"
  shows "generation_invariant state'"
proof -
  from assms(2) obtain snapshot index shard new_generation files response blob_store' where
    in_flight: "shard_in_flight state = Some (Write_data_blobs
                                                  snapshot
                                                  index
                                                  shard
                                                  new_generation
                                                  files
                                                  {})"
    and written: "(response, blob_store') \<in>
        write_blob
            False
            (Shard_snapshot_blob index shard snapshot)
            (Shard_snapshot_content files)
            (blob_store state)"
    and state': "state' = state\<lparr>
      blob_store       := blob_store',
      shard_in_flight  := Some (Report_shard_generation snapshot index shard new_generation),
      blob_overwritten := (blob_overwritten state
                           \<or> blob_store state (Shard_snapshot_blob index shard snapshot) \<noteq> None)
    \<rparr>"
    by (auto simp: write_shard_snapshot_blob_def)
  from write_blob_overwrite[OF written]
  have store: "blob_store' = (blob_store state)
                (Shard_snapshot_blob index shard snapshot \<mapsto> Shard_snapshot_content files)"
    by simp
  have "stored_uuids blob_store' \<subseteq> stored_uuids (blob_store state)
          \<union> set_option (blob_uuid (Shard_snapshot_blob index shard snapshot))"
    unfolding store by (rule stored_uuids_write)
  moreover have "shard_chosen_uuids (Write_data_blobs snapshot index shard new_generation files {})
                   \<subseteq> used_uuids state"
    by (rule generation_invariant_shard_chosen_uuids[OF assms(1) in_flight])
  ultimately show ?thesis
    by (intro generation_invariant_data_node_step[OF assms(1)])
      (use state' store generation_invariant_stored_uuids[OF assms(1)] in
         \<open>auto simp: subset_iff\<close>)
qed

lemma report_shard_generation_preserves_generation_invariant:
  assumes "generation_invariant state"
    and "report_shard_generation state state'"
  shows "generation_invariant state'"
proof -
  from assms(2) obtain in_progress' where
    state': "state' = state\<lparr>snapshots_in_progress := in_progress', shard_in_flight := None\<rparr>"
    by (auto simp: report_shard_generation_def)
  show ?thesis
    by (intro generation_invariant_data_node_step[OF assms(1)])
      (use state' generation_invariant_stored_uuids[OF assms(1)] in auto)
qed

lemma write_shard_generation_blob_preserves_generation_invariant:
  assumes "generation_invariant state"
    and "write_shard_generation_blob state state'"
  shows "generation_invariant state'"
proof -
  from assms(2) obtain snapshot index shard history new_generation files response blob_store' where
    in_flight: "shard_in_flight state = Some (Write_shard_generation_blob
                                                  snapshot
                                                  index
                                                  shard
                                                  history)"
    and written: "(response, blob_store') \<in>
        write_blob
            False
            (Shard_generation_blob index shard new_generation)
            (Shard_generation_content (history \<union> files))
            (blob_store state)"
    and state': "state' = state\<lparr>
      blob_store       := blob_store',
      shard_in_flight  := Some (Write_data_blobs
                                    snapshot
                                    index
                                    shard
                                    new_generation
                                    files
                                    {uuid. Stored_file uuid \<in> files}),
      blob_overwritten := (blob_overwritten state
                           \<or> blob_store state (Shard_generation_blob index shard new_generation)
                             \<noteq> None),
      used_uuids       := used_uuids state \<union> insert new_generation (data_file_uuid ` files)
    \<rparr>"
    by (auto simp: write_shard_generation_blob_def)
  from write_blob_overwrite[OF written]
  have store: "blob_store' = (blob_store state)
                  (Shard_generation_blob index shard new_generation \<mapsto>
                     Shard_generation_content (history \<union> files))"
    by simp
  have "stored_uuids blob_store' \<subseteq> stored_uuids (blob_store state)
          \<union> set_option (blob_uuid (Shard_generation_blob index shard new_generation))"
    unfolding store by (rule stored_uuids_write)
  moreover have "{uuid. Stored_file uuid \<in> files} \<subseteq> data_file_uuid ` files"
    by (auto simp: image_iff) (metis data_file_uuid.simps(1))
  ultimately show ?thesis
    by (intro generation_invariant_data_node_step[OF assms(1)])
      (use state' store generation_invariant_stored_uuids[OF assms(1)] in
         \<open>auto simp: subset_iff\<close>)
qed

lemma start_finalize_snapshot_preserves_generation_invariant:
  assumes "generation_invariant state"
    and "start_finalize_snapshot state state'"
  shows "generation_invariant state'"
  using assms
  by (auto simp: start_finalize_snapshot_def generation_clause_defs)

lemma get_repository_data_preserves_generation_invariant:
  assumes "generation_invariant state"
    and "get_repository_data state state'"
  shows "generation_invariant state'"
proof -
  from assms(2) obtain snapshot generations expected existing metas blob_store' where
    in_flight: "in_flight state = Some (Get_repository_data snapshot generations expected)"
    and read: "if expected = empty_repo_gen
               then existing = empty_repository_data \<and> blob_store' = blob_store state
               else (Blob_content (Repository_data_blob existing), blob_store') \<in>
                      read_blob (Index_generation_blob expected) (blob_store state)"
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
  have chosen: "{uuid. \<exists>blob_name \<in> snapshot_metadata_blobs snapshot metas.
                          blob_uuid blob_name = Some uuid}
                \<subseteq> {uuid. \<exists>index. metas index = Some uuid}"
    by (auto simp: snapshot_metadata_blobs_def)
  show ?thesis
    by (rule generation_invariant_frame[OF assms(1)])
      (use state' store in_flight chosen generation_invariant_stored_uuids[OF assms(1)]
         generation_invariant_shard_chosen_uuids[OF assms(1)] in
         \<open>auto simp: subset_iff\<close>)
qed

lemma write_metadata_blob_preserves_generation_invariant:
  assumes "generation_invariant state"
    and "write_metadata_blob state state'"
  shows "generation_invariant state'"
proof -
  from assms(2) obtain snapshot generations expected existing metas outstanding blob_name response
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
  have not_root: "\<forall>blob_generation. blob_name \<noteq> Index_generation_blob blob_generation"
    using snapshot_metadata_blobs_not_root member confined by blast
  have "stored_uuids blob_store' \<subseteq> stored_uuids (blob_store state)
          \<union> set_option (blob_uuid blob_name)"
    unfolding store by (rule stored_uuids_write)
  moreover have chosen: "finalize_chosen_uuids (Write_metadata_blobs
                                                    snapshot
                                                    generations
                                                    expected
                                                    existing
                                                    metas
                                                    outstanding)
                           \<subseteq> used_uuids state"
    by (rule generation_invariant_finalize_chosen_uuids[OF assms(1) in_flight])
  ultimately have uuids: "stored_uuids blob_store' \<subseteq> used_uuids state"
    using member generation_invariant_stored_uuids[OF assms(1)]
    by (auto simp: subset_iff split: option.splits)
  show ?thesis
  proof (rule generation_invariant_frame[OF assms(1)])
    show "repository_metadata state' = repository_metadata state" using state' by simp
    show "index_blob_written_twice state' = index_blob_written_twice state" using state' by simp
    show "\<And>blob_generation. blob_store state' (Index_generation_blob blob_generation)
            = blob_store state (Index_generation_blob blob_generation)"
      using state' store not_root by fastforce
    show "\<And>operation. in_flight state' = Some operation \<Longrightarrow>
            \<exists>previous. in_flight state = Some previous
                       \<and> finalize_expected_generation operation = finalize_expected_generation previous
                       \<and> protocol_position operation = protocol_position previous"
      using state' in_flight by auto
    show "stored_uuids (blob_store state') \<subseteq> used_uuids state'"
      using state' uuids by auto
    show "\<And>operation. shard_in_flight state' = Some operation
            \<Longrightarrow> shard_chosen_uuids operation \<subseteq> used_uuids state'"
      using state' generation_invariant_shard_chosen_uuids[OF assms(1)] by auto
    show "\<And>operation. in_flight state' = Some operation
            \<Longrightarrow> finalize_chosen_uuids operation \<subseteq> used_uuids state'"
      using state' chosen by (auto simp: subset_iff)
    show "\<And>operation. in_flight state' = Some operation \<Longrightarrow> outstanding_confined operation"
      using state' confined by auto
  qed
qed

lemma start_write_index_gen_preserves_generation_invariant:
  assumes "generation_invariant state"
    and "start_write_index_gen state state'"
  shows "generation_invariant state'"
proof -
  from assms(2) obtain snapshot generations expected existing metas where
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
  from generation_invariant_operation[OF assms(1) in_flight]
  have generation: "generation (repository_metadata state) = expected" by simp
  show ?thesis
    using assms(1) state' generation
    unfolding generation_clause_defs
    by simp
qed

text \<open>
  A step of the root-blob protocol touches only the metadata, the root blobs and the master's
  record, which stays at a protocol position or ends. It preserves the clauses about UUIDs and
  confinement, so the rule has to show only the clauses about generations.
\<close>

lemma generation_invariant_protocol_step:
  assumes "generation_invariant state"
    and "in_flight state = Some (Write_index_gen snapshot position)"
    and "in_flight state' = None
         \<or> (\<exists>position'. in_flight state' = Some (Write_index_gen snapshot position'))"
    and "shard_in_flight state' = shard_in_flight state"
    and "used_uuids state' = used_uuids state"
    and "stored_uuids (blob_store state') \<subseteq> stored_uuids (blob_store state)"
    and "\<not> index_blob_written_twice state'"
    and "generation_at_most_pending state'"
    and "pending_at_least_empty state'"
    and "index_blobs_not_above_pending state'"
    and "operation_generations state'"
  shows "generation_invariant state'"
proof -
  have uuids: "uuids_used state'"
    using assms(1,3,4,5,6) generation_invariant_stored_uuids[OF assms(1)]
      generation_invariant_shard_chosen_uuids[OF assms(1)]
    by (auto simp: uuids_used_def subset_iff)
  have confined: "finalize_writes_confined state'"
    using assms(3) by (auto simp: finalize_writes_confined_def)
  show ?thesis
    using assms(7,8,9,10,11) uuids confined
    by (simp add: generation_invariant_def no_index_blob_overwrite_def)
qed

lemma set_pending_generation_preserves_generation_invariant:
  assumes "generation_invariant state"
    and "set_pending_generation state state'"
  shows "generation_invariant state'"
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
  from task have new: "new = pending_generation (repository_metadata state) + 1"
    and metadata': "metadata' = repository_metadata state
                      \<lparr>pending_generation := pending_generation (repository_metadata state) + 1\<rparr>"
    by (simp_all add: set_pending_generation_task_def)
  from generation_invariant_operation[OF assms(1) in_flight]
  have generation: "generation (repository_metadata state) = expected" by simp
  from assms(1) have
    at_most: "generation_at_most_pending state"
    and at_least: "pending_at_least_empty state"
    and not_above: "index_blobs_not_above_pending state"
    and twice: "\<not> index_blob_written_twice state"
    by (simp_all add: generation_invariant_def no_index_blob_overwrite_def)
  show ?thesis
  proof (rule generation_invariant_protocol_step[OF assms(1) in_flight])
    show "in_flight state' = None
          \<or> (\<exists>position'. in_flight state' = Some (Write_index_gen snapshot position'))"
      using state' by auto
    show "shard_in_flight state' = shard_in_flight state" using state' by simp
    show "used_uuids state' = used_uuids state" using state' by simp
    show "stored_uuids (blob_store state') \<subseteq> stored_uuids (blob_store state)" using state' by simp
    show "\<not> index_blob_written_twice state'" using state' twice by simp
    show "generation_at_most_pending state'"
      using state' metadata' at_most by (simp add: generation_at_most_pending_def)
    show "pending_at_least_empty state'"
      using state' metadata' at_least by (simp add: pending_at_least_empty_def)
    show "index_blobs_not_above_pending state'"
      using state' metadata' not_above by (auto simp: index_blobs_not_above_pending_def)
    show "operation_generations state'"
      using state' metadata' new generation at_most not_above
      by (auto simp: operation_generations_def generation_at_most_pending_def
          index_blobs_not_above_pending_def less_Suc_eq_le)
  qed
qed

lemma ensure_safe_generation_exists_preserves_generation_invariant:
  assumes "generation_invariant state"
    and "ensure_safe_generation_exists state state'"
  shows "generation_invariant state'"
proof -
  from assms(2) obtain snapshot repository_data expected new where
    in_flight: "in_flight state = Some (Write_index_gen snapshot
                                          (Ensure_safe_generation_exists
                                               repository_data
                                               expected
                                               new))"
    by (auto simp: ensure_safe_generation_exists_def)
  have store: "blob_store state' = blob_store state"
    using assms(2) in_flight
    by (auto simp: ensure_safe_generation_exists_def dest: blob_exists_store split: if_splits)
  have metadata: "repository_metadata state' = repository_metadata state"
    and flag: "index_blob_written_twice state' = index_blob_written_twice state"
    and shard: "shard_in_flight state' = shard_in_flight state"
    and used: "used_uuids state' = used_uuids state"
    using assms(2) in_flight
    by (auto simp: ensure_safe_generation_exists_def split: if_splits)
  have in_flight': "\<exists>position'. in_flight state' = Some (Write_index_gen snapshot position')
                                \<and> (position' = Write_index_blob repository_data expected new
                                   \<or> position' = Mark_repo_corrupted expected)"
    using assms(2) in_flight
    by (auto simp: ensure_safe_generation_exists_def split: if_splits)
  then obtain position' where
    in_flight': "in_flight state' = Some (Write_index_gen snapshot position')"
    and position': "position' = Write_index_blob repository_data expected new
                    \<or> position' = Mark_repo_corrupted expected"
    by blast
  from generation_invariant_operation[OF assms(1) in_flight]
    generation_invariant_claim[OF assms(1) in_flight, of new]
  have old: "generation (repository_metadata state) = expected"
    "pending_generation (repository_metadata state) = new
     \<and> expected < new
     \<and> (\<forall>blob_generation. blob_store state (Index_generation_blob blob_generation) \<noteq> None
         \<longrightarrow> blob_generation < new)"
    by simp_all
  from assms(1) have
    at_most: "generation_at_most_pending state"
    and at_least: "pending_at_least_empty state"
    and not_above: "index_blobs_not_above_pending state"
    and twice: "\<not> index_blob_written_twice state"
    by (simp_all add: generation_invariant_def no_index_blob_overwrite_def)
  show ?thesis
  proof (rule generation_invariant_protocol_step[OF assms(1) in_flight])
    show "in_flight state' = None
          \<or> (\<exists>position'. in_flight state' = Some (Write_index_gen snapshot position'))"
      using in_flight' by auto
    show "shard_in_flight state' = shard_in_flight state" by (rule shard)
    show "used_uuids state' = used_uuids state" by (rule used)
    show "stored_uuids (blob_store state') \<subseteq> stored_uuids (blob_store state)" using store by simp
    show "\<not> index_blob_written_twice state'" using flag twice by simp
    show "generation_at_most_pending state'" using at_most metadata
      by (simp add: generation_at_most_pending_def)
    show "pending_at_least_empty state'" using at_least metadata
      by (simp add: pending_at_least_empty_def)
    show "index_blobs_not_above_pending state'" using not_above metadata store
      by (simp add: index_blobs_not_above_pending_def)
    show "operation_generations state'"
      using in_flight' position' metadata store old
      by (auto simp: operation_generations_def)
  qed
qed

lemma mark_repo_corrupted_preserves_generation_invariant:
  assumes "generation_invariant state"
    and "mark_repo_corrupted state state'"
  shows "generation_invariant state'"
proof -
  from assms(2) obtain snapshot expected succeeded metadata' where
    in_flight: "in_flight state = Some (Write_index_gen snapshot (Mark_repo_corrupted expected))"
    and task: "(succeeded, metadata') = mark_repo_corrupted_task expected (repository_metadata state)"
    and state': "state' = state\<lparr>repository_metadata := metadata', in_flight := None\<rparr>"
    by (auto simp: mark_repo_corrupted_def)
  from task have metadata': "pending_generation metadata' = pending_generation (repository_metadata state)
                             \<and> (generation metadata' = generation (repository_metadata state)
                                \<or> generation metadata' = corrupted_repo_gen)"
    by (auto simp: mark_repo_corrupted_task_def split: if_splits)
  from assms(1) have
    at_most: "generation_at_most_pending state"
    and at_least: "pending_at_least_empty state"
    and not_above: "index_blobs_not_above_pending state"
    and twice: "\<not> index_blob_written_twice state"
    by (simp_all add: generation_invariant_def no_index_blob_overwrite_def)
  show ?thesis
  proof (rule generation_invariant_protocol_step[OF assms(1) in_flight])
    show "in_flight state' = None
          \<or> (\<exists>position'. in_flight state' = Some (Write_index_gen snapshot position'))"
      using state' by simp
    show "shard_in_flight state' = shard_in_flight state" using state' by simp
    show "used_uuids state' = used_uuids state" using state' by simp
    show "stored_uuids (blob_store state') \<subseteq> stored_uuids (blob_store state)" using state' by simp
    show "\<not> index_blob_written_twice state'" using state' twice by simp
    show "generation_at_most_pending state'"
      using state' metadata' at_most at_least
      by (auto simp: generation_at_most_pending_def pending_at_least_empty_def corrupted_repo_gen_def
          empty_repo_gen_def)
    show "pending_at_least_empty state'"
      using state' metadata' at_least by (simp add: pending_at_least_empty_def)
    show "index_blobs_not_above_pending state'"
      using state' metadata' not_above by (simp add: index_blobs_not_above_pending_def)
    show "operation_generations state'"
      using state' by (simp add: operation_generations_def)
  qed
qed

lemma write_index_blob_preserves_generation_invariant:
  assumes "generation_invariant state"
    and "write_index_blob state state'"
  shows "generation_invariant state'"
proof -
  from assms(2) obtain snapshot repository_data expected new response blob_store' where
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
  from generation_invariant_operation[OF assms(1) in_flight]
    generation_invariant_claim[OF assms(1) in_flight, of new]
  have generation: "generation (repository_metadata state) = expected"
    and claim: "pending_generation (repository_metadata state) = new
                \<and> expected < new
                \<and> (\<forall>blob_generation.
                     blob_store state (Index_generation_blob blob_generation) \<noteq> None
                     \<longrightarrow> blob_generation < new)"
    by simp_all
  then have absent: "blob_store state (Index_generation_blob new) = None" by blast
  from write_blob_create_if_absent_missing[OF written absent]
  have response: "response = Write_succeeded"
    and store: "blob_store' = (blob_store state)(Index_generation_blob new \<mapsto>
      Repository_data_blob repository_data)"
    by simp_all
  from assms(1) have
    at_most: "generation_at_most_pending state"
    and at_least: "pending_at_least_empty state"
    and not_above: "index_blobs_not_above_pending state"
    and twice: "\<not> index_blob_written_twice state"
    by (simp_all add: generation_invariant_def no_index_blob_overwrite_def)
  show ?thesis
  proof (rule generation_invariant_protocol_step[OF assms(1) in_flight])
    show "in_flight state' = None
          \<or> (\<exists>position'. in_flight state' = Some (Write_index_gen snapshot position'))"
      using state' response by simp
    show "shard_in_flight state' = shard_in_flight state" using state' by simp
    show "used_uuids state' = used_uuids state" using state' by simp
    show "stored_uuids (blob_store state') \<subseteq> stored_uuids (blob_store state)"
      using state' store by (auto simp: stored_uuids_def)
    show "\<not> index_blob_written_twice state'" using state' response twice by simp
    show "generation_at_most_pending state'"
      using state' at_most by (simp add: generation_at_most_pending_def)
    show "pending_at_least_empty state'"
      using state' at_least by (simp add: pending_at_least_empty_def)
    show "index_blobs_not_above_pending state'"
      using state' store claim not_above
      by (auto simp: index_blobs_not_above_pending_def)
    show "operation_generations state'"
      using state' response store claim generation
      by (auto simp: operation_generations_def)
  qed
qed

lemma write_index_latest_preserves_generation_invariant:
  assumes "generation_invariant state"
    and "write_index_latest state state'"
  shows "generation_invariant state'"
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
  from generation_invariant_operation[OF assms(1) in_flight]
    generation_invariant_claim[OF assms(1) in_flight, of new]
  have generation: "generation (repository_metadata state) = expected"
    and claim: "pending_generation (repository_metadata state) = new
                \<and> expected < new"
    by simp_all
  from assms(1) have
    at_most: "generation_at_most_pending state"
    and at_least: "pending_at_least_empty state"
    and not_above: "index_blobs_not_above_pending state"
    and twice: "\<not> index_blob_written_twice state"
    by (simp_all add: generation_invariant_def no_index_blob_overwrite_def)
  show ?thesis
  proof (rule generation_invariant_protocol_step[OF assms(1) in_flight])
    show "in_flight state' = None
          \<or> (\<exists>position'. in_flight state' = Some (Write_index_gen snapshot position'))"
      using state' by simp
    show "shard_in_flight state' = shard_in_flight state" using state' by simp
    show "used_uuids state' = used_uuids state" using state' by simp
    show "stored_uuids (blob_store state') \<subseteq> stored_uuids (blob_store state)"
      using state' store by (auto simp: stored_uuids_def)
    show "\<not> index_blob_written_twice state'" using state' twice by simp
    show "generation_at_most_pending state'"
      using state' at_most by (simp add: generation_at_most_pending_def)
    show "pending_at_least_empty state'"
      using state' at_least by (simp add: pending_at_least_empty_def)
    show "index_blobs_not_above_pending state'"
      using state' store not_above by (auto simp: index_blobs_not_above_pending_def)
    show "operation_generations state'"
      using state' store claim generation by (auto simp: operation_generations_def)
  qed
qed

lemma set_safe_generation_preserves_generation_invariant:
  assumes "generation_invariant state"
    and "set_safe_generation state state'"
  shows "generation_invariant state'"
proof -
  from assms(2) obtain snapshot repository_data expected new succeeded metadata' where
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
  have claim: "pending_generation (repository_metadata state) = new"
    by simp
  from assms(1) have
    at_most: "generation_at_most_pending state"
    and at_least: "pending_at_least_empty state"
    and not_above: "index_blobs_not_above_pending state"
    and twice: "\<not> index_blob_written_twice state"
    by (simp_all add: generation_invariant_def no_index_blob_overwrite_def)
  have metadata': "generation metadata' \<le> pending_generation metadata'
                   \<and> empty_repo_gen \<le> pending_generation metadata'
                   \<and> pending_generation metadata' = pending_generation (repository_metadata state)"
    using task claim at_most at_least
    by (auto simp: set_safe_generation_task_def generation_at_most_pending_def
        pending_at_least_empty_def split: if_splits)
  show ?thesis
  proof (rule generation_invariant_protocol_step[OF assms(1) in_flight])
    show "in_flight state' = None
          \<or> (\<exists>position'. in_flight state' = Some (Write_index_gen snapshot position'))"
      using state' by simp
    show "shard_in_flight state' = shard_in_flight state" using state' by simp
    show "used_uuids state' = used_uuids state" using state' by simp
    show "stored_uuids (blob_store state') \<subseteq> stored_uuids (blob_store state)" using state' by simp
    show "\<not> index_blob_written_twice state'" using state' twice by simp
    show "generation_at_most_pending state'"
      using state' metadata' by (simp add: generation_at_most_pending_def)
    show "pending_at_least_empty state'"
      using state' metadata' by (simp add: pending_at_least_empty_def)
    show "index_blobs_not_above_pending state'"
      using state' metadata' not_above by (simp add: index_blobs_not_above_pending_def)
    show "operation_generations state'"
      using state' by (simp add: operation_generations_def)
  qed
qed

text \<open>A restore step changes only the restore records, which no clause mentions.\<close>

lemma restore_step_preserves_generation_invariant:
  assumes "generation_invariant state"
    and "restore_step state state'"
  shows "generation_invariant state'"
  using assms restore_step_fields[OF assms(2)]
  unfolding generation_clause_defs by simp

theorem system_step_preserves_generation_invariant:
  assumes "generation_invariant state"
    and "system_step state state'"
  shows "generation_invariant state'"
proof -
  from assms(2) show ?thesis
    unfolding system_step_def
  proof (elim disjE)
    assume "start_snapshot state state'"
    then show ?thesis by (rule start_snapshot_preserves_generation_invariant[OF assms(1)])
  next
    assume "start_snapshot_shard state state'"
    then show ?thesis by (rule start_snapshot_shard_preserves_generation_invariant[OF assms(1)])
  next
    assume "read_shard_generation state state'"
    then show ?thesis by (rule read_shard_generation_preserves_generation_invariant[OF assms(1)])
  next
    assume "write_shard_generation_blob state state'"
    then show ?thesis by (rule write_shard_generation_blob_preserves_generation_invariant[OF assms(1)])
  next
    assume "write_data_blob state state'"
    then show ?thesis by (rule write_data_blob_preserves_generation_invariant[OF assms(1)])
  next
    assume "write_shard_snapshot_blob state state'"
    then show ?thesis by (rule write_shard_snapshot_blob_preserves_generation_invariant[OF assms(1)])
  next
    assume "report_shard_generation state state'"
    then show ?thesis by (rule report_shard_generation_preserves_generation_invariant[OF assms(1)])
  next
    assume "start_finalize_snapshot state state'"
    then show ?thesis by (rule start_finalize_snapshot_preserves_generation_invariant[OF assms(1)])
  next
    assume "get_repository_data state state'"
    then show ?thesis by (rule get_repository_data_preserves_generation_invariant[OF assms(1)])
  next
    assume "write_metadata_blob state state'"
    then show ?thesis by (rule write_metadata_blob_preserves_generation_invariant[OF assms(1)])
  next
    assume "start_write_index_gen state state'"
    then show ?thesis by (rule start_write_index_gen_preserves_generation_invariant[OF assms(1)])
  next
    assume "set_pending_generation state state'"
    then show ?thesis by (rule set_pending_generation_preserves_generation_invariant[OF assms(1)])
  next
    assume "ensure_safe_generation_exists state state'"
    then show ?thesis by (rule ensure_safe_generation_exists_preserves_generation_invariant[OF assms(1)])
  next
    assume "mark_repo_corrupted state state'"
    then show ?thesis by (rule mark_repo_corrupted_preserves_generation_invariant[OF assms(1)])
  next
    assume "write_index_blob state state'"
    then show ?thesis by (rule write_index_blob_preserves_generation_invariant[OF assms(1)])
  next
    assume "write_index_latest state state'"
    then show ?thesis by (rule write_index_latest_preserves_generation_invariant[OF assms(1)])
  next
    assume "set_safe_generation state state'"
    then show ?thesis by (rule set_safe_generation_preserves_generation_invariant[OF assms(1)])
  next
    assume "restore_step state state'"
    then show ?thesis by (rule restore_step_preserves_generation_invariant[OF assms(1)])
  qed
qed

end
