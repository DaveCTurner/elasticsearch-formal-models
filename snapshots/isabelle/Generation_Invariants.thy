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
     \<and> (\<forall>key operation. shard_in_flight state key = Some operation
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

subsection \<open>Helper lemmas for the preservation proofs\<close>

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
    and "\<And>key operation. shard_in_flight state' key = Some operation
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
  moreover have "\<forall>key operation. shard_in_flight state' key = Some operation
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
    and "\<And>key operation. shard_in_flight state' key = Some operation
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
  fix key operation
  assume "shard_in_flight state' key = Some operation"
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
  "generation_invariant state \<Longrightarrow> shard_in_flight state key = Some operation
    \<Longrightarrow> shard_chosen_uuids operation \<subseteq> used_uuids state"
  by (cases key) (simp add: generation_invariant_def uuids_used_def)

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

end
