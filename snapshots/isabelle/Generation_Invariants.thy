theory Generation_Invariants
  imports System
begin

section \<open>Generation invariants\<close>

text \<open>
  The discipline of the pending and safe generations and of the root blobs written under them:
  each claimed generation is above every root blob written so far, no root blob is written twice,
  and the operation in flight agrees with the cluster state.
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
  The operation in flight builds on the current safe generation. Once it has claimed a generation,
  that generation is the pending one and is above the expected one. Until it has written its root
  blob, every existing root blob is below its claimed generation (the claim is fresh).
\<close>

definition operation_generations :: "system_state \<Rightarrow> bool"
  where "operation_generations state =
    (case in_flight state of
       None \<Rightarrow> True
     | Some operation \<Rightarrow>
         generation (repository_metadata state) = expected_generation operation
       \<and> (case claimed_generation operation of
            None \<Rightarrow> True
          | Some new \<Rightarrow>
              pending_generation (repository_metadata state) = new
            \<and> expected_generation operation < new
            \<and> (index_blob_unwritten operation
               \<longrightarrow> (\<forall>blob_generation.
                      blob_store state (Index_generation_blob blob_generation) \<noteq> None
                      \<longrightarrow> blob_generation < new))))"

text \<open>No create-if-absent write of an existing root blob was ever attempted.\<close>

definition no_index_blob_overwrite :: "system_state \<Rightarrow> bool"
  where "no_index_blob_overwrite state = (\<not> index_blob_written_twice state)"

definition generation_invariant :: "system_state \<Rightarrow> bool"
  where "generation_invariant state =
    (generation_at_most_pending state
     \<and> pending_at_least_empty state
     \<and> index_blobs_not_above_pending state
     \<and> operation_generations state
     \<and> no_index_blob_overwrite state)"

lemma generation_invariant_initial:
  "initial_state state \<Longrightarrow> generation_invariant state"
  by (simp add: initial_state_def generation_invariant_def generation_at_most_pending_def
      pending_at_least_empty_def index_blobs_not_above_pending_def operation_generations_def
      no_index_blob_overwrite_def initial_repository_metadata_def)

subsection \<open>Preservation by each rule\<close>

lemma start_write_index_gen_preserves_generation_invariant:
  assumes "generation_invariant state"
    and "start_write_index_gen repository_data state state'"
  shows "generation_invariant state'"
  using assms
  by (auto simp: generation_invariant_def generation_at_most_pending_def pending_at_least_empty_def
      index_blobs_not_above_pending_def operation_generations_def no_index_blob_overwrite_def
      start_write_index_gen_def)

lemma set_pending_generation_preserves_generation_invariant:
  assumes "generation_invariant state"
    and "set_pending_generation state state'"
  shows "generation_invariant state'"
proof -
  from assms obtain repository_data expected where
    in_flight: "in_flight state = Some (Set_pending_generation repository_data expected)"
    and state': "state' = state\<lparr>
      repository_metadata := snd (set_pending_generation_task (repository_metadata state)),
      in_flight           := Some (Ensure_safe_generation_exists
                                       repository_data
                                       expected
                                       (pending_generation (repository_metadata state) + 1))
    \<rparr>"
    by (auto simp: set_pending_generation_def set_pending_generation_task_def)
  show ?thesis
    using assms(1) in_flight state'
    unfolding generation_invariant_def generation_at_most_pending_def pending_at_least_empty_def
      index_blobs_not_above_pending_def operation_generations_def no_index_blob_overwrite_def
      set_pending_generation_task_def
    by (auto simp: less_Suc_eq_le)
qed

lemma ensure_safe_generation_exists_preserves_generation_invariant:
  assumes "generation_invariant state"
    and "ensure_safe_generation_exists state state'"
  shows "generation_invariant state'"
  using assms
  by (auto simp: ensure_safe_generation_exists_def generation_invariant_def
      generation_at_most_pending_def pending_at_least_empty_def index_blobs_not_above_pending_def
      operation_generations_def no_index_blob_overwrite_def split: if_splits dest: blob_exists_store)

lemma mark_repo_corrupted_preserves_generation_invariant:
  assumes "generation_invariant state"
    and "mark_repo_corrupted state state'"
  shows "generation_invariant state'"
  using assms
  by (auto simp: mark_repo_corrupted_def mark_repo_corrupted_task_def generation_invariant_def
      generation_at_most_pending_def pending_at_least_empty_def index_blobs_not_above_pending_def
      operation_generations_def no_index_blob_overwrite_def corrupted_repo_gen_def empty_repo_gen_def
      split: if_splits)

lemma write_index_blob_preserves_generation_invariant:
  assumes "generation_invariant state"
    and "write_index_blob state state'"
  shows "generation_invariant state'"
proof -
  from assms(2) obtain repository_data expected new response blob_store' where
    in_flight: "in_flight state = Some (Write_index_blob repository_data expected new)"
    and written: "(response, blob_store') \<in> write_blob
                                                True
                                                (Index_generation_blob new)
                                                (Repository_data_blob repository_data)
                                                (blob_store state)"
    and state': "state' = state\<lparr>
      blob_store               := blob_store',
      in_flight                := (case response of
                       Write_succeeded \<Rightarrow> Some (Write_index_latest repository_data expected new)
                     | Already_exists \<Rightarrow> None),
      index_blob_written_twice := (index_blob_written_twice state
                                   \<or> response = Already_exists)
    \<rparr>"
    by (auto simp: write_index_blob_def)
  from assms(1) in_flight
  have claim: "generation (repository_metadata state) = expected
               \<and> pending_generation (repository_metadata state) = new
               \<and> expected < new
               \<and> (\<forall>blob_generation.
                    blob_store state (Index_generation_blob blob_generation) \<noteq> None
                    \<longrightarrow> blob_generation < new)"
    by (simp add: generation_invariant_def operation_generations_def)
  then have absent: "blob_store state (Index_generation_blob new) = None" by blast
  from write_blob_create_if_absent_missing[OF written absent]
  have response: "response = Write_succeeded"
    and store: "blob_store' = (blob_store state)(Index_generation_blob new \<mapsto>
      Repository_data_blob repository_data)"
    by simp_all
  show ?thesis
    using assms(1) claim in_flight response store state'
    unfolding generation_invariant_def generation_at_most_pending_def pending_at_least_empty_def
      index_blobs_not_above_pending_def operation_generations_def no_index_blob_overwrite_def
    by (auto split: if_splits)
qed

lemma write_index_latest_preserves_generation_invariant:
  assumes "generation_invariant state"
    and "write_index_latest state state'"
  shows "generation_invariant state'"
proof -
  from assms(2) obtain repository_data expected new response blob_store' where
    in_flight: "in_flight state = Some (Write_index_latest repository_data expected new)"
    and written: "(response, blob_store') \<in> write_blob
                                                False
                                                Index_latest_blob
                                                (Index_latest_generation new)
                                                (blob_store state)"
    and state': "state' = state\<lparr>
      blob_store := blob_store',
      in_flight  := Some (Set_safe_generation repository_data expected new)
    \<rparr>"
    by (auto simp: write_index_latest_def)
  have frame: "\<And>blob_generation. blob_store' (Index_generation_blob blob_generation)
      = blob_store state (Index_generation_blob blob_generation)"
    using write_blob_frame[OF written] by simp
  show ?thesis
    using assms(1) in_flight state' frame
    unfolding generation_invariant_def generation_at_most_pending_def pending_at_least_empty_def
      index_blobs_not_above_pending_def operation_generations_def no_index_blob_overwrite_def
    by (auto split: if_splits)
qed

lemma set_safe_generation_preserves_generation_invariant:
  assumes "generation_invariant state"
    and "set_safe_generation state state'"
  shows "generation_invariant state'"
  using assms
  by (auto simp: set_safe_generation_def set_safe_generation_task_def generation_invariant_def
      generation_at_most_pending_def pending_at_least_empty_def index_blobs_not_above_pending_def
      operation_generations_def no_index_blob_overwrite_def split: if_splits)

theorem system_step_preserves_generation_invariant:
  assumes "generation_invariant state"
    and "system_step state state'"
  shows "generation_invariant state'"
  using assms start_write_index_gen_preserves_generation_invariant
    set_pending_generation_preserves_generation_invariant
    ensure_safe_generation_exists_preserves_generation_invariant
    mark_repo_corrupted_preserves_generation_invariant
    write_index_blob_preserves_generation_invariant
    write_index_latest_preserves_generation_invariant
    set_safe_generation_preserves_generation_invariant
  unfolding system_step_def by metis

end
