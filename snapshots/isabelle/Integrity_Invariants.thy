theory Integrity_Invariants
  imports Generation_Invariants
begin

section \<open>Integrity invariants\<close>

text \<open>
  The root blob the repository's safe generation names is intact, and the corruption detector
  never fires. They rest on the write-before-reference order: the operation in flight holds only
  data whose referenced blobs are present, and its root blob is written before the safe
  generation moves to it.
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
  What the operation in flight relies on. The blobs its @{type repository_data} references are
  present. After its root blob is written, that blob holds the data. At the position that follows
  a missing safe-generation blob, the blob is missing and the generation is not the empty one.
\<close>

definition operation_integrity :: "system_state \<Rightarrow> bool"
  where "operation_integrity state =
    (case in_flight state of
       None \<Rightarrow> True
     | Some operation \<Rightarrow>
         (\<forall>repository_data.
            operation_repository_data operation = Some repository_data
            \<longrightarrow> reachable_blobs repository_data \<subseteq> present_blobs (blob_store state))
       \<and> (index_blob_written operation
          \<longrightarrow> (\<exists>repository_data new.
                 operation_repository_data operation = Some repository_data
                 \<and> claimed_generation operation = Some new
                 \<and> blob_store state (Index_generation_blob new)
                   = Some (Repository_data_blob repository_data)))
       \<and> (case operation of
            Mark_repo_corrupted expected \<Rightarrow>
              expected \<noteq> empty_repo_gen
            \<and> blob_store state (Index_generation_blob expected) = None
          | _ \<Rightarrow> True))"

definition integrity_invariant :: "system_state \<Rightarrow> bool"
  where "integrity_invariant state =
    (safe_generation_intact state \<and> generation_not_corrupted state \<and> operation_integrity state)"

lemma integrity_invariant_initial:
  "initial_state state \<Longrightarrow> integrity_invariant state"
  by (simp add: initial_state_def integrity_invariant_def safe_generation_intact_def
      generation_not_corrupted_def operation_integrity_def initial_repository_metadata_def
      intact_def corrupted_repo_gen_def empty_repo_gen_def)

subsection \<open>Helper lemmas\<close>

text \<open>A write only adds blobs.\<close>

lemma write_blob_present_blobs:
  assumes "(response, repository_store') \<in> write_blob
                                               fail_if_already_exists
                                               blob_name
                                               content
                                               repository_store"
  shows "present_blobs repository_store \<subseteq> present_blobs repository_store'"
  using write_blob_keeps_present[OF assms] by (auto simp: present_blobs_def)

text \<open>
  An intact generation stays intact when its root blob is unchanged and blobs are only added.
\<close>

lemma intact_preserved:
  assumes "intact repository_store root_generation"
    and "root_generation \<noteq> empty_repo_gen
          \<Longrightarrow> repository_store' (Index_generation_blob root_generation)
              = repository_store (Index_generation_blob root_generation)"
    and "present_blobs repository_store \<subseteq> present_blobs repository_store'"
  shows "intact repository_store' root_generation"
proof (cases "root_generation = empty_repo_gen")
  case True
  then show ?thesis by (simp add: intact_def)
next
  case False
  with assms obtain repository_data where
    "repository_store (Index_generation_blob root_generation)
       = Some (Repository_data_blob repository_data)"
    and "reachable_blobs repository_data \<subseteq> present_blobs repository_store"
    by (auto simp: intact_def)
  with False assms(2,3) show ?thesis by (auto simp: intact_def)
qed

subsection \<open>Preservation by each rule\<close>

lemma start_write_index_gen_preserves_integrity_invariant:
  assumes "integrity_invariant state"
    and "start_write_index_gen repository_data state state'"
  shows "integrity_invariant state'"
  using assms
  by (auto simp: integrity_invariant_def safe_generation_intact_def generation_not_corrupted_def
      operation_integrity_def start_write_index_gen_def)

lemma set_pending_generation_preserves_integrity_invariant:
  assumes "integrity_invariant state"
    and "set_pending_generation state state'"
  shows "integrity_invariant state'"
  using assms
  by (auto simp: integrity_invariant_def safe_generation_intact_def generation_not_corrupted_def
      operation_integrity_def set_pending_generation_def set_pending_generation_task_def)

lemma ensure_safe_generation_exists_preserves_integrity_invariant:
  assumes "integrity_invariant state"
    and "ensure_safe_generation_exists state state'"
  shows "integrity_invariant state'"
  using assms
  by (auto simp: integrity_invariant_def safe_generation_intact_def generation_not_corrupted_def
      operation_integrity_def ensure_safe_generation_exists_def blob_exists_def
      split: if_splits)

text \<open>
  The corruption detector cannot fire: the task takes effect only if the safe generation is the
  expected one, which is intact and so has its root blob, while this position records it missing.
\<close>

lemma mark_repo_corrupted_preserves_integrity_invariant:
  assumes "generation_invariant state"
    and "integrity_invariant state"
    and "mark_repo_corrupted state state'"
  shows "integrity_invariant state'"
proof -
  from assms(3) obtain expected succeeded metadata' where
    in_flight: "in_flight state = Some (Mark_repo_corrupted expected)"
    and task: "(succeeded, metadata') = mark_repo_corrupted_task expected (repository_metadata state)"
    and state': "state' = state\<lparr>repository_metadata := metadata', in_flight := None\<rparr>"
    by (auto simp: mark_repo_corrupted_def)
  from assms(1) in_flight
  have generation: "generation (repository_metadata state) = expected"
    by (simp add: generation_invariant_def operation_generations_def)
  from assms(2) in_flight
  have missing: "expected \<noteq> empty_repo_gen
                 \<and> blob_store state (Index_generation_blob expected) = None"
    by (simp add: integrity_invariant_def operation_integrity_def)
  from assms(2) generation missing
  have "blob_store state (Index_generation_blob expected) \<noteq> None"
    by (metis integrity_invariant_def intact_root_present safe_generation_intact_def)
  with missing have False by simp
  then show ?thesis ..
qed

lemma write_index_blob_preserves_integrity_invariant:
  assumes "generation_invariant state"
    and "integrity_invariant state"
    and "write_index_blob state state'"
  shows "integrity_invariant state'"
proof -
  from assms(3) obtain repository_data expected new response blob_store' where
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
  from assms(2) in_flight
  have references: "reachable_blobs repository_data \<subseteq> present_blobs (blob_store state)"
    by (simp add: integrity_invariant_def operation_integrity_def)
  have present: "present_blobs (blob_store state) \<subseteq> present_blobs blob_store'"
    using write_blob_present_blobs[OF written] .
  have intact': "intact blob_store' (generation (repository_metadata state))"
  proof (rule intact_preserved)
    show "intact (blob_store state) (generation (repository_metadata state))"
      using assms(2) by (simp add: integrity_invariant_def safe_generation_intact_def)
    show "generation (repository_metadata state) \<noteq> empty_repo_gen \<Longrightarrow>
      blob_store' (Index_generation_blob (generation (repository_metadata state)))
      = blob_store state (Index_generation_blob (generation (repository_metadata state)))"
      using claim store by auto
    show "present_blobs (blob_store state) \<subseteq> present_blobs blob_store'" by (rule present)
  qed
  show ?thesis
    using assms(2) in_flight response state' store references present intact'
    unfolding integrity_invariant_def generation_not_corrupted_def operation_integrity_def
      safe_generation_intact_def
    by auto
qed

lemma write_index_latest_preserves_integrity_invariant:
  assumes "integrity_invariant state"
    and "write_index_latest state state'"
  shows "integrity_invariant state'"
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
  have present: "present_blobs (blob_store state) \<subseteq> present_blobs blob_store'"
    using write_blob_present_blobs[OF written] .
  have intact': "intact blob_store' (generation (repository_metadata state))"
  proof (rule intact_preserved)
    show "intact (blob_store state) (generation (repository_metadata state))"
      using assms(1) by (simp add: integrity_invariant_def safe_generation_intact_def)
    show "generation (repository_metadata state) \<noteq> empty_repo_gen \<Longrightarrow>
      blob_store' (Index_generation_blob (generation (repository_metadata state)))
      = blob_store state (Index_generation_blob (generation (repository_metadata state)))"
      by (rule frame)
    show "present_blobs (blob_store state) \<subseteq> present_blobs blob_store'" by (rule present)
  qed
  show ?thesis
    using assms(1) in_flight state' frame present intact'
    unfolding integrity_invariant_def generation_not_corrupted_def operation_integrity_def
      safe_generation_intact_def
    by auto
qed

lemma set_safe_generation_preserves_integrity_invariant:
  assumes "generation_invariant state"
    and "integrity_invariant state"
    and "set_safe_generation state state'"
  shows "integrity_invariant state'"
proof -
  from assms(3) obtain repository_data expected new succeeded metadata' where
    in_flight: "in_flight state = Some (Set_safe_generation repository_data expected new)"
    and task: "(succeeded, metadata')
               = set_safe_generation_task expected new (repository_metadata state)"
    and state': "state' = state\<lparr>
      repository_metadata := metadata',
      in_flight           := None,
      finalized           := (finalized state \<or> succeeded)
    \<rparr>"
    by (auto simp: set_safe_generation_def)
  from assms(1) in_flight
  have claim: "pending_generation (repository_metadata state) = new"
    by (simp add: generation_invariant_def operation_generations_def)
  from assms(1) have "empty_repo_gen \<le> pending_generation (repository_metadata state)"
    by (simp add: generation_invariant_def pending_at_least_empty_def)
  with claim have new_valid: "new \<noteq> corrupted_repo_gen"
    by (simp add: corrupted_repo_gen_def empty_repo_gen_def)
  from assms(2) in_flight
  have written: "blob_store state (Index_generation_blob new) = Some (Repository_data_blob repository_data)"
    and references: "reachable_blobs repository_data \<subseteq> present_blobs (blob_store state)"
    by (auto simp: integrity_invariant_def operation_integrity_def)
  show ?thesis
  proof (cases succeeded)
    case True
    with task have "metadata' = \<lparr>generation = new, pending_generation = new\<rparr>"
      by (simp add: set_safe_generation_task_def split: if_splits)
    with state' written references new_valid show ?thesis
      using assms(2)
      by (auto simp: integrity_invariant_def safe_generation_intact_def generation_not_corrupted_def
          operation_integrity_def intact_def)
  next
    case False
    with task have "metadata' = repository_metadata state"
      by (simp add: set_safe_generation_task_def split: if_splits)
    with state' show ?thesis
      using assms(2)
      by (auto simp: integrity_invariant_def safe_generation_intact_def generation_not_corrupted_def
          operation_integrity_def)
  qed
qed

theorem system_step_preserves_integrity_invariant:
  assumes "generation_invariant state"
    and "integrity_invariant state"
    and "system_step state state'"
  shows "integrity_invariant state'"
  using assms start_write_index_gen_preserves_integrity_invariant
    set_pending_generation_preserves_integrity_invariant
    ensure_safe_generation_exists_preserves_integrity_invariant
    mark_repo_corrupted_preserves_integrity_invariant
    write_index_blob_preserves_integrity_invariant
    write_index_latest_preserves_integrity_invariant
    set_safe_generation_preserves_integrity_invariant
  unfolding system_step_def by metis

end
