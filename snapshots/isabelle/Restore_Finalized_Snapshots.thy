theory Restore_Finalized_Snapshots
  imports Restore_Invariants
begin

section \<open>Finalized snapshots stay in the repository\<close>

text \<open>
  A finalize in flight writes data that holds every snapshot of the generation it was built on,
  and a finalized snapshot is in the data of every generation written from its finalization
  generation on. These are the clauses @{const finalize_extends_repository} and
  @{const finalization_history}, and their preservation by every step.
\<close>

subsection \<open>The finalize in flight never loses a snapshot\<close>

text \<open>The data a protocol position writes stays above the data it was built on, whatever is added to the store.\<close>

lemma protocol_extends_data_move:
  assumes "protocol_extends_data state snapshot position"
    and "store_extends (blob_store state) (blob_store state')"
    and "operation_repository_data position' = operation_repository_data position"
    and "expected_generation position' = expected_generation position"
    and "claimed_generation position' = claimed_generation position"
  shows "protocol_extends_data state' snapshot position'"
proof -
  have "\<And>repository_data. operation_repository_data position = Some repository_data
          \<Longrightarrow> snapshot \<in> snapshots repository_data
            \<and> (\<exists>existing. repository_data_at (blob_store state') (expected_generation position)
                           = Some existing
                          \<and> keeps_snapshots existing repository_data)"
  proof -
    fix repository_data
    assume "operation_repository_data position = Some repository_data"
    with assms(1) obtain existing where
      "snapshot \<in> snapshots repository_data"
      "repository_data_at (blob_store state) (expected_generation position) = Some existing"
      "keeps_snapshots existing repository_data"
      by (auto simp: protocol_extends_data_def)
    with repository_data_at_extends[OF assms(2)] show
      "snapshot \<in> snapshots repository_data
       \<and> (\<exists>existing. repository_data_at (blob_store state') (expected_generation position)
                      = Some existing
                     \<and> keeps_snapshots existing repository_data)"
      by blast
  qed
  moreover from assms(1,5) have "\<forall>new. claimed_generation position' = Some new \<longrightarrow> empty_repo_gen < new"
    by (simp add: protocol_extends_data_def)
  ultimately show ?thesis
    using assms(3,4) by (simp add: protocol_extends_data_def)
qed

lemma finalize_data_extends_extends:
  assumes "finalize_data_extends state operation"
    and "store_extends (blob_store state) (blob_store state')"
  shows "finalize_data_extends state' operation"
proof (cases operation)
  case (Write_index_gen snapshot protocol)
  with assms show ?thesis
    using protocol_extends_data_move[OF _ assms(2)] by simp
qed simp_all

text \<open>
  A step that leaves the master's record alone and extends the store preserves the clause. Every
  rule of a data node and every restore rule is such a step.
\<close>

lemma finalize_extends_repository_extends:
  assumes "finalize_extends_repository state"
    and "store_extends (blob_store state) (blob_store state')"
    and "in_flight state' = in_flight state"
  shows "finalize_extends_repository state'"
  using assms finalize_data_extends_extends
  unfolding finalize_extends_repository_def by metis

lemma start_finalize_snapshot_preserves_finalize_extends_repository:
  assumes "start_finalize_snapshot state state'"
  shows "finalize_extends_repository state'"
  using assms
  by (auto simp: start_finalize_snapshot_def finalize_extends_repository_def)

lemma get_repository_data_preserves_finalize_extends_repository:
  assumes "get_repository_data state state'"
  shows "finalize_extends_repository state'"
  using assms
  by (auto simp: get_repository_data_def finalize_extends_repository_def)

lemma write_metadata_blob_preserves_finalize_extends_repository:
  assumes "write_metadata_blob state state'"
  shows "finalize_extends_repository state'"
  using assms
  by (auto simp: write_metadata_blob_def finalize_extends_repository_def)

lemma mark_repo_corrupted_preserves_finalize_extends_repository:
  assumes "mark_repo_corrupted state state'"
  shows "finalize_extends_repository state'"
  using assms by (auto simp: mark_repo_corrupted_def finalize_extends_repository_def)

lemma set_safe_generation_preserves_finalize_extends_repository:
  assumes "set_safe_generation state state'"
  shows "finalize_extends_repository state'"
  using assms by (auto simp: set_safe_generation_def finalize_extends_repository_def)

text \<open>
  Once the finalize has its @{type repository_data}, it is the existing data of the expected
  generation with the snapshot added. The snapshot is in progress, so it is not in the existing
  data, which is the data of the safe generation, and the new data keeps each earlier snapshot.
\<close>

lemma start_write_index_gen_preserves_finalize_extends_repository:
  assumes "generation_invariant state"
    and "integrity_invariant state"
    and "in_progress_not_in_repository state"
    and "start_write_index_gen state state'"
  shows "finalize_extends_repository state'"
proof -
  from assms(4) obtain snapshot generations expected existing metas where
    in_flight: "in_flight state = Some (Write_metadata_blobs
                                            snapshot
                                            generations
                                            expected
                                            existing
                                            metas
                                            {})"
    and state': "state' = state\<lparr>
       in_flight := Some (Write_index_gen snapshot
                            (Set_pending_generation
                               (add_snapshot snapshot generations metas existing)
                               expected))
     \<rparr>"
    by (auto simp: start_write_index_gen_def)
  from assms(2) in_flight
  have existing: "repository_data_at (blob_store state) expected = Some existing"
    and progress: "snapshots_in_progress state snapshot \<noteq> None"
    by (auto simp: integrity_invariant_def operation_integrity_def in_progress_matches_def)
  from generation_invariant_operation[OF assms(1) in_flight]
  have "generation (repository_metadata state) = expected" by simp
  with assms(3) progress existing have "snapshot \<notin> snapshots existing"
    by (auto simp: in_progress_not_in_repository_def)
  from add_snapshot_keeps_snapshots[OF this, of generations metas] existing state'
  show ?thesis
    by (auto simp: finalize_extends_repository_def protocol_extends_data_def add_snapshot_def)
qed

lemma set_pending_generation_preserves_finalize_extends_repository:
  assumes "generation_invariant state"
    and "finalize_extends_repository state"
    and "set_pending_generation state state'"
  shows "finalize_extends_repository state'"
proof -
  from assms(3) obtain snapshot repository_data expected new metadata' where
    in_flight: "in_flight state = Some (Write_index_gen snapshot
                                          (Set_pending_generation repository_data expected))"
    and task: "(new, metadata') = set_pending_generation_task (repository_metadata state)"
    and state': "state' = state\<lparr>
      repository_metadata := metadata',
      in_flight           := Some (Write_index_gen snapshot
                                     (Ensure_safe_generation_exists repository_data expected new))
    \<rparr>"
    by (auto simp: set_pending_generation_def)
  from assms(1) task have "empty_repo_gen < new"
    by (auto simp: generation_invariant_def pending_at_least_empty_def set_pending_generation_task_def)
  with assms(2) in_flight state' show ?thesis
    by (auto simp: finalize_extends_repository_def protocol_extends_data_def)
qed

lemma ensure_safe_generation_exists_preserves_finalize_extends_repository:
  assumes "finalize_extends_repository state"
    and "ensure_safe_generation_exists state state'"
  shows "finalize_extends_repository state'"
proof -
  from assms(2) obtain snapshot repository_data expected new where
    in_flight: "in_flight state = Some (Write_index_gen snapshot
                                          (Ensure_safe_generation_exists
                                               repository_data
                                               expected
                                               new))"
    and store: "blob_store state' = blob_store state"
    and state': "state' = state\<lparr>
       in_flight := Some (Write_index_gen snapshot
                            (if expected = empty_repo_gen
                                \<or> blob_store state (Index_generation_blob expected) \<noteq> None
                             then Write_index_blob repository_data expected new
                             else Mark_repo_corrupted expected))
     \<rparr>"
    by (auto simp: ensure_safe_generation_exists_def blob_exists_def split: if_splits)
  from assms(1) in_flight
  have old: "protocol_extends_data
                 state
                 snapshot
                 (Ensure_safe_generation_exists repository_data expected new)"
    by (auto simp: finalize_extends_repository_def)
  have extends: "store_extends (blob_store state) (blob_store state')"
    using store by (simp add: store_extends_refl)
  have "protocol_extends_data
            state'
            snapshot
            (if expected = empty_repo_gen \<or> blob_store state (Index_generation_blob expected) \<noteq> None
             then Write_index_blob repository_data expected new
             else Mark_repo_corrupted expected)"
  proof (cases "expected = empty_repo_gen \<or> blob_store state (Index_generation_blob expected) \<noteq> None")
    case True
    from protocol_extends_data_move[OF old extends, of "Write_index_blob
                                                            repository_data
                                                            expected
                                                            new"]
    show ?thesis using True by simp
  next
    case False
    then show ?thesis by (simp add: protocol_extends_data_def)
  qed
  with state' show ?thesis by (simp add: finalize_extends_repository_def)
qed

lemma write_index_blob_preserves_finalize_extends_repository:
  assumes "finalize_extends_repository state"
    and "write_index_blob state state'"
  shows "finalize_extends_repository state'"
proof -
  from assms(2) obtain snapshot repository_data expected new response written_store where
    in_flight: "in_flight state = Some (Write_index_gen snapshot
                                          (Write_index_blob repository_data expected new))"
    and write_result: "(response, written_store) \<in> write_blob
                                                       True
                                                       (Index_generation_blob new)
                                                       (Repository_data_blob repository_data)
                                                       (blob_store state)"
    and state': "state' = state\<lparr>
      blob_store               := written_store,
      in_flight                := (case response of
                                     Write_succeeded \<Rightarrow>
                                       Some (Write_index_gen snapshot
                                               (Write_index_latest repository_data expected new))
                                   | Already_exists \<Rightarrow> None),
      index_blob_written_twice := (index_blob_written_twice state \<or> response = Already_exists),
      written_repository_data  := (case response of
                                    Write_succeeded \<Rightarrow>
                                      (written_repository_data state)(new \<mapsto> repository_data)
                                  | Already_exists \<Rightarrow> written_repository_data state)
    \<rparr>"
    by (auto simp: write_index_blob_def)
  have extends: "store_extends (blob_store state) (blob_store state')"
    using write_blob_store_extends[OF write_result] state' by simp
  from assms(1) in_flight
  have old: "protocol_extends_data state snapshot (Write_index_blob repository_data expected new)"
    by (auto simp: finalize_extends_repository_def)
  show ?thesis
    unfolding finalize_extends_repository_def
  proof (intro allI impI)
    fix operation
    assume "in_flight state' = Some operation"
    with state' have operation_is:
      "operation = Write_index_gen snapshot (Write_index_latest repository_data expected new)"
      by (auto split: write_response.splits)
    from protocol_extends_data_move[OF old extends, of "Write_index_latest
                                                            repository_data
                                                            expected
                                                            new"]
    show "finalize_data_extends state' operation"
      using operation_is by simp
  qed
qed

lemma write_index_latest_preserves_finalize_extends_repository:
  assumes "finalize_extends_repository state"
    and "write_index_latest state state'"
  shows "finalize_extends_repository state'"
proof -
  from assms(2) obtain snapshot repository_data expected new response written_store where
    in_flight: "in_flight state = Some (Write_index_gen snapshot
                                          (Write_index_latest repository_data expected new))"
    and write_result: "(response, written_store) \<in> write_blob
                                                       False
                                                       Index_latest_blob
                                                       (Index_latest_generation new)
                                                       (blob_store state)"
    and state': "state' = state\<lparr>
      blob_store := written_store,
      in_flight  := Some (Write_index_gen snapshot
                            (Set_safe_generation repository_data expected new))
    \<rparr>"
    by (auto simp: write_index_latest_def)
  have extends: "store_extends (blob_store state) (blob_store state')"
    using write_blob_store_extends[OF write_result] state' by simp
  from assms(1) in_flight
  have old: "protocol_extends_data state snapshot (Write_index_latest repository_data expected new)"
    by (auto simp: finalize_extends_repository_def)
  from protocol_extends_data_move[OF old extends, of "Set_safe_generation
                                                          repository_data
                                                          expected
                                                          new"]
  show ?thesis using state' by (auto simp: finalize_extends_repository_def)
qed

subsection \<open>Finalized snapshots stay in the repository\<close>

text \<open>
  Only two rules change the safe generation or the set of finalized snapshots: the last step of
  @{text writeIndexGen} and the corruption detector.
\<close>

lemma system_step_generation_finalized:
  assumes "system_step state state'"
    and "\<not> set_safe_generation state state'"
    and "\<not> mark_repo_corrupted state state'"
  shows "generation (repository_metadata state') = generation (repository_metadata state)"
    and "finalized state' = finalized state"
  using assms unfolding system_step_def
  by (auto simp: start_snapshot_def start_snapshot_shard_def read_shard_generation_def
      write_shard_generation_blob_def write_data_blob_def write_shard_snapshot_blob_def
      report_shard_generation_def start_finalize_snapshot_def get_repository_data_def
      write_metadata_blob_def start_write_index_gen_def set_pending_generation_def
      set_pending_generation_task_def ensure_safe_generation_exists_def write_index_blob_def
      write_index_latest_def restore_step_def start_restore_def read_snapshot_info_def
      read_global_metadata_def read_index_metadata_def start_restore_shards_def
      read_shard_snapshot_def read_data_blob_def delete_old_metadata_blob_def split: if_splits)

subsection \<open>The history of the root blobs\<close>

text \<open>
  A step that keeps the ghost history, the finalized snapshots and the root blobs it had, and does not
  lower the safe or the pending generation, preserves the clauses about the history. Most rules are of
  this kind.
\<close>

lemma finalization_history_frame:
  assumes "finalization_history state"
    and "written_repository_data state' = written_repository_data state"
    and "finalization_generations state' = finalization_generations state"
    and "finalized state' = finalized state"
    and "generation (repository_metadata state) \<le> generation (repository_metadata state')"
    and "pending_generation (repository_metadata state) \<le> pending_generation (repository_metadata state')"
    and "\<And>blob_generation repository_data.
           blob_store state' (Index_generation_blob blob_generation)
             = Some (Repository_data_blob repository_data)
           \<Longrightarrow> blob_store state (Index_generation_blob blob_generation)
                = Some (Repository_data_blob repository_data)"
  shows "finalization_history state'"
proof -
  from assms(1) have
    recorded: "finalizations_recorded state" and index: "index_blobs_recorded state"
    and bounded: "written_not_above_pending state" and keeps: "written_data_keeps_finalized state"
    by (simp_all add: finalization_history_def)
  have "finalizations_recorded state'"
    using recorded assms(3,4,5)
    unfolding finalizations_recorded_def by (metis order.trans)
  moreover have "index_blobs_recorded state'"
    using index assms(2,7) unfolding index_blobs_recorded_def by simp
  moreover have "written_not_above_pending state'"
    using bounded assms(2,6) unfolding written_not_above_pending_def written_generations_def
    by (metis order.trans)
  moreover have "written_data_keeps_finalized state'"
    using keeps assms(2,3) unfolding written_data_keeps_finalized_def written_generations_def
      snapshots_in_def by simp
  ultimately show ?thesis by (simp add: finalization_history_def)
qed

text \<open>
  A write whose target is not a root blob leaves every root blob as it was.
\<close>

lemma write_blob_root_blob:
  assumes "(response, repository_store') \<in> write_blob
                                               fail_if_already_exists
                                               blob_name
                                               content
                                               repository_store"
    and "\<forall>blob_generation. blob_name \<noteq> Index_generation_blob blob_generation"
    and "repository_store' (Index_generation_blob root_generation) = Some stored"
  shows "repository_store (Index_generation_blob root_generation) = Some stored"
proof -
  have "repository_store' (Index_generation_blob root_generation)
        = repository_store (Index_generation_blob root_generation)"
    by (rule write_blob_frame[OF assms(1)]) (use assms(2) in metis)
  with assms(3) show ?thesis by simp
qed

lemma start_snapshot_preserves_finalization_history:
  assumes "finalization_history state"
    and "start_snapshot state state'"
  shows "finalization_history state'"
  by (rule finalization_history_frame[OF assms(1)])
    (use assms(2) in \<open>auto simp: start_snapshot_def set_pending_generation_task_def
       dest: read_blob_store blob_exists_store write_blob_root_blob split: if_splits\<close>)

lemma start_snapshot_shard_preserves_finalization_history:
  assumes "finalization_history state"
    and "start_snapshot_shard state state'"
  shows "finalization_history state'"
  by (rule finalization_history_frame[OF assms(1)])
    (use assms(2) in \<open>auto simp: start_snapshot_shard_def set_pending_generation_task_def
       dest: read_blob_store blob_exists_store write_blob_root_blob split: if_splits\<close>)

lemma read_shard_generation_preserves_finalization_history:
  assumes "finalization_history state"
    and "read_shard_generation state state'"
  shows "finalization_history state'"
  by (rule finalization_history_frame[OF assms(1)])
    (use assms(2) in \<open>auto simp: read_shard_generation_def set_pending_generation_task_def
       dest: read_blob_store blob_exists_store write_blob_root_blob split: if_splits\<close>)

lemma write_shard_generation_blob_preserves_finalization_history:
  assumes "finalization_history state"
    and "write_shard_generation_blob state state'"
  shows "finalization_history state'"
  by (rule finalization_history_frame[OF assms(1)])
    (use assms(2) in \<open>auto simp: write_shard_generation_blob_def set_pending_generation_task_def
       dest: read_blob_store blob_exists_store write_blob_root_blob split: if_splits\<close>)

lemma write_data_blob_preserves_finalization_history:
  assumes "finalization_history state"
    and "write_data_blob state state'"
  shows "finalization_history state'"
  by (rule finalization_history_frame[OF assms(1)])
    (use assms(2) in \<open>auto simp: write_data_blob_def set_pending_generation_task_def
       dest: read_blob_store blob_exists_store write_blob_root_blob split: if_splits\<close>)

lemma write_shard_snapshot_blob_preserves_finalization_history:
  assumes "finalization_history state"
    and "write_shard_snapshot_blob state state'"
  shows "finalization_history state'"
  by (rule finalization_history_frame[OF assms(1)])
    (use assms(2) in \<open>auto simp: write_shard_snapshot_blob_def set_pending_generation_task_def
       dest: read_blob_store blob_exists_store write_blob_root_blob split: if_splits\<close>)

lemma report_shard_generation_preserves_finalization_history:
  assumes "finalization_history state"
    and "report_shard_generation state state'"
  shows "finalization_history state'"
  by (rule finalization_history_frame[OF assms(1)])
    (use assms(2) in \<open>auto simp: report_shard_generation_def set_pending_generation_task_def
       dest: read_blob_store blob_exists_store write_blob_root_blob split: if_splits\<close>)

lemma start_finalize_snapshot_preserves_finalization_history:
  assumes "finalization_history state"
    and "start_finalize_snapshot state state'"
  shows "finalization_history state'"
  by (rule finalization_history_frame[OF assms(1)])
    (use assms(2) in \<open>auto simp: start_finalize_snapshot_def set_pending_generation_task_def
       dest: read_blob_store blob_exists_store write_blob_root_blob split: if_splits\<close>)

lemma get_repository_data_preserves_finalization_history:
  assumes "finalization_history state"
    and "get_repository_data state state'"
  shows "finalization_history state'"
  by (rule finalization_history_frame[OF assms(1)])
    (use assms(2) in \<open>auto simp: get_repository_data_def set_pending_generation_task_def
       dest: read_blob_store blob_exists_store write_blob_root_blob split: if_splits\<close>)

text \<open>
  The finalize's metadata blobs are never root blobs.
\<close>

lemma write_metadata_blob_preserves_finalization_history:
  assumes "generation_invariant state"
    and "finalization_history state"
    and "write_metadata_blob state state'"
  shows "finalization_history state'"
proof -
  from assms(3) obtain snapshot generations expected existing metas outstanding blob_name response
      repository_store' where
    in_flight: "in_flight state = Some (Write_metadata_blobs
                                            snapshot
                                            generations
                                            expected
                                            existing
                                            metas
                                            outstanding)"
    and member: "blob_name \<in> outstanding"
    and written: "(response, repository_store') \<in>
        write_blob False blob_name (metadata_blob_content blob_name) (blob_store state)"
    and state': "state' = state\<lparr>
      blob_store       := repository_store',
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
  from generation_invariant_confined[OF assms(1) in_flight]
  have "outstanding \<subseteq> snapshot_metadata_blobs snapshot metas" by simp
  then have not_root: "\<forall>blob_generation. blob_name \<noteq> Index_generation_blob blob_generation"
    using snapshot_metadata_blobs_not_root member by blast
  show ?thesis
    by (rule finalization_history_frame[OF assms(2)])
      (use state' write_blob_root_blob[OF written not_root] in simp_all)
qed

lemma start_write_index_gen_preserves_finalization_history:
  assumes "finalization_history state"
    and "start_write_index_gen state state'"
  shows "finalization_history state'"
  by (rule finalization_history_frame[OF assms(1)])
    (use assms(2) in \<open>auto simp: start_write_index_gen_def set_pending_generation_task_def
       dest: read_blob_store blob_exists_store write_blob_root_blob split: if_splits\<close>)

lemma set_pending_generation_preserves_finalization_history:
  assumes "finalization_history state"
    and "set_pending_generation state state'"
  shows "finalization_history state'"
  by (rule finalization_history_frame[OF assms(1)])
    (use assms(2) in \<open>auto simp: set_pending_generation_def set_pending_generation_task_def
       dest: read_blob_store blob_exists_store write_blob_root_blob split: if_splits\<close>)

lemma ensure_safe_generation_exists_preserves_finalization_history:
  assumes "finalization_history state"
    and "ensure_safe_generation_exists state state'"
  shows "finalization_history state'"
  by (rule finalization_history_frame[OF assms(1)])
    (use assms(2) in \<open>auto simp: ensure_safe_generation_exists_def set_pending_generation_task_def
       dest: read_blob_store blob_exists_store write_blob_root_blob split: if_splits\<close>)

lemma write_index_latest_preserves_finalization_history:
  assumes "finalization_history state"
    and "write_index_latest state state'"
  shows "finalization_history state'"
  by (rule finalization_history_frame[OF assms(1)])
    (use assms(2) in \<open>auto simp: write_index_latest_def set_pending_generation_task_def
       dest: read_blob_store blob_exists_store write_blob_root_blob split: if_splits\<close>)

lemma delete_old_metadata_blob_preserves_finalization_history:
  assumes "finalization_history state"
    and "delete_old_metadata_blob state state'"
  shows "finalization_history state'"
  by (rule finalization_history_frame[OF assms(1)])
    (use assms(2) in \<open>auto simp: delete_old_metadata_blob_def set_pending_generation_task_def
       dest: delete_blobs_single split: if_splits\<close>)

lemma restore_step_preserves_finalization_history:
  assumes "finalization_history state"
    and "restore_step state state'"
  shows "finalization_history state'"
proof (rule finalization_history_frame[OF assms(1)])
  from restore_step_fields[OF assms(2)] show
    "written_repository_data state' = written_repository_data state"
    "finalization_generations state' = finalization_generations state"
    "finalized state' = finalized state"
    "generation (repository_metadata state) \<le> generation (repository_metadata state')"
    "pending_generation (repository_metadata state) \<le> pending_generation (repository_metadata state')"
    "\<And>blob_generation repository_data.
       blob_store state' (Index_generation_blob blob_generation)
         = Some (Repository_data_blob repository_data)
       \<Longrightarrow> blob_store state (Index_generation_blob blob_generation)
            = Some (Repository_data_blob repository_data)"
    by simp_all
qed

lemma mark_repo_corrupted_preserves_finalization_history:
  assumes "generation_invariant state"
    and "integrity_invariant state"
    and "mark_repo_corrupted state state'"
  shows "finalization_history state'"
  using mark_repo_corrupted_impossible[OF assms] by blast

text \<open>
  The data a finalize is writing holds every snapshot finalized so far. The expected generation is
  the safe generation, whose written data is the data of its root blob and, as the finalization
  generation of the snapshot is not above it, holds the snapshot. The data being written keeps the
  snapshots of the data at the expected generation.
\<close>

text \<open>
  The data a finalize is writing holds every finalized snapshot. The expected generation is the safe
  generation. The data written there is the data of its root blob, which holds the snapshot because
  the snapshot's finalization generation is not above the safe one, and the data being written keeps
  the snapshots of the data at the expected generation.
\<close>

lemma protocol_data_keeps_finalized:
  assumes "generation_invariant state"
    and "finalization_history state"
    and "finalize_extends_repository state"
    and "in_flight state = Some (Write_index_gen snapshot position)"
    and "operation_repository_data position = Some repository_data"
    and "finalization_generations state other = Some finalization_gen"
  shows "other \<in> snapshots repository_data"
proof -
  from assms(2) have
    recorded: "finalizations_recorded state" and index: "index_blobs_recorded state"
    and keeps: "written_data_keeps_finalized state"
    by (simp_all add: finalization_history_def)
  from generation_invariant_operation[OF assms(1,4)]
  have generation: "generation (repository_metadata state) = expected_generation position" by simp
  from recorded assms(6) generation
  have above: "empty_repo_gen < finalization_gen"
    and below: "finalization_gen \<le> expected_generation position"
    by (auto simp: finalizations_recorded_def)
  from assms(3,4,5) obtain existing where
    existing: "repository_data_at (blob_store state) (expected_generation position) = Some existing"
    and extends: "keeps_snapshots existing repository_data"
    by (auto simp: finalize_extends_repository_def protocol_extends_data_def)
  from above below existing
  have blob: "blob_store state (Index_generation_blob (expected_generation position))
              = Some (Repository_data_blob existing)"
    by (auto simp: repository_data_at_def split: option.splits blob_content.splits)
  from index blob have written: "written_repository_data state (expected_generation position)
                                  = Some existing"
    by (simp add: index_blobs_recorded_def)
  from written have "expected_generation position \<in> written_generations state"
    unfolding written_generations_def by (rule domI)
  from keeps[unfolded written_data_keeps_finalized_def, rule_format, OF assms(6) below this] written
  have "other \<in> snapshots existing"
    by (simp add: snapshots_in_def)
  with keeps_snapshots_snapshots[OF extends] show ?thesis by blast
qed

text \<open>
  The write of the root blob records its data at the claimed generation, which is the pending
  generation, and the data holds every finalized snapshot.
\<close>

lemma write_index_blob_preserves_finalization_history:
  assumes "generation_invariant state"
    and "finalization_history state"
    and "finalize_extends_repository state"
    and "write_index_blob state state'"
  shows "finalization_history state'"
proof -
  from assms(4) obtain snapshot repository_data expected new response written_store where
    in_flight: "in_flight state = Some (Write_index_gen snapshot
                                          (Write_index_blob repository_data expected new))"
    and write_result: "(response, written_store) \<in> write_blob
                                                       True
                                                       (Index_generation_blob new)
                                                       (Repository_data_blob repository_data)
                                                       (blob_store state)"
    and state': "state' = state\<lparr>
      blob_store               := written_store,
      in_flight                := (case response of
                                     Write_succeeded \<Rightarrow>
                                       Some (Write_index_gen snapshot
                                               (Write_index_latest repository_data expected new))
                                   | Already_exists \<Rightarrow> None),
      index_blob_written_twice := (index_blob_written_twice state \<or> response = Already_exists),
      written_repository_data  := (case response of
                                    Write_succeeded \<Rightarrow>
                                      (written_repository_data state)(new \<mapsto> repository_data)
                                  | Already_exists \<Rightarrow> written_repository_data state)
    \<rparr>"
    by (auto simp: write_index_blob_def)
  from assms(2) have
    recorded: "finalizations_recorded state" and index: "index_blobs_recorded state"
    and bounded: "written_not_above_pending state" and keeps: "written_data_keeps_finalized state"
    by (simp_all add: finalization_history_def)
  from generation_invariant_claim[OF assms(1) in_flight, of new]
  have pending: "pending_generation (repository_metadata state) = new" by simp
  have data_keeps: "\<And>other finalization_gen.
                     finalization_generations state other = Some finalization_gen
                     \<Longrightarrow> other \<in> snapshots repository_data"
    by (rule protocol_data_keeps_finalized[OF assms(1,2,3) in_flight _ ]) simp_all
  show ?thesis
  proof (cases response)
    case Already_exists
    show ?thesis
      by (rule finalization_history_frame[OF assms(2)])
        (use state' Already_exists write_result in
          \<open>auto simp: write_blob_def write_blob_effect_def write_blob_response_def
            split: if_splits\<close>)
  next
    case Write_succeeded
    with write_result have absent: "blob_store state (Index_generation_blob new) = None"
      by (auto simp: write_blob_def write_blob_response_def split: if_splits)
    from write_result absent have store: "written_store = (blob_store state)(Index_generation_blob new
                                            \<mapsto> Repository_data_blob repository_data)"
      by (simp add: write_blob_def write_blob_effect_def)
    have "finalizations_recorded state'"
      using recorded state' Write_succeeded by (simp add: finalizations_recorded_def)
    moreover have "index_blobs_recorded state'"
      using index state' Write_succeeded store
      by (auto simp: index_blobs_recorded_def split: if_splits)
    moreover have "written_not_above_pending state'"
      using bounded state' Write_succeeded pending
      by (auto simp: written_not_above_pending_def written_generations_def)
    moreover have "written_data_keeps_finalized state'"
      unfolding written_data_keeps_finalized_def
    proof (intro allI impI)
      fix other finalization_gen written_generation
      assume fin: "finalization_generations state' other = Some finalization_gen"
        and le: "finalization_gen \<le> written_generation"
        and member: "written_generation \<in> written_generations state'"
      from fin state' Write_succeeded
      have fin_old: "finalization_generations state other = Some finalization_gen" by simp
      show "other \<in> snapshots_in state' written_generation"
      proof (cases "written_generation = new")
        case True
        with state' Write_succeeded data_keeps[OF fin_old]
        show ?thesis
          by (simp add: snapshots_in_def)
      next
        case False
        with member state' Write_succeeded
        have old: "written_generation \<in> written_generations state"
          by (simp add: written_generations_def)
        from keeps fin_old le old
        have "other \<in> snapshots_in state written_generation"
          unfolding written_data_keeps_finalized_def by blast
        with False state' Write_succeeded show ?thesis
          by (simp add: snapshots_in_def)
      qed
    qed
    ultimately show ?thesis by (simp add: finalization_history_def)
  qed
qed

text \<open>
  The safe generation moves to the generation just written, which is the pending generation, so no
  generation written so far lies above it. The finalizing snapshot gets that generation as its
  finalization generation, and the data written there holds it. Every snapshot finalized before is
  in the data being written, which keeps the data at the old safe generation.
\<close>

lemma set_safe_generation_preserves_finalization_history:
  assumes "generation_invariant state"
    and "integrity_invariant state"
    and "finalization_history state"
    and "finalize_extends_repository state"
    and "set_safe_generation state state'"
  shows "finalization_history state'"
proof -
  from assms(5) obtain snapshot repository_data expected new succeeded metadata' cleanups where
    in_flight: "in_flight state = Some (Write_index_gen snapshot
                                          (Set_safe_generation repository_data expected new))"
    and task: "(succeeded, metadata')
               = set_safe_generation_task expected new (repository_metadata state)"
    and state': "state' = state\<lparr>
      repository_metadata      := metadata',
      in_flight                := None,
      snapshots_in_progress    := (if succeeded
                                   then complete_snapshot_task snapshot (snapshots_in_progress state)
                                   else snapshots_in_progress state),
      finalized                := (if succeeded then insert snapshot (finalized state)
                                   else finalized state),
      finalization_generations := (if succeeded
                                   then (finalization_generations state)(snapshot \<mapsto> new)
                                   else finalization_generations state),
      cleanup_in_flight        := cleanups
    \<rparr>"
    by (auto simp: set_safe_generation_def)
  from assms(3) have
    recorded: "finalizations_recorded state" and index: "index_blobs_recorded state"
    and bounded: "written_not_above_pending state" and keeps: "written_data_keeps_finalized state"
    by (simp_all add: finalization_history_def)
  show ?thesis
  proof (cases succeeded)
    case False
    with task have "metadata' = repository_metadata state"
      by (auto simp: set_safe_generation_task_def split: if_splits)
    with False state' show ?thesis
      by (intro finalization_history_frame[OF assms(3)]) simp_all
  next
    case True
    with task have unchanged: "generation (repository_metadata state) = expected"
      and metadata: "metadata' = \<lparr>generation = new, pending_generation = new\<rparr>"
      by (auto simp: set_safe_generation_task_def split: if_splits)
    from generation_invariant_claim[OF assms(1) in_flight, of new]
    have pending: "pending_generation (repository_metadata state) = new"
      and expected_below: "expected < new" by simp_all
    from assms(2) in_flight obtain data_written new_written where
      data: "operation_repository_data (Set_safe_generation repository_data expected new)
             = Some data_written"
      and claimed: "claimed_generation (Set_safe_generation repository_data expected new)
                    = Some new_written"
      and blob: "blob_store state (Index_generation_blob new_written)
                 = Some (Repository_data_blob data_written)"
      by (auto simp: integrity_invariant_def operation_integrity_def protocol_integrity_def)
    from data claimed have same: "data_written = repository_data" "new_written = new" by auto
    from index blob same have written: "written_repository_data state new = Some repository_data"
      by (simp add: index_blobs_recorded_def)
    from assms(4) in_flight data claimed have member: "snapshot \<in> snapshots repository_data"
      and not_empty: "empty_repo_gen < new"
      by (auto simp: finalize_extends_repository_def protocol_extends_data_def)
    have data_keeps: "\<And>other finalization_gen.
                       finalization_generations state other = Some finalization_gen
                       \<Longrightarrow> other \<in> snapshots repository_data"
      by (rule protocol_data_keeps_finalized[OF assms(1,3,4) in_flight _])
        (use data in simp_all)
    have "finalizations_recorded state'"
      using recorded state' True metadata unchanged expected_below not_empty
      unfolding finalizations_recorded_def by (auto split: if_splits) (meson less_imp_le order.trans)
    moreover have "index_blobs_recorded state'"
      using index state' True by (simp add: index_blobs_recorded_def)
    moreover have "written_not_above_pending state'"
      using bounded state' metadata pending by (simp add: written_not_above_pending_def
          written_generations_def)
    moreover have "written_data_keeps_finalized state'"
      unfolding written_data_keeps_finalized_def
    proof (intro allI impI)
      fix other finalization_gen written_generation
      assume fin: "finalization_generations state' other = Some finalization_gen"
        and le: "finalization_gen \<le> written_generation"
        and member_written: "written_generation \<in> written_generations state'"
      from member_written state' have old: "written_generation \<in> written_generations state"
        by (simp add: written_generations_def)
      with bounded pending have below: "written_generation \<le> new"
        by (simp add: written_not_above_pending_def)
      show "other \<in> snapshots_in state' written_generation"
      proof (cases "other = snapshot")
        case True
        with fin state' \<open>succeeded\<close> have "finalization_gen = new" by simp
        with le below have "written_generation = new" by simp
        with True state' written member show ?thesis by (simp add: snapshots_in_def)
      next
        case False
        with fin state' \<open>succeeded\<close>
        have fin_old: "finalization_generations state other = Some finalization_gen" by simp
        show ?thesis
        proof (cases "written_generation = new")
          case True
          with state' written data_keeps[OF fin_old]
          show ?thesis
            by (simp add: snapshots_in_def)
        next
          case False
          from keeps fin_old le old
          have "other \<in> snapshots_in state written_generation"
            unfolding written_data_keeps_finalized_def by blast
          with state' show ?thesis by (simp add: snapshots_in_def)
        qed
      qed
    qed
    ultimately show ?thesis by (simp add: finalization_history_def)
  qed
qed

text \<open>
  The clauses about the history of the root blobs are preserved by every step.
\<close>

theorem system_step_preserves_finalization_history:
  assumes "generation_invariant state"
    and "integrity_invariant state"
    and "finalize_extends_repository state"
    and "finalization_history state"
    and "system_step state state'"
  shows "finalization_history state'"
  using assms(5) unfolding system_step_def
proof (elim disjE)
  assume "start_snapshot state state'"
  then show ?thesis by (rule start_snapshot_preserves_finalization_history[OF assms(4)])
next
  assume "start_snapshot_shard state state'"
  then show ?thesis by (rule start_snapshot_shard_preserves_finalization_history[OF assms(4)])
next
  assume "read_shard_generation state state'"
  then show ?thesis by (rule read_shard_generation_preserves_finalization_history[OF assms(4)])
next
  assume "write_shard_generation_blob state state'"
  then show ?thesis
    by (rule write_shard_generation_blob_preserves_finalization_history[OF assms(4)])
next
  assume "write_data_blob state state'"
  then show ?thesis by (rule write_data_blob_preserves_finalization_history[OF assms(4)])
next
  assume "write_shard_snapshot_blob state state'"
  then show ?thesis
    by (rule write_shard_snapshot_blob_preserves_finalization_history[OF assms(4)])
next
  assume "report_shard_generation state state'"
  then show ?thesis by (rule report_shard_generation_preserves_finalization_history[OF assms(4)])
next
  assume "start_finalize_snapshot state state'"
  then show ?thesis by (rule start_finalize_snapshot_preserves_finalization_history[OF assms(4)])
next
  assume "get_repository_data state state'"
  then show ?thesis by (rule get_repository_data_preserves_finalization_history[OF assms(4)])
next
  assume "write_metadata_blob state state'"
  then show ?thesis
    by (rule write_metadata_blob_preserves_finalization_history[OF assms(1,4)])
next
  assume "start_write_index_gen state state'"
  then show ?thesis by (rule start_write_index_gen_preserves_finalization_history[OF assms(4)])
next
  assume "set_pending_generation state state'"
  then show ?thesis by (rule set_pending_generation_preserves_finalization_history[OF assms(4)])
next
  assume "ensure_safe_generation_exists state state'"
  then show ?thesis
    by (rule ensure_safe_generation_exists_preserves_finalization_history[OF assms(4)])
next
  assume "mark_repo_corrupted state state'"
  then show ?thesis
    by (rule mark_repo_corrupted_preserves_finalization_history[OF assms(1,2)])
next
  assume "write_index_blob state state'"
  then show ?thesis
    by (rule write_index_blob_preserves_finalization_history[OF assms(1,4,3)]) 
next
  assume "write_index_latest state state'"
  then show ?thesis by (rule write_index_latest_preserves_finalization_history[OF assms(4)])
next
  assume "set_safe_generation state state'"
  then show ?thesis
    by (rule set_safe_generation_preserves_finalization_history[OF assms(1,2,4,3)])
next
  assume "delete_old_metadata_blob state state'"
  then show ?thesis by (rule delete_old_metadata_blob_preserves_finalization_history[OF assms(4)])
next
  assume "restore_step state state'"
  then show ?thesis by (rule restore_step_preserves_finalization_history[OF assms(4)])
qed

text \<open>
  A finalized snapshot is in the data of the root blob of the safe generation. This is the weaker
  statement that the clause about the written generations implies: the safe generation is itself a
  written generation, not below the finalization generation. It is what makes a created snapshot
  restorable, because the safe generation is intact.
\<close>

lemma finalized_in_safe_data:
  assumes "integrity_invariant state"
    and "finalization_history state"
    and "snapshot \<in> finalized state"
  shows "\<exists>repository_data.
           repository_data_at (blob_store state) (generation (repository_metadata state))
             = Some repository_data
           \<and> snapshot \<in> snapshots repository_data"
proof -
  from assms(2) have
    recorded: "finalizations_recorded state" and index: "index_blobs_recorded state"
    and keeps: "written_data_keeps_finalized state"
    by (simp_all add: finalization_history_def)
  from recorded assms(3) obtain finalization_gen where
    fin: "finalization_generations state snapshot = Some finalization_gen"
    and above: "empty_repo_gen < finalization_gen"
    and below: "finalization_gen \<le> generation (repository_metadata state)"
    by (auto simp: finalizations_recorded_def)
  from assms(1) obtain repository_data where
    read: "repository_data_at (blob_store state) (generation (repository_metadata state))
           = Some repository_data"
    by (auto simp: integrity_invariant_def safe_generation_intact_def intact_def)
  from above below read have blob: "blob_store state
        (Index_generation_blob (generation (repository_metadata state)))
        = Some (Repository_data_blob repository_data)"
    by (auto simp: repository_data_at_def split: option.splits blob_content.splits)
  from index blob have written: "written_repository_data state (generation (repository_metadata state))
                                  = Some repository_data"
    by (simp add: index_blobs_recorded_def)
  from written have "generation (repository_metadata state) \<in> written_generations state"
    unfolding written_generations_def by (rule domI)
  from keeps[unfolded written_data_keeps_finalized_def, rule_format, OF fin below this] written
  have "snapshot \<in> snapshots repository_data" by (simp add: snapshots_in_def)
  with read show ?thesis by blast
qed

subsection \<open>A snapshot in progress is not in the repository data\<close>

text \<open>
  Only the start of a snapshot adds to the snapshots in progress, and only the last step of
  @{text writeIndexGen} changes the safe generation to data that holds the finalizing snapshot.
\<close>

lemma report_shard_success_task_domain:
  assumes "(succeeded, in_progress')
           = report_shard_success_task snapshot index shard reported in_progress"
    and "in_progress' other \<noteq> None"
  shows "in_progress other \<noteq> None"
  using assms
  by (auto simp: report_shard_success_task_def split: option.splits shard_snapshot_status.splits
      if_splits)

lemma system_step_in_progress_domain:
  assumes "system_step state state'"
    and "\<not> start_snapshot state state'"
    and "\<not> set_safe_generation state state'"
    and "snapshots_in_progress state' other \<noteq> None"
  shows "snapshots_in_progress state other \<noteq> None"
proof (cases "report_shard_generation state state'")
  case True
  then obtain snapshot index shard new succeeded where
    "(succeeded, snapshots_in_progress state')
     = report_shard_success_task
           snapshot
           index
           shard
           (Shard_generation new)
           (snapshots_in_progress state)"
    by (auto simp: report_shard_generation_def)
  from report_shard_success_task_domain[OF this assms(4)]
  show ?thesis .
next
  case False
  with assms(1,2,3) have "snapshots_in_progress state' = snapshots_in_progress state"
    unfolding system_step_def
    by (auto simp: start_snapshot_shard_def read_shard_generation_def
        write_shard_generation_blob_def write_data_blob_def write_shard_snapshot_blob_def
        start_finalize_snapshot_def get_repository_data_def
        write_metadata_blob_def start_write_index_gen_def set_pending_generation_def
        ensure_safe_generation_exists_def mark_repo_corrupted_def write_index_blob_def
        write_index_latest_def restore_step_def start_restore_def read_snapshot_info_def
        read_global_metadata_def read_index_metadata_def start_restore_shards_def
        read_shard_snapshot_def read_data_blob_def delete_old_metadata_blob_def split: if_splits)
  with assms(4) show ?thesis by simp
qed

lemma in_progress_not_in_repository_extends:
  assumes "in_progress_not_in_repository state"
    and "safe_generation_intact state"
    and "store_extends (blob_store state) (blob_store state')"
    and "generation (repository_metadata state') = generation (repository_metadata state)"
    and "\<And>snapshot. snapshots_in_progress state' snapshot \<noteq> None
            \<Longrightarrow> snapshots_in_progress state snapshot \<noteq> None"
  shows "in_progress_not_in_repository state'"
  unfolding in_progress_not_in_repository_def
proof (intro allI impI)
  fix snapshot repository_data
  assume progress: "snapshots_in_progress state' snapshot \<noteq> None"
    and read: "repository_data_at (blob_store state') (generation (repository_metadata state'))
               = Some repository_data"
  from assms(2) obtain old where
    old: "repository_data_at (blob_store state) (generation (repository_metadata state)) = Some old"
    by (auto simp: safe_generation_intact_def intact_def)
  from repository_data_at_extends[OF assms(3) old] read assms(4)
  have "repository_data = old" by simp
  with assms(1) old assms(5)[OF progress] show "snapshot \<notin> snapshots repository_data"
    by (auto simp: in_progress_not_in_repository_def)
qed

lemma start_snapshot_preserves_in_progress_not_in_repository:
  assumes "in_progress_not_in_repository state"
    and "start_snapshot state state'"
  shows "in_progress_not_in_repository state'"
proof -
  from assms(2) obtain snapshot shards repository_data in_progress' where
    empty: "\<forall>other. snapshots_in_progress state other = None"
    and read: "repository_data_at (blob_store state) (generation (repository_metadata state))
               = Some repository_data"
    and fresh: "snapshot \<notin> snapshots repository_data"
    and task: "(True, in_progress') = create_snapshot_task
                                          snapshot
                                          (initial_shard_statuses repository_data shards)
                                          (snapshots_in_progress state)"
    and state': "state' = state\<lparr>snapshots_in_progress := in_progress'\<rparr>"
    by (auto simp: start_snapshot_def)
  from task empty have in_progress': "\<And>other. in_progress' other \<noteq> None \<Longrightarrow> other = snapshot"
    by (auto simp: create_snapshot_task_def split: if_splits)
  show ?thesis
    unfolding in_progress_not_in_repository_def
  proof (intro allI impI)
    fix other data
    assume "snapshots_in_progress state' other \<noteq> None"
      and "repository_data_at (blob_store state') (generation (repository_metadata state'))
           = Some data"
    with state' in_progress' read fresh show "other \<notin> snapshots data" by auto
  qed
qed

lemma set_safe_generation_preserves_in_progress_not_in_repository:
  assumes "integrity_invariant state"
    and "in_progress_not_in_repository state"
    and "set_safe_generation state state'"
  shows "in_progress_not_in_repository state'"
proof -
  from assms(3) obtain snapshot repository_data expected new succeeded metadata' cleanups where
    in_flight: "in_flight state = Some (Write_index_gen snapshot
                                          (Set_safe_generation repository_data expected new))"
    and task: "(succeeded, metadata')
               = set_safe_generation_task expected new (repository_metadata state)"
    and state': "state' = state\<lparr>
      repository_metadata      := metadata',
      in_flight                := None,
      snapshots_in_progress    := (if succeeded
                                   then complete_snapshot_task snapshot (snapshots_in_progress state)
                                   else snapshots_in_progress state),
      finalized                := (if succeeded then insert snapshot (finalized state)
                                   else finalized state),
      finalization_generations := (if succeeded
                                then (finalization_generations state)(snapshot \<mapsto> new)
                                else finalization_generations state),
      cleanup_in_flight        := cleanups
    \<rparr>"
    by (auto simp: set_safe_generation_def)
  from assms(1) have single: "\<And>one other. snapshots_in_progress state one \<noteq> None
                                \<Longrightarrow> snapshots_in_progress state other \<noteq> None \<Longrightarrow> one = other"
    by (auto simp: integrity_invariant_def in_progress_integrity_def)
  from operation_integrity_in_progress[of state] assms(1) in_flight
  obtain statuses where "snapshots_in_progress state snapshot = Some statuses"
    by (auto simp: integrity_invariant_def operation_integrity_def finalize_integrity_def
        in_progress_matches_def dest: operation_integrity_in_progress)
  show ?thesis
  proof (cases succeeded)
    case False
    with task have "metadata' = repository_metadata state"
      by (auto simp: set_safe_generation_task_def split: if_splits)
    with False state' assms(2) show ?thesis by (simp add: in_progress_not_in_repository_def)
  next
    case True
    with state' have "snapshots_in_progress state' = (snapshots_in_progress state)(snapshot := None)"
      by (simp add: complete_snapshot_task_def)
    moreover have "\<And>other. other \<noteq> snapshot \<Longrightarrow> snapshots_in_progress state other = None"
    proof (rule ccontr)
      fix other
      assume "other \<noteq> snapshot" and "snapshots_in_progress state other \<noteq> None"
      with single \<open>snapshots_in_progress state snapshot = Some statuses\<close>
      show False by auto
    qed
    ultimately have "\<And>other. snapshots_in_progress state' other = None" by auto
    then show ?thesis by (simp add: in_progress_not_in_repository_def)
  qed
qed

lemma delete_old_metadata_blob_preserves_in_progress_not_in_repository:
  assumes "protection_invariant state"
    and "in_progress_not_in_repository state"
    and "delete_old_metadata_blob state state'"
  shows "in_progress_not_in_repository state'"
proof -
  note frame = delete_old_metadata_blob_frame[OF assms(1,3)]
  from assms(2) show ?thesis
    unfolding in_progress_not_in_repository_def
    using frame by (auto simp: repository_data_at_def split: if_splits)
qed

lemma system_step_preserves_in_progress_not_in_repository:
  assumes "generation_invariant state"
    and "integrity_invariant state"
    and "protection_invariant state"
    and "in_progress_not_in_repository state"
    and "system_step state state'"
    and "\<not> blob_overwritten state'"
  shows "in_progress_not_in_repository state'"
proof (cases "delete_old_metadata_blob state state'")
  case True
  with assms(3,4) show ?thesis
    by (rule delete_old_metadata_blob_preserves_in_progress_not_in_repository)
next
  case not_delete: False
  show ?thesis
  proof (cases "start_snapshot state state'")
    case True
    with assms(4) show ?thesis by (rule start_snapshot_preserves_in_progress_not_in_repository)
  next
    case False
    note not_start = False
    show ?thesis
    proof (cases "set_safe_generation state state'")
      case True
      with assms(2,4) show ?thesis
        by (rule set_safe_generation_preserves_in_progress_not_in_repository)
    next
      case False
      note not_set = False
      show ?thesis
      proof (cases "mark_repo_corrupted state state'")
        case True
        with assms(1,2) show ?thesis using mark_repo_corrupted_impossible by blast
      next
        case False
        from assms(2) have "safe_generation_intact state" by (simp add: integrity_invariant_def)
        from in_progress_not_in_repository_extends[OF assms(4) this
            system_step_store_extends[OF assms(5,6) not_delete]
            system_step_generation_finalized(1)[OF assms(5) not_set False]]
          system_step_in_progress_domain[OF assms(5) not_start not_set]
        show ?thesis by blast
      qed
    qed
  qed
qed

text \<open>
  The cleanup's delete keeps the root blob of the safe generation, which is the generation the
  finalize in flight builds on, so the data it was built on is still read there.
\<close>

lemma delete_old_metadata_blob_preserves_finalize_extends_repository:
  assumes "generation_invariant state"
    and "protection_invariant state"
    and "finalize_extends_repository state"
    and "delete_old_metadata_blob state state'"
  shows "finalize_extends_repository state'"
proof -
  note frame = delete_old_metadata_blob_frame[OF assms(2,4)]
  show ?thesis
    unfolding finalize_extends_repository_def
  proof (intro allI impI)
    fix operation
    assume "in_flight state' = Some operation"
    with frame(4) have operation: "in_flight state = Some operation" by simp
    from assms(3) operation have old: "finalize_data_extends state operation"
      by (simp add: finalize_extends_repository_def)
    from generation_invariant_operation[OF assms(1) operation]
    have generation: "generation (repository_metadata state) = finalize_expected_generation operation"
      by simp
    show "finalize_data_extends state' operation"
    proof (cases operation)
      case (Write_index_gen snapshot protocol)
      with old generation frame(1,8) show ?thesis
        by (auto simp: protocol_extends_data_def repository_data_at_def split: if_splits)
    qed simp_all
  qed
qed

lemma system_step_preserves_finalize_extends_repository:
  assumes "generation_invariant state"
    and "integrity_invariant state"
    and "finalize_extends_repository state"
    and "in_progress_not_in_repository state"
    and "system_step state state'"
    and "\<not> blob_overwritten state'"
    and "protection_invariant state"
  shows "finalize_extends_repository state'"
proof (cases "delete_old_metadata_blob state state'")
  case True
  with assms(1,7,3) show ?thesis
    by (rule delete_old_metadata_blob_preserves_finalize_extends_repository)
next
  case not_delete: False
  note extends = system_step_store_extends[OF assms(5,6) not_delete]
  from assms(5) show ?thesis
    unfolding system_step_def
  proof (elim disjE)
    assume "start_snapshot state state'"
    then have "in_flight state' = in_flight state" by (auto simp: start_snapshot_def)
    then show ?thesis by (rule finalize_extends_repository_extends[OF assms(3) extends])
  next
    assume "start_snapshot_shard state state'"
    then have "in_flight state' = in_flight state" by (auto simp: start_snapshot_shard_def)
    then show ?thesis by (rule finalize_extends_repository_extends[OF assms(3) extends])
  next
    assume "read_shard_generation state state'"
    then have "in_flight state' = in_flight state" by (auto simp: read_shard_generation_def)
    then show ?thesis by (rule finalize_extends_repository_extends[OF assms(3) extends])
  next
    assume "write_shard_generation_blob state state'"
    then have "in_flight state' = in_flight state" by (auto simp: write_shard_generation_blob_def)
    then show ?thesis by (rule finalize_extends_repository_extends[OF assms(3) extends])
  next
    assume "write_data_blob state state'"
    then have "in_flight state' = in_flight state" by (auto simp: write_data_blob_def)
    then show ?thesis by (rule finalize_extends_repository_extends[OF assms(3) extends])
  next
    assume "write_shard_snapshot_blob state state'"
    then have "in_flight state' = in_flight state" by (auto simp: write_shard_snapshot_blob_def)
    then show ?thesis by (rule finalize_extends_repository_extends[OF assms(3) extends])
  next
    assume "report_shard_generation state state'"
    then have "in_flight state' = in_flight state" by (auto simp: report_shard_generation_def)
    then show ?thesis by (rule finalize_extends_repository_extends[OF assms(3) extends])
  next
    assume "start_finalize_snapshot state state'"
    then show ?thesis by (rule start_finalize_snapshot_preserves_finalize_extends_repository)
  next
    assume "get_repository_data state state'"
    then show ?thesis by (rule get_repository_data_preserves_finalize_extends_repository)
  next
    assume "write_metadata_blob state state'"
    then show ?thesis by (rule write_metadata_blob_preserves_finalize_extends_repository)
  next
    assume "start_write_index_gen state state'"
    then show ?thesis
      by (rule start_write_index_gen_preserves_finalize_extends_repository[OF assms(1,2,4)])
  next
    assume "set_pending_generation state state'"
    then show ?thesis
      by (rule set_pending_generation_preserves_finalize_extends_repository[OF assms(1,3)])
  next
    assume "ensure_safe_generation_exists state state'"
    then show ?thesis
      by (rule ensure_safe_generation_exists_preserves_finalize_extends_repository[OF assms(3)])
  next
    assume "mark_repo_corrupted state state'"
    then show ?thesis by (rule mark_repo_corrupted_preserves_finalize_extends_repository)
  next
    assume "write_index_blob state state'"
    then show ?thesis
      by (rule write_index_blob_preserves_finalize_extends_repository[OF assms(3)])
  next
    assume "write_index_latest state state'"
    then show ?thesis
      by (rule write_index_latest_preserves_finalize_extends_repository[OF assms(3)])
  next
    assume "set_safe_generation state state'"
    then show ?thesis by (rule set_safe_generation_preserves_finalize_extends_repository)
  next
    assume "delete_old_metadata_blob state state'"
    with not_delete show ?thesis by simp
  next
    assume "restore_step state state'"
    then have "in_flight state' = in_flight state" by (rule restore_step_fields)
    then show ?thesis by (rule finalize_extends_repository_extends[OF assms(3) extends])
  qed
qed

subsection \<open>A later snapshot leaves the earlier ones restorable\<close>

text \<open>
  A snapshot that is finalized is restorable at the safe generation (it is in the data of that
  generation, which is intact). The data a later finalize is writing keeps that snapshot, so the
  snapshot is restorable in the data being written, against the blobs that are present now.
\<close>

lemma finalize_data_keeps_finalized_restorable:
  assumes "generation_invariant state"
    and "integrity_invariant state"
    and "finalization_history state"
    and "finalize_extends_repository state"
    and "in_flight state = Some (Write_index_gen snapshot position)"
    and "operation_repository_data position = Some repository_data"
    and "other \<in> finalized state"
  shows "restorable_data (blob_store state) repository_data other"
proof -
  from generation_invariant_operation[OF assms(1) assms(5)]
  have generation: "generation (repository_metadata state) = expected_generation position" by simp
  from assms(4,5,6) obtain existing where
    existing: "repository_data_at (blob_store state) (expected_generation position) = Some existing"
    and keeps: "keeps_snapshots existing repository_data"
    by (auto simp: finalize_extends_repository_def protocol_extends_data_def)
  from finalized_in_safe_data[OF assms(2,3,7)] obtain old where
    old: "repository_data_at (blob_store state) (generation (repository_metadata state)) = Some old"
    and member: "other \<in> snapshots old"
    by blast
  from old generation existing have "old = existing" by simp
  from assms(2) have "intact (blob_store state) (generation (repository_metadata state))"
    and "blobs_typed state"
    by (simp_all add: integrity_invariant_def safe_generation_intact_def)
  from intact_restorable[OF this(1) old member] this(2)
  have "restorable (blob_store state) (generation (repository_metadata state)) other"
    by (simp add: blobs_typed_def)
  with old \<open>old = existing\<close> have "restorable_data (blob_store state) existing other"
    by (auto simp: restorable_def)
  from restorable_data_keeps_snapshots[OF this keeps]
  show ?thesis .
qed

text \<open>
  When the safe generation moves to the data of a later snapshot, every snapshot finalized before
  it, and the later snapshot, are restorable at the new safe generation.
\<close>

lemma set_safe_generation_keeps_finalized_restorable:
  assumes "generation_invariant state"
    and "integrity_invariant state"
    and "finalization_history state"
    and "finalize_extends_repository state"
    and "set_safe_generation state state'"
    and "other \<in> finalized state'"
  shows "restorable (blob_store state') (generation (repository_metadata state')) other"
proof -
  from set_safe_generation_preserves_integrity_invariant[OF assms(1,2,5)]
  have integrity': "integrity_invariant state'" .
  from set_safe_generation_preserves_finalization_history[OF assms(1,2,3,4,5)]
  have history': "finalization_history state'" .
  from finalized_in_safe_data[OF integrity' history' assms(6)]
  obtain data where
    read: "repository_data_at (blob_store state') (generation (repository_metadata state')) = Some data"
    and member: "other \<in> snapshots data"
    by blast
  from integrity' have "intact (blob_store state') (generation (repository_metadata state'))"
    and "blobs_typed state'"
    by (simp_all add: integrity_invariant_def safe_generation_intact_def)
  from intact_restorable[OF this(1) read member] this(2)
  show ?thesis
    by (simp add: blobs_typed_def)
qed

end
