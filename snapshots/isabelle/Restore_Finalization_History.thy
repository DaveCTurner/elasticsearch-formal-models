theory Restore_Finalization_History
  imports Restore_Finalize_Extends
begin

section \<open>The history of the root blobs\<close>

text \<open>
  A finalized snapshot is in the data of every generation written from its finalization generation
  on. This is the clause @{const finalization_history}, its preservation by every step, and the
  consequence that a finalized snapshot is in the data of the safe generation.
\<close>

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
proof -
  from assms(2) have store: "blob_store state' = blob_store state"
    by (auto simp: get_repository_data_def dest: read_blob_store split: if_splits)
  show ?thesis
    by (rule finalization_history_frame[OF assms(1)])
      (use assms(2) store in \<open>auto simp: get_repository_data_def\<close>)
qed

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

end
