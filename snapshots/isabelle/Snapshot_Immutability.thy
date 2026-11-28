theory Snapshot_Immutability
  imports Snapshots.Shard_Generation_Steps
begin

section \<open>Snapshot immutability\<close>

text \<open>
  Once a snapshot is finalized, what it references never changes: the shards it records and the
  references of those shards are the same in the data of every generation written from its
  finalization on, and the blobs it names, which a restore reads, keep their content over a run.
  Restoring twice therefore reads the same blobs.

  The first statement is a clause of the invariant over the history of the root blobs, derived
  step by step from @{const keeps_snapshots}: the data a finalize writes keeps every snapshot of
  the data at the expected generation unchanged. The second is a statement about two states of a
  run, derived from the fact that no step changes a blob a restore reads once it is present
  (@{text blobs_never_overwritten}, and the cleanup removing none of them).
\<close>

subsection \<open>Definitions\<close>

text \<open>
  A snapshot is unchanged between two data: it records the same shards and its shards have the
  same references.
\<close>

definition snapshot_unchanged ::
  "repository_data \<Rightarrow> repository_data \<Rightarrow> snapshot_id \<Rightarrow> bool"
  where "snapshot_unchanged earlier later snapshot =
    (snapshot_shards later snapshot = snapshot_shards earlier snapshot
     \<and> snapshot_references later snapshot = snapshot_references earlier snapshot)"

text \<open>
  The data that a root blob written at a later generation holds keeps a snapshot unchanged, if it
  keeps the snapshots of the data it builds on. This is the step the clause below is built from.
\<close>

lemma keeps_snapshots_unchanged:
  assumes "keeps_snapshots earlier later"
    and "snapshot \<in> snapshots earlier"
  shows "snapshot_unchanged earlier later snapshot"
  using assms by (auto simp: keeps_snapshots_def snapshot_unchanged_def)

lemma snapshot_unchanged_trans:
  assumes "snapshot_unchanged first second snapshot"
    and "snapshot_unchanged second third snapshot"
  shows "snapshot_unchanged first third snapshot"
  using assms by (simp add: snapshot_unchanged_def)

text \<open>
  The blobs a snapshot names, which a restore of it reads: its root and index metadata blobs, its
  shard-level @{text "snap-"} blobs and the data blobs those list (@{const snapshot_blobs}). They
  are all of kinds a restore reads, and they are present when the snapshot is restorable.
\<close>

lemma snapshot_blobs_present:
  assumes "restorable_data repository_store repository_data snapshot"
  shows "snapshot_blobs repository_store repository_data snapshot \<subseteq> present_blobs repository_store"
    and "\<forall>blob_name \<in> snapshot_blobs repository_store repository_data snapshot.
           restore_read_blob blob_name"
proof -
  from assms have references: "snapshot_references repository_data snapshot \<subseteq> present_blobs repository_store"
    and shards: "\<And>index shard. (index, shard) \<in> snapshot_shards repository_data snapshot
                   \<Longrightarrow> shard_snapshot_blob_ok repository_store index shard snapshot"
    by (auto simp: restorable_data_def)
  have read: "\<And>root. root \<in> snapshot_references repository_data snapshot \<Longrightarrow> restore_read_blob root"
    by (auto simp: snapshot_references_def)
  have children: "\<And>root. root \<in> snapshot_references repository_data snapshot
                    \<Longrightarrow> blob_children repository_store root \<subseteq> present_blobs repository_store
                      \<and> (\<forall>child \<in> blob_children repository_store root. restore_read_blob child)"
  proof -
    fix root
    assume root: "root \<in> snapshot_references repository_data snapshot"
    show "blob_children repository_store root \<subseteq> present_blobs repository_store
          \<and> (\<forall>child \<in> blob_children repository_store root. restore_read_blob child)"
    proof (cases root)
      case (Shard_snapshot_blob index shard named)
      with root have named: "named = snapshot"
        and recorded: "(index, shard) \<in> snapshot_shards repository_data snapshot"
        by (auto simp: snapshot_references_def)
      from shard_snapshot_blob_ok_closure[OF shards[OF recorded]] named Shard_snapshot_blob
      have "blob_children repository_store root \<subseteq> present_blobs repository_store" by auto
      moreover have "\<forall>child \<in> blob_children repository_store root. restore_read_blob child"
        using blob_children_data_blob by fastforce
      ultimately show ?thesis by blast
    qed (use root in \<open>auto simp: blob_children_def snapshot_references_def\<close>)
  qed
  show "snapshot_blobs repository_store repository_data snapshot \<subseteq> present_blobs repository_store"
    using references children
    by (auto simp: snapshot_blobs_def blob_closure_def)
  show "\<forall>blob_name \<in> snapshot_blobs repository_store repository_data snapshot.
          restore_read_blob blob_name"
    using read children
    by (auto simp: snapshot_blobs_def blob_closure_def)
qed

subsection \<open>The clause\<close>

text \<open>
  A finalized snapshot has the data its root blob was first written with, at its finalization
  generation, and in the data of every generation written from then on it records the same shards
  with the same references. The clause is stated over the ghost history of the root blobs, so it
  covers the generations whose root blob the cleanup has deleted and the pending generation.
\<close>

definition finalized_snapshots_immutable :: "system_state \<Rightarrow> bool"
  where "finalized_snapshots_immutable state =
    (\<forall>snapshot finalization_gen.
       finalization_generations state snapshot = Some finalization_gen
       \<longrightarrow> (\<exists>finalization_data.
              written_repository_data state finalization_gen = Some finalization_data
              \<and> (\<forall>root_generation repository_data.
                    finalization_gen \<le> root_generation
                    \<longrightarrow> written_repository_data state root_generation = Some repository_data
                    \<longrightarrow> snapshot_unchanged finalization_data repository_data snapshot)))"

lemma finalized_snapshots_immutable_initial:
  "initial_state state \<Longrightarrow> finalized_snapshots_immutable state"
  by (simp add: initial_state_def finalized_snapshots_immutable_def)

subsection \<open>Preservation by the rules\<close>

text \<open>
  The clause reads only the history of the root blobs and the finalization generations, which every
  rule but the write of a root blob and the end of the root-blob protocol leaves alone.
\<close>

lemma finalized_snapshots_immutable_frame:
  assumes "finalized_snapshots_immutable state"
    and "written_repository_data state' = written_repository_data state"
    and "finalization_generations state' = finalization_generations state"
  shows "finalized_snapshots_immutable state'"
  using assms by (simp add: finalized_snapshots_immutable_def)

lemma start_snapshot_preserves_finalized_snapshots_immutable:
  assumes "finalized_snapshots_immutable state"
    and "start_snapshot state state'"
  shows "finalized_snapshots_immutable state'"
  by (rule finalized_snapshots_immutable_frame[OF assms(1)])
    (use assms(2) in \<open>auto simp: start_snapshot_def\<close>)

lemma start_snapshot_shard_preserves_finalized_snapshots_immutable:
  assumes "finalized_snapshots_immutable state"
    and "start_snapshot_shard state state'"
  shows "finalized_snapshots_immutable state'"
  by (rule finalized_snapshots_immutable_frame[OF assms(1)])
    (use assms(2) in \<open>auto simp: start_snapshot_shard_def\<close>)

lemma read_shard_generation_preserves_finalized_snapshots_immutable:
  assumes "finalized_snapshots_immutable state"
    and "read_shard_generation state state'"
  shows "finalized_snapshots_immutable state'"
  by (rule finalized_snapshots_immutable_frame[OF assms(1)])
    (use assms(2) in \<open>auto simp: read_shard_generation_def dest: read_blob_store\<close>)

lemma write_shard_generation_blob_preserves_finalized_snapshots_immutable:
  assumes "finalized_snapshots_immutable state"
    and "write_shard_generation_blob state state'"
  shows "finalized_snapshots_immutable state'"
  by (rule finalized_snapshots_immutable_frame[OF assms(1)])
    (use assms(2) in \<open>auto simp: write_shard_generation_blob_def\<close>)

lemma write_data_blob_preserves_finalized_snapshots_immutable:
  assumes "finalized_snapshots_immutable state"
    and "write_data_blob state state'"
  shows "finalized_snapshots_immutable state'"
  by (rule finalized_snapshots_immutable_frame[OF assms(1)])
    (use assms(2) in \<open>auto simp: write_data_blob_def\<close>)

lemma write_shard_snapshot_blob_preserves_finalized_snapshots_immutable:
  assumes "finalized_snapshots_immutable state"
    and "write_shard_snapshot_blob state state'"
  shows "finalized_snapshots_immutable state'"
  by (rule finalized_snapshots_immutable_frame[OF assms(1)])
    (use assms(2) in \<open>auto simp: write_shard_snapshot_blob_def\<close>)

lemma report_shard_generation_preserves_finalized_snapshots_immutable:
  assumes "finalized_snapshots_immutable state"
    and "report_shard_generation state state'"
  shows "finalized_snapshots_immutable state'"
  by (rule finalized_snapshots_immutable_frame[OF assms(1)])
    (use assms(2) in \<open>auto simp: report_shard_generation_def\<close>)

lemma start_finalize_snapshot_preserves_finalized_snapshots_immutable:
  assumes "finalized_snapshots_immutable state"
    and "start_finalize_snapshot state state'"
  shows "finalized_snapshots_immutable state'"
  by (rule finalized_snapshots_immutable_frame[OF assms(1)])
    (use assms(2) in \<open>auto simp: start_finalize_snapshot_def\<close>)

lemma get_repository_data_preserves_finalized_snapshots_immutable:
  assumes "finalized_snapshots_immutable state"
    and "get_repository_data state state'"
  shows "finalized_snapshots_immutable state'"
  by (rule finalized_snapshots_immutable_frame[OF assms(1)])
    (use assms(2) in \<open>auto simp: get_repository_data_def dest: read_blob_store split: if_splits\<close>)

lemma write_metadata_blob_preserves_finalized_snapshots_immutable:
  assumes "finalized_snapshots_immutable state"
    and "write_metadata_blob state state'"
  shows "finalized_snapshots_immutable state'"
  by (rule finalized_snapshots_immutable_frame[OF assms(1)])
    (use assms(2) in \<open>auto simp: write_metadata_blob_def\<close>)

lemma start_write_index_gen_preserves_finalized_snapshots_immutable:
  assumes "finalized_snapshots_immutable state"
    and "start_write_index_gen state state'"
  shows "finalized_snapshots_immutable state'"
  by (rule finalized_snapshots_immutable_frame[OF assms(1)])
    (use assms(2) in \<open>auto simp: start_write_index_gen_def\<close>)

lemma set_pending_generation_preserves_finalized_snapshots_immutable:
  assumes "finalized_snapshots_immutable state"
    and "set_pending_generation state state'"
  shows "finalized_snapshots_immutable state'"
  by (rule finalized_snapshots_immutable_frame[OF assms(1)])
    (use assms(2) in \<open>auto simp: set_pending_generation_def\<close>)

lemma ensure_safe_generation_exists_preserves_finalized_snapshots_immutable:
  assumes "finalized_snapshots_immutable state"
    and "ensure_safe_generation_exists state state'"
  shows "finalized_snapshots_immutable state'"
  by (rule finalized_snapshots_immutable_frame[OF assms(1)])
    (use assms(2) in \<open>auto simp: ensure_safe_generation_exists_def dest: blob_exists_store split: if_splits\<close>)

lemma write_index_latest_preserves_finalized_snapshots_immutable:
  assumes "finalized_snapshots_immutable state"
    and "write_index_latest state state'"
  shows "finalized_snapshots_immutable state'"
  by (rule finalized_snapshots_immutable_frame[OF assms(1)])
    (use assms(2) in \<open>auto simp: write_index_latest_def\<close>)

lemma delete_old_metadata_blob_preserves_finalized_snapshots_immutable:
  assumes "finalized_snapshots_immutable state"
    and "delete_old_metadata_blob state state'"
  shows "finalized_snapshots_immutable state'"
  by (rule finalized_snapshots_immutable_frame[OF assms(1)])
    (use assms(2) in \<open>auto simp: delete_old_metadata_blob_def\<close>)

lemma restore_step_preserves_finalized_snapshots_immutable:
  assumes "finalized_snapshots_immutable state"
    and "restore_step state state'"
  shows "finalized_snapshots_immutable state'"
  by (rule finalized_snapshots_immutable_frame[OF assms(1)])
    (simp_all add: restore_step_fields[OF assms(2)])

lemma mark_repo_corrupted_preserves_finalized_snapshots_immutable:
  assumes "base_invariant state"
    and "mark_repo_corrupted state state'"
  shows "finalized_snapshots_immutable state'"
proof -
  from assms(1) obtain generation_inv: "generation_invariant state"
    and integrity: "integrity_invariant state"
    by (rule base_invariantE)
  from mark_repo_corrupted_impossible[OF generation_inv integrity assms(2)]
  show ?thesis by blast
qed

text \<open>
  The write of a root blob adds the data of the finalize in flight to the history. That data keeps
  every snapshot of the data at the expected generation, which is the safe generation, unchanged,
  and every finalized snapshot is in that data, so it is unchanged between its finalization data
  and the new data.
\<close>

lemma write_index_blob_preserves_finalized_snapshots_immutable:
  assumes "base_invariant state"
    and "finalized_snapshots_immutable state"
    and "write_index_blob state state'"
  shows "finalized_snapshots_immutable state'"
proof -
  from assms(1) obtain generation_inv: "generation_invariant state"
    and restore: "restore_invariant state"
    by (rule base_invariantE)
  from restore have recorded: "finalizations_recorded state"
    and index: "index_blobs_recorded state"
    and keeps_finalized: "written_data_keeps_finalized state"
    and extends: "finalize_extends_repository state"
    by (simp_all add: restore_invariant_def finalization_history_def)
  from assms(3) obtain snapshot repository_data expected new response repository_store' where
    in_flight: "in_flight state = Some (Write_index_gen snapshot
                                          (Write_index_blob repository_data expected new))"
    and state': "state' = state\<lparr>
      blob_store               := repository_store',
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
  show ?thesis
  proof (cases response)
    case Already_exists
    show ?thesis
      by (rule finalized_snapshots_immutable_frame[OF assms(2)]) (simp_all add: state' Already_exists)
  next
    case Write_succeeded
    from generation_invariant_operation[OF generation_inv in_flight]
    have safe: "generation (repository_metadata state) = expected" by simp
    from generation_invariant_claim[OF generation_inv in_flight, of new]
    have below: "expected < new" by simp
    from extends in_flight obtain existing where
      read: "repository_data_at (blob_store state) expected = Some existing"
      and keeps: "keeps_snapshots existing repository_data"
      by (auto simp: finalize_extends_repository_def protocol_extends_data_def)
    show ?thesis
      unfolding finalized_snapshots_immutable_def
    proof (intro allI impI)
      fix other finalization_gen
      assume "finalization_generations state' other = Some finalization_gen"
      then have fin: "finalization_generations state other = Some finalization_gen"
        by (simp add: state')
      from assms(2) fin have
        "\<exists>finalization_data.
           written_repository_data state finalization_gen = Some finalization_data
           \<and> (\<forall>root_generation data. finalization_gen \<le> root_generation
                \<longrightarrow> written_repository_data state root_generation = Some data
                \<longrightarrow> snapshot_unchanged finalization_data data other)"
        unfolding finalized_snapshots_immutable_def by blast
      then obtain finalization_data where
        written: "written_repository_data state finalization_gen = Some finalization_data"
        and stable: "\<forall>root_generation data. finalization_gen \<le> root_generation
                       \<longrightarrow> written_repository_data state root_generation = Some data
                       \<longrightarrow> snapshot_unchanged finalization_data data other"
        by blast
      from recorded fin have bounds: "empty_repo_gen < finalization_gen"
        "finalization_gen \<le> generation (repository_metadata state)"
        by (auto simp: finalizations_recorded_def)
      with safe below have not_new: "finalization_gen \<noteq> new" by simp
      from bounds safe have expected_not_empty: "expected \<noteq> empty_repo_gen" by simp
      from read expected_not_empty obtain stored where
        "blob_store state (Index_generation_blob expected) = Some (Repository_data_blob stored)"
        "stored = existing"
        by (auto simp: repository_data_at_def split: option.splits blob_content.splits)
      with index have written_expected: "written_repository_data state expected = Some existing"
        by (auto simp: index_blobs_recorded_def)
      from bounds safe have "finalization_gen \<le> expected" by simp
      from keeps_finalized fin this have "other \<in> snapshots_in state expected"
        using written_expected
        by (auto simp: written_data_keeps_finalized_def written_generations_def)
      with written_expected have member: "other \<in> snapshots existing"
        by (simp add: snapshots_in_def)
      from stable \<open>finalization_gen \<le> expected\<close> written_expected
      have earlier: "snapshot_unchanged finalization_data existing other" by blast
      have to_new: "snapshot_unchanged finalization_data repository_data other"
        by (rule snapshot_unchanged_trans[OF earlier keeps_snapshots_unchanged[OF keeps member]])
      show "\<exists>data. written_repository_data state' finalization_gen = Some data
                   \<and> (\<forall>root_generation repository_data'.
                         finalization_gen \<le> root_generation
                         \<longrightarrow> written_repository_data state' root_generation = Some repository_data'
                         \<longrightarrow> snapshot_unchanged data repository_data' other)"
      proof (intro exI conjI allI impI)
        from written not_new Write_succeeded state'
        show
          "written_repository_data state' finalization_gen = Some finalization_data" by simp
      next
        fix root_generation repository_data'
        assume "finalization_gen \<le> root_generation"
          and "written_repository_data state' root_generation = Some repository_data'"
        with Write_succeeded state' have
          "((written_repository_data state)(new \<mapsto> repository_data)) root_generation
           = Some repository_data'" by simp
        then show "snapshot_unchanged finalization_data repository_data' other"
          using stable \<open>finalization_gen \<le> root_generation\<close> to_new
          by (cases "root_generation = new") auto
      qed
    qed
  qed
qed

text \<open>
  The end of the root-blob protocol gives the finalized snapshot its finalization generation, the
  generation just written. Nothing is written above it yet, because it is the pending generation, so
  the clause holds for the new snapshot with the data just written as its finalization data.
\<close>

lemma set_safe_generation_preserves_finalized_snapshots_immutable:
  assumes "base_invariant state"
    and "finalized_snapshots_immutable state"
    and "set_safe_generation state state'"
  shows "finalized_snapshots_immutable state'"
proof -
  from assms(1) obtain generation_inv: "generation_invariant state"
    and integrity: "integrity_invariant state"
    and restore: "restore_invariant state"
    by (rule base_invariantE)
  from restore have index: "index_blobs_recorded state"
    and bounded: "written_not_above_pending state"
    by (simp_all add: restore_invariant_def finalization_history_def)
  from assms(3) obtain snapshot repository_data expected new succeeded metadata' where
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
      cleanup_in_flight        := (if succeeded
                                   then add_cleanup
                                          (cleanup_old_metadata_blobs
                                               expected
                                               new
                                               (existing_repository_data (blob_store state) expected)
                                               repository_data)
                                          (cleanup_in_flight state)
                                   else cleanup_in_flight state)
    \<rparr>"
    by (auto simp: set_safe_generation_def)
  from generation_invariant_operation[OF generation_inv in_flight]
  have safe_generation: "generation (repository_metadata state) = expected" by simp
  from generation_invariant_claim[OF generation_inv in_flight, of new]
  have pending: "pending_generation (repository_metadata state) = new" by simp
  from task safe_generation pending have succeeded: "succeeded"
    by (simp add: set_safe_generation_task_def split: if_splits)
  from integrity in_flight have "protocol_integrity state (Set_safe_generation
                                                               repository_data
                                                               expected
                                                               new)"
    by (auto simp: integrity_invariant_def operation_integrity_def)
  then have "blob_store state (Index_generation_blob new) = Some (Repository_data_blob repository_data)"
    by (simp add: protocol_integrity_def)
  with index have written_new: "written_repository_data state new = Some repository_data"
    by (simp add: index_blobs_recorded_def)
  have written': "written_repository_data state' = written_repository_data state" by (simp add: state')
  show ?thesis
    unfolding finalized_snapshots_immutable_def
  proof (intro allI impI)
    fix other finalization_gen
    assume fin': "finalization_generations state' other = Some finalization_gen"
    show "\<exists>data. written_repository_data state' finalization_gen = Some data
                 \<and> (\<forall>root_generation data'.
                       finalization_gen \<le> root_generation
                       \<longrightarrow> written_repository_data state' root_generation = Some data'
                       \<longrightarrow> snapshot_unchanged data data' other)"
    proof (cases "other = snapshot")
      case True
      with fin' succeeded state' have "finalization_gen = new" by simp
      show ?thesis
      proof (intro exI conjI allI impI)
        from written_new \<open>finalization_gen = new\<close> written'
        show
          "written_repository_data state' finalization_gen = Some repository_data" by simp
      next
        fix root_generation data'
        assume "finalization_gen \<le> root_generation"
          and "written_repository_data state' root_generation = Some data'"
        with written' have root: "written_repository_data state root_generation = Some data'" by simp
        with bounded pending have "root_generation \<le> new"
          by (auto simp: written_not_above_pending_def written_generations_def)
        with \<open>finalization_gen = new\<close> \<open>finalization_gen \<le> root_generation\<close>
        have "root_generation = new"
          by simp
        with root written_new have "data' = repository_data" by simp
        then show "snapshot_unchanged repository_data data' other" by (simp add: snapshot_unchanged_def)
      qed
    next
      case False
      with fin' state' succeeded have "finalization_generations state other = Some finalization_gen"
        by simp
      from assms(2) this have
        "\<exists>data. written_repository_data state finalization_gen = Some data
                \<and> (\<forall>root_generation data'. finalization_gen \<le> root_generation
                     \<longrightarrow> written_repository_data state root_generation = Some data'
                     \<longrightarrow> snapshot_unchanged data data' other)"
        unfolding finalized_snapshots_immutable_def by blast
      then show ?thesis using written' by simp
    qed
  qed
qed

theorem system_step_preserves_finalized_snapshots_immutable:
  assumes "base_invariant state"
    and "finalized_snapshots_immutable state"
    and "system_step state state'"
  shows "finalized_snapshots_immutable state'"
  using assms(3) unfolding system_step_def
  by (blast intro:
      start_snapshot_preserves_finalized_snapshots_immutable[OF assms(2)]
      start_snapshot_shard_preserves_finalized_snapshots_immutable[OF assms(2)]
      read_shard_generation_preserves_finalized_snapshots_immutable[OF assms(2)]
      write_shard_generation_blob_preserves_finalized_snapshots_immutable[OF assms(2)]
      write_data_blob_preserves_finalized_snapshots_immutable[OF assms(2)]
      write_shard_snapshot_blob_preserves_finalized_snapshots_immutable[OF assms(2)]
      report_shard_generation_preserves_finalized_snapshots_immutable[OF assms(2)]
      start_finalize_snapshot_preserves_finalized_snapshots_immutable[OF assms(2)]
      get_repository_data_preserves_finalized_snapshots_immutable[OF assms(2)]
      write_metadata_blob_preserves_finalized_snapshots_immutable[OF assms(2)]
      start_write_index_gen_preserves_finalized_snapshots_immutable[OF assms(2)]
      set_pending_generation_preserves_finalized_snapshots_immutable[OF assms(2)]
      ensure_safe_generation_exists_preserves_finalized_snapshots_immutable[OF assms(2)]
      mark_repo_corrupted_preserves_finalized_snapshots_immutable[OF assms(1)]
      write_index_blob_preserves_finalized_snapshots_immutable[OF assms(1,2)]
      write_index_latest_preserves_finalized_snapshots_immutable[OF assms(2)]
      set_safe_generation_preserves_finalized_snapshots_immutable[OF assms(1,2)]
      delete_old_metadata_blob_preserves_finalized_snapshots_immutable[OF assms(2)]
      restore_step_preserves_finalized_snapshots_immutable[OF assms(2)])

subsection \<open>The blobs of a finalized snapshot\<close>

text \<open>
  A finalized snapshot is restorable in the data its root blob was first written with, not only in
  the data of the safe generation: its references there are those of the safe generation's data,
  where it is restorable because the safe generation is intact.
\<close>

lemma finalized_snapshot_restorable_data:
  assumes "base_invariant state"
    and "finalized_snapshots_immutable state"
    and "snapshot \<in> finalized state"
    and "written_repository_data state (finalization_generation state snapshot)
         = Some finalization_data"
  shows "snapshot \<in> snapshots finalization_data"
    and "restorable_data (blob_store state) finalization_data snapshot"
proof -
  from assms(1) obtain integrity: "integrity_invariant state" and restore: "restore_invariant state"
    by (rule base_invariantE)
  from restore have history: "finalization_history state"
    by (simp add: restore_invariant_def)
  then have recorded: "finalizations_recorded state" and index: "index_blobs_recorded state"
    and keeps: "written_data_keeps_finalized state"
    by (simp_all add: finalization_history_def)
  from recorded assms(3) obtain finalization_gen where
    fin: "finalization_generations state snapshot = Some finalization_gen"
    and above: "empty_repo_gen < finalization_gen"
    and below: "finalization_gen \<le> generation (repository_metadata state)"
    by (auto simp: finalizations_recorded_def)
  from fin have generation: "finalization_generation state snapshot = finalization_gen"
    by (simp add: finalization_generation_def)
  with assms(4) have written: "written_repository_data state finalization_gen = Some finalization_data"
    by simp
  from written have "finalization_gen \<in> written_generations state"
    unfolding written_generations_def by (rule domI)
  from keeps[unfolded written_data_keeps_finalized_def, rule_format, OF fin _ this] written
  show member: "snapshot \<in> snapshots finalization_data" by (simp add: snapshots_in_def)
  from assms(2) fin written have stable:
    "\<And>root_generation data. finalization_gen \<le> root_generation
       \<Longrightarrow> written_repository_data state root_generation = Some data
       \<Longrightarrow> snapshot_unchanged finalization_data data snapshot"
    unfolding finalized_snapshots_immutable_def by (metis option.inject)
  from integrity obtain safe_data where
    read: "repository_data_at (blob_store state) (generation (repository_metadata state)) = Some safe_data"
    by (auto simp: integrity_invariant_def safe_generation_intact_def intact_def)
  from above below read have blob: "blob_store state
        (Index_generation_blob (generation (repository_metadata state)))
        = Some (Repository_data_blob safe_data)"
    by (auto simp: repository_data_at_def split: option.splits blob_content.splits)
  from index blob have safe_written: "written_repository_data state (generation (repository_metadata state))
                                      = Some safe_data"
    by (simp add: index_blobs_recorded_def)
  from stable[OF below safe_written] have unchanged: "snapshot_unchanged
                                                          finalization_data
                                                          safe_data
                                                          snapshot" .
  from finalized_in_safe_data[OF integrity history assms(3)] read
  have in_safe: "snapshot \<in> snapshots safe_data"
    by auto
  from integrity have intact: "intact (blob_store state) (generation (repository_metadata state))"
    and typed: "\<forall>blob_name content. blob_store state blob_name = Some content
                  \<longrightarrow> content_fits blob_name content"
    by (auto simp: integrity_invariant_def safe_generation_intact_def blobs_typed_def)
  from intact_restorable[OF intact read in_safe typed] read
  have
    "restorable_data (blob_store state) safe_data snapshot" by (auto simp: restorable_def)
  with unchanged member show "restorable_data (blob_store state) finalization_data snapshot"
    by (simp add: restorable_data_def snapshot_unchanged_def)
qed

end
