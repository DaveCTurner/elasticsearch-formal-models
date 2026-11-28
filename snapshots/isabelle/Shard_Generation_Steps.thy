theory Shard_Generation_Steps
  imports Shard_Generation_Invariants
begin

section \<open>What a step does to the shard generation blobs\<close>

text \<open>
  Facts about every step that the preservation lemmas of the sound shard generation invariant rest
  on: which blobs a step may create or remove, how the UUIDs grow, and what the data of the safe
  generation is before and after.
\<close>

subsection \<open>Helper lemmas\<close>

text \<open>A shard snapshot record belongs to a snapshot that is in progress.\<close>

lemma shard_record_in_progress:
  assumes "integrity_invariant state"
    and "shard_in_flight state key = Some record"
  shows "\<exists>snapshot index shard. shard_snapshot_target record = (snapshot, index, shard)
                                \<and> snapshots_in_progress state snapshot \<noteq> None"
proof -
  obtain snapshot index shard where target: "shard_snapshot_target record = (snapshot, index, shard)"
    by (metis prod.exhaust)
  from assms(1) have "shard_snapshot_integrity state"
    by (simp add: integrity_invariant_def)
  from shard_snapshot_integrity_pending_in_flight[OF this assms(2) target]
  have "snapshots_in_progress state snapshot \<noteq> None" by (rule shard_pending_in_progress)
  with target show ?thesis by blast
qed

text \<open>
  The snapshot of a shard snapshot record in flight has a name that is not the name of any snapshot
  in the data of the safe generation: the snapshot is in progress, and a snapshot in progress has
  a new name.
\<close>

lemma shard_record_name_unused:
  assumes "base_invariant state"
    and "shard_in_flight state key = Some record"
    and "shard_snapshot_target record = (snapshot, index, shard)"
  shows "snapshot_name_of snapshot \<notin> snapshot_name_of ` snapshots (safe_data state)"
proof -
  from assms(1) obtain integrity: "integrity_invariant state" and restore: "restore_invariant state"
    by (rule base_invariantE)
  from shard_record_in_progress[OF integrity assms(2)] assms(3)
  have progress: "snapshots_in_progress state snapshot \<noteq> None" by auto
  from integrity obtain repository_data where
    read: "repository_data_at (blob_store state) (generation (repository_metadata state))
           = Some repository_data"
    by (auto simp: integrity_invariant_def safe_generation_intact_def intact_def)
  from safe_data_read[OF read] have "safe_data state = repository_data" .
  with restore progress read show ?thesis
    by (auto simp: restore_invariant_def in_progress_not_in_repository_def)
qed

text \<open>
  The data of the safe generation is the empty data, or the data its root blob holds, which the
  history of the root blobs records.
\<close>

lemma safe_data_empty_or_written:
  assumes "base_invariant state"
  shows "safe_data state = empty_repository_data
         \<or> written_repository_data state (generation (repository_metadata state))
           = Some (safe_data state)"
proof -
  from assms obtain integrity: "integrity_invariant state" and restore: "restore_invariant state"
    by (rule base_invariantE)
  from integrity obtain repository_data where
    read: "repository_data_at (blob_store state) (generation (repository_metadata state))
           = Some repository_data"
    by (auto simp: integrity_invariant_def safe_generation_intact_def intact_def)
  from safe_data_read[OF read] have safe: "safe_data state = repository_data" .
  show ?thesis
  proof (cases "generation (repository_metadata state) = empty_repo_gen")
    case True
    with read have "repository_data = empty_repository_data" by (simp add: repository_data_at_def)
    with safe show ?thesis by simp
  next
    case False
    with read obtain stored where
      "blob_store state (Index_generation_blob (generation (repository_metadata state)))
         = Some (Repository_data_blob stored)"
      "stored = repository_data"
      by (auto simp: repository_data_at_def split: option.splits blob_content.splits)
    with restore have "written_repository_data state (generation (repository_metadata state))
                       = Some repository_data"
      by (simp add: restore_invariant_def finalization_history_def index_blobs_recorded_def)
    with safe show ?thesis by simp
  qed
qed

lemma empty_repository_data_sound:
  "data_shard_generations_sound repository_store empty_repository_data"
  "data_uuids_used used empty_repository_data"
  by (simp_all add: data_shard_generations_sound_def data_uuids_used_def empty_repository_data_def)

lemma safe_data_consistent_state:
  assumes "base_invariant state"
  shows "repository_data_consistent (safe_data state)"
proof -
  from assms obtain integrity: "integrity_invariant state" and restore: "restore_invariant state"
    and consistency: "data_consistency_invariant state"
    by (rule base_invariantE)
  from integrity obtain repository_data where
    read: "repository_data_at (blob_store state) (generation (repository_metadata state))
           = Some repository_data"
    by (auto simp: integrity_invariant_def safe_generation_intact_def intact_def)
  from safe_data_consistent[OF consistency restore read] safe_data_read[OF read]
  show ?thesis by simp
qed

lemma safe_data_sound:
  assumes "base_invariant state"
    and "written_shard_generations_sound state"
  shows "data_shard_generations_sound (blob_store state) (safe_data state)"
  using safe_data_empty_or_written[OF assms(1)] assms(2)
  by (auto simp: written_shard_generations_sound_def empty_repository_data_sound)

lemma safe_data_uuids_used:
  assumes "base_invariant state"
    and "written_data_uuids_used state"
  shows "data_uuids_used (used_uuids state) (safe_data state)"
  using safe_data_empty_or_written[OF assms(1)] assms(2)
  by (auto simp: written_data_uuids_used_def empty_repository_data_sound)

subsection \<open>What a step does to the blobs and the UUIDs\<close>

text \<open>No step shrinks the set of chosen UUIDs.\<close>

lemma system_step_used_uuids_grow:
  assumes "system_step state state'"
  shows "used_uuids state \<subseteq> used_uuids state'"
  using assms unfolding system_step_def
proof (elim disjE)
  assume "start_snapshot state state'"
  then show ?thesis
    by (auto simp: start_snapshot_def dest: blob_exists_store read_blob_store split: if_splits)
next
  assume "start_snapshot_shard state state'"
  then show ?thesis
    by (auto simp: start_snapshot_shard_def dest: blob_exists_store read_blob_store split: if_splits)
next
  assume "read_shard_generation state state'"
  then show ?thesis
    by (auto simp: read_shard_generation_def dest: blob_exists_store read_blob_store split: if_splits)
next
  assume "write_shard_generation_blob state state'"
  then show ?thesis
    by (auto simp: write_shard_generation_blob_def dest: blob_exists_store read_blob_store split: if_splits)
next
  assume "write_data_blob state state'"
  then show ?thesis
    by (auto simp: write_data_blob_def dest: blob_exists_store read_blob_store split: if_splits)
next
  assume "write_shard_snapshot_blob state state'"
  then show ?thesis
    by (auto simp: write_shard_snapshot_blob_def dest: blob_exists_store read_blob_store split: if_splits)
next
  assume "report_shard_generation state state'"
  then show ?thesis
    by (auto simp: report_shard_generation_def dest: blob_exists_store read_blob_store split: if_splits)
next
  assume "start_finalize_snapshot state state'"
  then show ?thesis
    by (auto simp: start_finalize_snapshot_def dest: blob_exists_store read_blob_store split: if_splits)
next
  assume "get_repository_data state state'"
  then show ?thesis
    by (auto simp: get_repository_data_def dest: blob_exists_store read_blob_store split: if_splits)
next
  assume "write_metadata_blob state state'"
  then show ?thesis
    by (auto simp: write_metadata_blob_def dest: blob_exists_store read_blob_store split: if_splits)
next
  assume "start_write_index_gen state state'"
  then show ?thesis
    by (auto simp: start_write_index_gen_def dest: blob_exists_store read_blob_store split: if_splits)
next
  assume "set_pending_generation state state'"
  then show ?thesis
    by (auto simp: set_pending_generation_def dest: blob_exists_store read_blob_store split: if_splits)
next
  assume "ensure_safe_generation_exists state state'"
  then show ?thesis
    by (auto simp: ensure_safe_generation_exists_def dest: blob_exists_store read_blob_store split: if_splits)
next
  assume "mark_repo_corrupted state state'"
  then show ?thesis
    by (auto simp: mark_repo_corrupted_def dest: blob_exists_store read_blob_store split: if_splits)
next
  assume "write_index_blob state state'"
  then show ?thesis
    by (auto simp: write_index_blob_def dest: blob_exists_store read_blob_store split: if_splits)
next
  assume "set_safe_generation state state'"
  then show ?thesis
    by (auto simp: set_safe_generation_def dest: blob_exists_store read_blob_store split: if_splits)
next
  assume "delete_old_metadata_blob state state'"
  then show ?thesis
    by (auto simp: delete_old_metadata_blob_def dest: blob_exists_store read_blob_store split: if_splits)
next
  assume "restore_step state state'"
  then show ?thesis by (simp add: restore_step_fields)
qed

text \<open>
  The only shard generation blob a step creates is the one @{const write_shard_generation_blob}
  writes, and its UUID has not been chosen before. Every other write is of a blob of another
  kind, and the rest of the steps do not write.
\<close>

lemma system_step_creates_fresh:
  assumes "generation_invariant state"
    and "system_step state state'"
    and "blob_store state (Shard_generation_blob index shard uuid) = None"
    and "blob_store state' (Shard_generation_blob index shard uuid) \<noteq> None"
  shows "uuid \<notin> used_uuids state"
  using assms(2) unfolding system_step_def
proof (elim disjE)
  assume "start_snapshot state state'"
  then show ?thesis using assms(3,4)
    by (auto simp: start_snapshot_def dest: blob_exists_store read_blob_store split: if_splits)
next
  assume "start_snapshot_shard state state'"
  then show ?thesis using assms(3,4)
    by (auto simp: start_snapshot_shard_def dest: blob_exists_store read_blob_store split: if_splits)
next
  assume "read_shard_generation state state'"
  then show ?thesis using assms(3,4)
    by (auto simp: read_shard_generation_def dest: blob_exists_store read_blob_store split: if_splits)
next
  assume "report_shard_generation state state'"
  then show ?thesis using assms(3,4)
    by (auto simp: report_shard_generation_def dest: blob_exists_store read_blob_store split: if_splits)
next
  assume "start_finalize_snapshot state state'"
  then show ?thesis using assms(3,4)
    by (auto simp: start_finalize_snapshot_def dest: blob_exists_store read_blob_store split: if_splits)
next
  assume "start_write_index_gen state state'"
  then show ?thesis using assms(3,4)
    by (auto simp: start_write_index_gen_def dest: blob_exists_store read_blob_store split: if_splits)
next
  assume "set_pending_generation state state'"
  then show ?thesis using assms(3,4)
    by (auto simp: set_pending_generation_def dest: blob_exists_store read_blob_store split: if_splits)
next
  assume "mark_repo_corrupted state state'"
  then show ?thesis using assms(3,4)
    by (auto simp: mark_repo_corrupted_def dest: blob_exists_store read_blob_store split: if_splits)
next
  assume "set_safe_generation state state'"
  then show ?thesis using assms(3,4)
    by (auto simp: set_safe_generation_def dest: blob_exists_store read_blob_store split: if_splits)
next
  assume "get_repository_data state state'"
  then show ?thesis
    using assms(3,4) by (auto simp: get_repository_data_def dest: read_blob_store split: if_splits)
next
  assume "ensure_safe_generation_exists state state'"
  then show ?thesis
    using assms(3,4)
    by (auto simp: ensure_safe_generation_exists_def dest: blob_exists_store split: if_splits)
next
  assume "write_shard_generation_blob state state'"
  then obtain indexa sharda new content response repository_store' where
    fresh: "new \<notin> used_uuids state"
    and written: "(response, repository_store') \<in>
        write_blob False (Shard_generation_blob indexa sharda new) content (blob_store state)"
    and state': "blob_store state' = repository_store'"
    by (auto simp: write_shard_generation_blob_def)
  from write_blob_overwrite[OF written] state' assms(3,4) fresh
  show ?thesis
    by (auto split: if_splits)
next
  assume "write_data_blob state state'"
  then obtain indexa sharda blob_uuid response repository_store' where
    written: "(response, repository_store') \<in>
        write_blob False (Data_blob indexa sharda blob_uuid) Data_content (blob_store state)"
    and state': "blob_store state' = repository_store'"
    by (auto simp: write_data_blob_def)
  from write_blob_overwrite[OF written] state' assms(3,4)
  show ?thesis
    by (auto split: if_splits)
next
  assume "write_shard_snapshot_blob state state'"
  then obtain indexa sharda snapshot files response repository_store' where
    written: "(response, repository_store') \<in>
        write_blob
            False
            (Shard_snapshot_blob indexa sharda snapshot)
            (Shard_snapshot_content files)
            (blob_store state)"
    and state': "blob_store state' = repository_store'"
    by (auto simp: write_shard_snapshot_blob_def)
  from write_blob_overwrite[OF written] state' assms(3,4)
  show ?thesis
    by (auto split: if_splits)
next
  assume "write_metadata_blob state state'"
  then obtain snapshot generations expected existing metas outstanding blob_name response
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
  from generation_invariant_confined[OF assms(1) in_flight] member
  have "blob_name \<in> snapshot_metadata_blobs snapshot metas" by auto
  then have "blob_name \<noteq> Shard_generation_blob index shard uuid"
    by (auto simp: snapshot_metadata_blobs_def)
  from write_blob_frame[OF written this[symmetric]] state' assms(3,4)
  show ?thesis by simp
next
  assume "write_index_blob state state'"
  then obtain snapshot repository_data expected new response repository_store' where
    written: "(response, repository_store') \<in> write_blob
                                                  True
                                                  (Index_generation_blob new)
                                                  (Repository_data_blob repository_data)
                                                  (blob_store state)"
    and state': "blob_store state' = repository_store'"
    by (auto simp: write_index_blob_def)
  from write_blob_frame[OF written, of "Shard_generation_blob index shard uuid"] state' assms(3,4)
  show ?thesis by simp
next
  assume "delete_old_metadata_blob state state'"
  then obtain blob_name response repository_store' where
    deleted: "(response, repository_store') \<in>
        delete_blobs_ignoring_if_not_exists {blob_name} (blob_store state)"
    and state': "blob_store state' = repository_store'"
    by (auto simp: delete_old_metadata_blob_def)
  from delete_blobs_single[OF deleted] state' assms(3,4)
  show ?thesis
    by (auto split: if_splits)
next
  assume "restore_step state state'"
  then show ?thesis using assms(3,4) by (simp add: restore_step_fields)
qed

text \<open>A delete of one blob of a cleanup removes a blob that is not protected.\<close>

lemma delete_old_metadata_blob_removes:
  assumes "protection_invariant state"
    and "delete_old_metadata_blob state state'"
  obtains removed where "blob_store state' = (blob_store state)(removed := None)"
    and "removed \<notin> protected_blobs state"
proof -
  from assms(2) obtain outstanding blob_name response repository_store' where
    cleanup: "Delete_old_metadata_blobs outstanding \<in> cleanup_in_flight state"
    and member: "blob_name \<in> outstanding"
    and deleted: "(response, repository_store')
                  \<in> delete_blobs_ignoring_if_not_exists {blob_name} (blob_store state)"
    and state': "state' = state\<lparr>
      blob_store        := repository_store',
      cleanup_in_flight := add_cleanup
                             (outstanding - {blob_name})
                             (cleanup_in_flight state - {Delete_old_metadata_blobs outstanding})
    \<rparr>"
    unfolding delete_old_metadata_blob_def by blast
  from assms(1) cleanup member have "blob_name \<notin> protected_blobs state"
    by (auto simp: protection_invariant_def cleanup_blobs_removable_def)
  moreover from delete_blobs_single[OF deleted] state'
  have "blob_store state' = (blob_store state)(blob_name := None)" by simp
  ultimately show thesis by (rule that[rotated])
qed

text \<open>
  What every step does to the blobs this family reads. A blob a restore reads that is present stays
  as it is. A shard generation blob whose UUID was chosen is not created or changed by a step: the
  only creation is of a fresh one. A step removes a shard generation blob only if it is not
  protected, which the generation blobs that the shard records and statuses name are, and the data
  of the safe generation is as it was unless the step moves the safe generation.
\<close>

lemma system_step_blob_effect:
  assumes "base_invariant state"
    and "system_step state state'"
  shows "store_keeps_read_blobs (blob_store state) (blob_store state')"
    and "\<And>index shard uuid. uuid \<in> used_uuids state
           \<Longrightarrow> blob_store state' (Shard_generation_blob index shard uuid) \<noteq> None
           \<Longrightarrow> blob_store state' (Shard_generation_blob index shard uuid)
               = blob_store state (Shard_generation_blob index shard uuid)"
    and "\<And>index shard uuid. Shard_generation_blob index shard uuid \<in> protected_blobs state
           \<Longrightarrow> blob_store state (Shard_generation_blob index shard uuid) \<noteq> None
           \<Longrightarrow> blob_store state' (Shard_generation_blob index shard uuid)
               = blob_store state (Shard_generation_blob index shard uuid)"
    and "\<not> set_safe_generation state state' \<Longrightarrow> safe_data state' = safe_data state"
proof -
  from assms(1) obtain generation_inv: "generation_invariant state"
    and integrity: "integrity_invariant state" and protection: "protection_invariant state"
    by (rule base_invariantE)
  from system_step_preserves_integrity_invariant[OF generation_inv integrity protection assms(2)]
  have no_overwrite: "\<not> blob_overwritten state'"
    by (simp add: integrity_invariant_def no_blob_overwrite_def)
  show "store_keeps_read_blobs (blob_store state) (blob_store state')"
    by (rule system_step_keeps_read_blobs[OF protection assms(2) no_overwrite])
  have intact: "\<exists>repository_data. repository_data_at (blob_store state)
                                     (generation (repository_metadata state)) = Some repository_data"
    using integrity by (auto simp: integrity_invariant_def safe_generation_intact_def intact_def)
  show "\<And>index shard uuid. uuid \<in> used_uuids state
          \<Longrightarrow> blob_store state' (Shard_generation_blob index shard uuid) \<noteq> None
          \<Longrightarrow> blob_store state' (Shard_generation_blob index shard uuid)
              = blob_store state (Shard_generation_blob index shard uuid)"
  proof -
    fix index shard uuid
    assume chosen: "uuid \<in> used_uuids state"
      and present': "blob_store state' (Shard_generation_blob index shard uuid) \<noteq> None"
    show "blob_store state' (Shard_generation_blob index shard uuid)
          = blob_store state (Shard_generation_blob index shard uuid)"
    proof (cases "delete_old_metadata_blob state state'")
      case True
      from delete_old_metadata_blob_removes[OF protection True]
      obtain removed where
        "blob_store state' = (blob_store state)(removed := None)" by blast
      with present' show ?thesis by (auto split: if_splits)
    next
      case False
      from system_step_store_extends[OF assms(2) no_overwrite False]
      have extends: "store_extends (blob_store state) (blob_store state')" .
      show ?thesis
      proof (cases "blob_store state (Shard_generation_blob index shard uuid) = None")
        case True
        from system_step_creates_fresh[OF generation_inv assms(2) True present'] chosen
        show ?thesis by blast
      next
        case False
        with extends show ?thesis by (simp add: store_extends_def)
      qed
    qed
  qed
  show "\<And>index shard uuid. Shard_generation_blob index shard uuid \<in> protected_blobs state
          \<Longrightarrow> blob_store state (Shard_generation_blob index shard uuid) \<noteq> None
          \<Longrightarrow> blob_store state' (Shard_generation_blob index shard uuid)
              = blob_store state (Shard_generation_blob index shard uuid)"
  proof -
    fix index shard uuid
    assume protected: "Shard_generation_blob index shard uuid \<in> protected_blobs state"
      and present: "blob_store state (Shard_generation_blob index shard uuid) \<noteq> None"
    show "blob_store state' (Shard_generation_blob index shard uuid)
          = blob_store state (Shard_generation_blob index shard uuid)"
    proof (cases "delete_old_metadata_blob state state'")
      case True
      from delete_old_metadata_blob_removes[OF protection True]
      obtain removed where
        "blob_store state' = (blob_store state)(removed := None)"
        "removed \<notin> protected_blobs state" by blast
      with protected show ?thesis by auto
    next
      case False
      from system_step_store_extends[OF assms(2) no_overwrite False] present
      show ?thesis by (simp add: store_extends_def)
    qed
  qed
  assume not_safe: "\<not> set_safe_generation state state'"
  obtain repository_data where
    read: "repository_data_at (blob_store state) (generation (repository_metadata state))
           = Some repository_data"
    using intact by blast
  show "safe_data state' = safe_data state"
  proof (cases "delete_old_metadata_blob state state'")
    case True
    from delete_old_metadata_blob_removes[OF protection True]
    obtain removed where
      removed: "blob_store state' = (blob_store state)(removed := None)"
      "removed \<notin> protected_blobs state" by blast
    from delete_old_metadata_blob_frame[OF protection True]
    have
      "repository_metadata state' = repository_metadata state" by simp
    moreover from removed protected_blobs_root[of state]
    have "removed \<noteq> Index_generation_blob (generation (repository_metadata state))" by blast
    ultimately show ?thesis
      using removed(1)
      by (simp add: safe_data_def existing_repository_data_def repository_data_at_def)
  next
    case False
    from system_step_store_extends[OF assms(2) no_overwrite False]
    have extends: "store_extends (blob_store state) (blob_store state')" .
    have not_corrupted: "\<not> mark_repo_corrupted state state'"
      using mark_repo_corrupted_impossible[OF generation_inv integrity] by blast
    from system_step_generation_finalized[OF assms(2) not_safe not_corrupted]
    have same: "generation (repository_metadata state') = generation (repository_metadata state)"
      by simp
    show ?thesis
    proof (cases "generation (repository_metadata state) = empty_repo_gen")
      case True
      with same show ?thesis
        by (simp add: safe_data_def existing_repository_data_def repository_data_at_def)
    next
      case False
      with read obtain stored where
        "blob_store state (Index_generation_blob (generation (repository_metadata state)))
           = Some stored"
        by (auto simp: repository_data_at_def split: option.splits)
      with extends have "blob_store state' (Index_generation_blob (generation (repository_metadata state)))
                         = Some stored"
        by (simp add: store_extends_def)
      with same False show ?thesis
        using \<open>blob_store state (Index_generation_blob (generation (repository_metadata state)))
           = Some stored\<close>
        by (simp add: safe_data_def existing_repository_data_def repository_data_at_def)
    qed
  qed
qed

end
