theory Shard_Generation_Master
  imports Snapshots.Shard_Generation_Frames
begin

section \<open>Preservation of the sound shard generation invariant by the master's rules\<close>

text \<open>
  One lemma per rule of the master and the cleanup, and the restore reads: the rules that do not
  move a shard snapshot record, and the root-blob protocol that ends in the safe generation.
\<close>

subsection \<open>Rules that change none of the clauses' subjects\<close>

text \<open>
  The rules of the master that do not touch the statuses, the shard records or the history of the
  root blobs. The finalize's data, when it changes position, stays the same value.
\<close>

lemma start_finalize_snapshot_preserves_shard_generation_invariant:
  assumes "base_invariant state"
    and "shard_generation_invariant state"
    and "start_finalize_snapshot state state'"
  shows "shard_generation_invariant state'"
proof -
  have step: "system_step state state'" using assms(3) by (simp add: system_step_def)
  show ?thesis
  proof (rule shard_generation_invariant_frame[OF assms(1,2) step])
    show "written_repository_data state' = written_repository_data state"
      using assms(3) by (auto simp: start_finalize_snapshot_def)
    show "snapshots_in_progress state' = snapshots_in_progress state"
      using assms(3) by (auto simp: start_finalize_snapshot_def)
    show "shard_in_flight state' = shard_in_flight state"
      using assms(3) by (auto simp: start_finalize_snapshot_def)
    show "\<not> set_safe_generation state state'"
    proof
      assume "set_safe_generation state state'"
      then obtain snapshot repository_data expected new where
        "in_flight state = Some (Write_index_gen snapshot
                                   (Set_safe_generation repository_data expected new))"
        "in_flight state' = None"
        by (rule set_safe_generation_in_flight)
      with assms(3) show False by (auto simp: start_finalize_snapshot_def)
    qed
  next
    fix snapshot protocol repository_data
    assume "in_flight state' = Some (Write_index_gen snapshot protocol)"
      and "operation_repository_data protocol = Some repository_data"
    with assms(3) show "\<exists>snapshot0 protocol0.
                          in_flight state = Some (Write_index_gen snapshot0 protocol0)
                          \<and> operation_repository_data protocol0 = Some repository_data"
      by (auto simp: start_finalize_snapshot_def)
  qed
qed

lemma get_repository_data_preserves_shard_generation_invariant:
  assumes "base_invariant state"
    and "shard_generation_invariant state"
    and "get_repository_data state state'"
  shows "shard_generation_invariant state'"
proof -
  have step: "system_step state state'" using assms(3) by (simp add: system_step_def)
  show ?thesis
  proof (rule shard_generation_invariant_frame[OF assms(1,2) step])
    show "written_repository_data state' = written_repository_data state"
      using assms(3) by (auto simp: get_repository_data_def dest: read_blob_store split: if_splits)
    show "snapshots_in_progress state' = snapshots_in_progress state"
      using assms(3) by (auto simp: get_repository_data_def dest: read_blob_store split: if_splits)
    show "shard_in_flight state' = shard_in_flight state"
      using assms(3) by (auto simp: get_repository_data_def dest: read_blob_store split: if_splits)
    show "\<not> set_safe_generation state state'"
    proof
      assume "set_safe_generation state state'"
      then obtain snapshot repository_data expected new where
        "in_flight state = Some (Write_index_gen snapshot
                                   (Set_safe_generation repository_data expected new))"
        "in_flight state' = None"
        by (rule set_safe_generation_in_flight)
      with assms(3) show False by (auto simp: get_repository_data_def dest: read_blob_store split: if_splits)
    qed
  next
    fix snapshot protocol repository_data
    assume "in_flight state' = Some (Write_index_gen snapshot protocol)"
      and "operation_repository_data protocol = Some repository_data"
    with assms(3) show "\<exists>snapshot0 protocol0.
                          in_flight state = Some (Write_index_gen snapshot0 protocol0)
                          \<and> operation_repository_data protocol0 = Some repository_data"
      by (auto simp: get_repository_data_def dest: read_blob_store split: if_splits)
  qed
qed

lemma write_metadata_blob_preserves_shard_generation_invariant:
  assumes "base_invariant state"
    and "shard_generation_invariant state"
    and "write_metadata_blob state state'"
  shows "shard_generation_invariant state'"
proof -
  have step: "system_step state state'" using assms(3) by (simp add: system_step_def)
  show ?thesis
  proof (rule shard_generation_invariant_frame[OF assms(1,2) step])
    show "written_repository_data state' = written_repository_data state"
      using assms(3) by (auto simp: write_metadata_blob_def)
    show "snapshots_in_progress state' = snapshots_in_progress state"
      using assms(3) by (auto simp: write_metadata_blob_def)
    show "shard_in_flight state' = shard_in_flight state"
      using assms(3) by (auto simp: write_metadata_blob_def)
    show "\<not> set_safe_generation state state'"
    proof
      assume "set_safe_generation state state'"
      then obtain snapshot repository_data expected new where
        "in_flight state = Some (Write_index_gen snapshot
                                   (Set_safe_generation repository_data expected new))"
        "in_flight state' = None"
        by (rule set_safe_generation_in_flight)
      with assms(3) show False by (auto simp: write_metadata_blob_def)
    qed
  next
    fix snapshot protocol repository_data
    assume "in_flight state' = Some (Write_index_gen snapshot protocol)"
      and "operation_repository_data protocol = Some repository_data"
    with assms(3) show "\<exists>snapshot0 protocol0.
                          in_flight state = Some (Write_index_gen snapshot0 protocol0)
                          \<and> operation_repository_data protocol0 = Some repository_data"
      by (auto simp: write_metadata_blob_def)
  qed
qed

lemma set_pending_generation_preserves_shard_generation_invariant:
  assumes "base_invariant state"
    and "shard_generation_invariant state"
    and "set_pending_generation state state'"
  shows "shard_generation_invariant state'"
proof -
  have step: "system_step state state'" using assms(3) by (simp add: system_step_def)
  show ?thesis
  proof (rule shard_generation_invariant_frame[OF assms(1,2) step])
    show "written_repository_data state' = written_repository_data state"
      using assms(3) by (auto simp: set_pending_generation_def set_pending_generation_task_def)
    show "snapshots_in_progress state' = snapshots_in_progress state"
      using assms(3) by (auto simp: set_pending_generation_def set_pending_generation_task_def)
    show "shard_in_flight state' = shard_in_flight state"
      using assms(3) by (auto simp: set_pending_generation_def set_pending_generation_task_def)
    show "\<not> set_safe_generation state state'"
    proof
      assume "set_safe_generation state state'"
      then obtain snapshot repository_data expected new where
        "in_flight state = Some (Write_index_gen snapshot
                                   (Set_safe_generation repository_data expected new))"
        "in_flight state' = None"
        by (rule set_safe_generation_in_flight)
      with assms(3) show False by (auto simp: set_pending_generation_def set_pending_generation_task_def)
    qed
  next
    fix snapshot protocol repository_data
    assume "in_flight state' = Some (Write_index_gen snapshot protocol)"
      and "operation_repository_data protocol = Some repository_data"
    with assms(3) show "\<exists>snapshot0 protocol0.
                          in_flight state = Some (Write_index_gen snapshot0 protocol0)
                          \<and> operation_repository_data protocol0 = Some repository_data"
      by (auto simp: set_pending_generation_def set_pending_generation_task_def)
  qed
qed

lemma ensure_safe_generation_exists_preserves_shard_generation_invariant:
  assumes "base_invariant state"
    and "shard_generation_invariant state"
    and "ensure_safe_generation_exists state state'"
  shows "shard_generation_invariant state'"
proof -
  have step: "system_step state state'" using assms(3) by (simp add: system_step_def)
  show ?thesis
  proof (rule shard_generation_invariant_frame[OF assms(1,2) step])
    show "written_repository_data state' = written_repository_data state"
      using assms(3) by (auto simp: ensure_safe_generation_exists_def dest: blob_exists_store split: if_splits)
    show "snapshots_in_progress state' = snapshots_in_progress state"
      using assms(3) by (auto simp: ensure_safe_generation_exists_def dest: blob_exists_store split: if_splits)
    show "shard_in_flight state' = shard_in_flight state"
      using assms(3) by (auto simp: ensure_safe_generation_exists_def dest: blob_exists_store split: if_splits)
    show "\<not> set_safe_generation state state'"
    proof
      assume "set_safe_generation state state'"
      then obtain snapshot repository_data expected new where
        "in_flight state = Some (Write_index_gen snapshot
                                   (Set_safe_generation repository_data expected new))"
        "in_flight state' = None"
        by (rule set_safe_generation_in_flight)
      with assms(3) show False by (auto simp: ensure_safe_generation_exists_def dest: blob_exists_store split: if_splits)
    qed
  next
    fix snapshot protocol repository_data
    assume "in_flight state' = Some (Write_index_gen snapshot protocol)"
      and "operation_repository_data protocol = Some repository_data"
    with assms(3) show "\<exists>snapshot0 protocol0.
                          in_flight state = Some (Write_index_gen snapshot0 protocol0)
                          \<and> operation_repository_data protocol0 = Some repository_data"
      by (auto simp: ensure_safe_generation_exists_def dest: blob_exists_store split: if_splits)
  qed
qed

lemma write_index_latest_preserves_shard_generation_invariant:
  assumes "base_invariant state"
    and "shard_generation_invariant state"
    and "write_index_latest state state'"
  shows "shard_generation_invariant state'"
proof -
  have step: "system_step state state'" using assms(3) by (simp add: system_step_def)
  show ?thesis
  proof (rule shard_generation_invariant_frame[OF assms(1,2) step])
    show "written_repository_data state' = written_repository_data state"
      using assms(3) by (auto simp: write_index_latest_def)
    show "snapshots_in_progress state' = snapshots_in_progress state"
      using assms(3) by (auto simp: write_index_latest_def)
    show "shard_in_flight state' = shard_in_flight state"
      using assms(3) by (auto simp: write_index_latest_def)
    show "\<not> set_safe_generation state state'"
    proof
      assume "set_safe_generation state state'"
      then obtain snapshot repository_data expected new where
        "in_flight state = Some (Write_index_gen snapshot
                                   (Set_safe_generation repository_data expected new))"
        "in_flight state' = None"
        by (rule set_safe_generation_in_flight)
      with assms(3) show False by (auto simp: write_index_latest_def)
    qed
  next
    fix snapshot protocol repository_data
    assume "in_flight state' = Some (Write_index_gen snapshot protocol)"
      and "operation_repository_data protocol = Some repository_data"
    with assms(3) show "\<exists>snapshot0 protocol0.
                          in_flight state = Some (Write_index_gen snapshot0 protocol0)
                          \<and> operation_repository_data protocol0 = Some repository_data"
      by (auto simp: write_index_latest_def)
  qed
qed

lemma delete_old_metadata_blob_preserves_shard_generation_invariant:
  assumes "base_invariant state"
    and "shard_generation_invariant state"
    and "delete_old_metadata_blob state state'"
  shows "shard_generation_invariant state'"
proof -
  have step: "system_step state state'" using assms(3) by (simp add: system_step_def)
  show ?thesis
  proof (rule shard_generation_invariant_frame[OF assms(1,2) step])
    show "written_repository_data state' = written_repository_data state"
      using assms(3) by (auto simp: delete_old_metadata_blob_def)
    show "snapshots_in_progress state' = snapshots_in_progress state"
      using assms(3) by (auto simp: delete_old_metadata_blob_def)
    show "shard_in_flight state' = shard_in_flight state"
      using assms(3) by (auto simp: delete_old_metadata_blob_def)
    show "\<not> set_safe_generation state state'"
    proof
      assume "set_safe_generation state state'"
      then obtain snapshot repository_data expected new where
        "in_flight state = Some (Write_index_gen snapshot
                                   (Set_safe_generation repository_data expected new))"
        "in_flight state' = None"
        by (rule set_safe_generation_in_flight)
      with assms(3) show False by (auto simp: delete_old_metadata_blob_def)
    qed
  next
    fix snapshot protocol repository_data
    assume "in_flight state' = Some (Write_index_gen snapshot protocol)"
      and "operation_repository_data protocol = Some repository_data"
    with assms(3) show "\<exists>snapshot0 protocol0.
                          in_flight state = Some (Write_index_gen snapshot0 protocol0)
                          \<and> operation_repository_data protocol0 = Some repository_data"
      by (auto simp: delete_old_metadata_blob_def)
  qed
qed

lemma restore_step_preserves_shard_generation_invariant:
  assumes "base_invariant state"
    and "shard_generation_invariant state"
    and "restore_step state state'"
  shows "shard_generation_invariant state'"
proof -
  have step: "system_step state state'" using assms(3) by (simp add: system_step_def)
  note fields = restore_step_fields[OF assms(3)]
  show ?thesis
  proof (rule shard_generation_invariant_frame[OF assms(1,2) step])
    show "written_repository_data state' = written_repository_data state" by (rule fields)
    show "snapshots_in_progress state' = snapshots_in_progress state" by (rule fields)
    show "shard_in_flight state' = shard_in_flight state" by (rule fields)
    show "\<not> set_safe_generation state state'"
    proof
      assume "set_safe_generation state state'"
      then obtain snapshot repository_data expected new where
        "in_flight state = Some (Write_index_gen snapshot
                                   (Set_safe_generation repository_data expected new))"
        "in_flight state' = None"
        by (rule set_safe_generation_in_flight)
      with fields(5) show False by simp
    qed
  next
    fix snapshot protocol repository_data
    assume flight: "in_flight state' = Some (Write_index_gen snapshot protocol)"
      and data: "operation_repository_data protocol = Some repository_data"
    from flight fields(5) have "in_flight state = Some (Write_index_gen snapshot protocol)"
      by simp
    with data show "\<exists>snapshot0 protocol0.
                          in_flight state = Some (Write_index_gen snapshot0 protocol0)
                          \<and> operation_repository_data protocol0 = Some repository_data"
      by blast
  qed
qed

lemma mark_repo_corrupted_preserves_shard_generation_invariant:
  assumes "base_invariant state"
    and "shard_generation_invariant state"
    and "mark_repo_corrupted state state'"
  shows "shard_generation_invariant state'"
proof -
  from assms(1) obtain generation_inv: "generation_invariant state"
    and integrity: "integrity_invariant state"
    by (rule base_invariantE)
  from mark_repo_corrupted_impossible[OF generation_inv integrity assms(3)]
  show ?thesis by blast
qed

subsection \<open>The start of the root-blob protocol\<close>

text \<open>
  The finalize starts @{text writeIndexGen} with the data of the existing generation and the
  snapshot added. Its shard generation blobs are sound: those of the shards that reported are
  the reported blobs, which list the files of their own snapshot and, by the lower bound for the
  data of the safe generation, those of every earlier snapshot of the shard; those of the other
  shards are the old data's, which are sound by the invariant. This is the one place where the
  lower bound of a reported blob is used.
\<close>

lemma start_write_index_gen_preserves_shard_generation_invariant:
  assumes "base_invariant state"
    and "shard_generation_invariant state"
    and "start_write_index_gen state state'"
  shows "shard_generation_invariant state'"
proof -
  from assms(1) obtain generation_inv: "generation_invariant state"
    and integrity: "integrity_invariant state"
    by (rule base_invariantE)
  from assms(2) have written: "written_shard_generations_sound state"
    and chosen: "written_data_uuids_used state"
    and reported: "reported_statuses_sound state"
    by (simp_all add: shard_generation_invariant_def)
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
                           (Set_pending_generation
                              (add_snapshot snapshot generations metas existing)
                              expected))
    \<rparr>"
    by (auto simp: start_write_index_gen_def)
  have step: "system_step state state'" using assms(3) by (simp add: system_step_def)
  from generation_invariant_operation[OF generation_inv in_flight]
  have safe_generation: "generation (repository_metadata state) = expected" by simp
  from integrity in_flight have
    matches: "in_progress_matches state snapshot generations"
    and read: "repository_data_at (blob_store state) expected = Some existing"
    by (auto simp: integrity_invariant_def operation_integrity_def)
  from read safe_generation have safe: "safe_data state = existing"
    by (intro safe_data_read) simp
  from matches obtain statuses where
    progress: "snapshots_in_progress state snapshot = Some statuses"
    and generations: "generations = success_generations statuses"
    by (auto simp: in_progress_matches_def)
  from integrity have in_progress: "in_progress_integrity state"
    by (simp add: integrity_invariant_def)
  have shards: "\<And>index shard reported_generation.
                  generations (index, shard) = Some reported_generation
                  \<Longrightarrow> \<exists>uuid. reported_generation = Shard_generation uuid
                           \<and> reported_shard_sound
                                 (blob_store state)
                                 existing
                                 snapshot
                                 index
                                 shard
                                 uuid
                           \<and> shard_generation_blob_ok (blob_store state) index shard uuid"
  proof -
    fix index shard reported_generation
    assume "generations (index, shard) = Some reported_generation"
    with generations have success: "statuses (index, shard) = Some (Shard_success reported_generation)"
      by (auto simp: success_generations_def split: option.splits shard_snapshot_status.splits)
    from reported progress success safe have
      "\<exists>uuid. reported_generation = Shard_generation uuid
              \<and> reported_shard_sound (blob_store state) existing snapshot index shard uuid"
      unfolding reported_statuses_sound_def by metis
    then obtain uuid where
      generation: "reported_generation = Shard_generation uuid"
      and sound: "reported_shard_sound (blob_store state) existing snapshot index shard uuid"
      by blast
    from in_progress progress success generation have
      "shard_generation_blob_ok (blob_store state) index shard uuid"
      by (auto simp: in_progress_integrity_def)
    with generation sound show "\<exists>uuid. reported_generation = Shard_generation uuid
                                       \<and> reported_shard_sound
                                             (blob_store state)
                                             existing
                                             snapshot
                                             index
                                             shard
                                             uuid
                                       \<and> shard_generation_blob_ok
                                             (blob_store state)
                                             index
                                             shard
                                             uuid"
      by blast
  qed
  have old_sound: "data_shard_generations_sound (blob_store state) existing"
    using safe_data_sound[OF assms(1) written] safe by simp
  have old_used: "data_uuids_used (used_uuids state) existing"
    using safe_data_uuids_used[OF assms(1) chosen] safe by simp
  have new_sound: "data_shard_generations_sound (blob_store state)
                     (add_snapshot snapshot generations metas existing)"
  proof (rule add_snapshot_generations_sound[OF old_sound])
    fix index shard uuid
    assume "generations (index, shard) = Some (Shard_generation uuid)"
    from shards[OF this] show
      "reported_shard_sound (blob_store state) existing snapshot index shard uuid
       \<and> shard_generation_blob_ok (blob_store state) index shard uuid"
      by auto
  qed
  have new_used: "data_uuids_used (used_uuids state)
                    (add_snapshot snapshot generations metas existing)"
  proof (rule add_snapshot_uuids_used[OF old_used])
    fix index shard reported_generation
    assume "generations (index, shard) = Some reported_generation"
    from shards[OF this] obtain uuid where
      generation: "reported_generation = Shard_generation uuid"
      and sound: "reported_shard_sound (blob_store state) existing snapshot index shard uuid"
      by blast
    from sound have "blob_store state (Shard_generation_blob index shard uuid) \<noteq> None"
      by (auto simp: reported_shard_sound_def)
    then have "uuid \<in> stored_uuids (blob_store state)"
      by (auto simp: stored_uuids_def intro: exI[of _ "Shard_generation_blob index shard uuid"])
    with generation_invariant_stored_uuids[OF generation_inv] generation
    show "\<exists>uuid. reported_generation = Shard_generation uuid \<and> uuid \<in> used_uuids state"
      by blast
  qed
  have operation: "operation_data_sound state'"
    using new_sound new_used state'
    by (simp add: operation_data_sound_def)
  have not_safe: "\<not> set_safe_generation state state'"
  proof
    assume "set_safe_generation state state'"
    then obtain snapshot0 repository_data0 expected0 new0 where
      "in_flight state = Some (Write_index_gen snapshot0
                                 (Set_safe_generation repository_data0 expected0 new0))"
      by (rule set_safe_generation_in_flight)
    with in_flight show False by simp
  qed
  have written': "written_repository_data state' = written_repository_data state" by (simp add: state')
  show ?thesis
    using written_clauses_frame[OF assms(1,2) step written']
      status_clauses_frame[OF assms(1,2) step _ _ not_safe] operation
    by (simp add: shard_generation_invariant_def state')
qed

subsection \<open>The write of the root blob\<close>

text \<open>
  The write of the root blob is the one step that adds to the history. The data it records is the
  data of the finalize in flight, which was sound and named chosen UUIDs, and the store only gains
  a root blob.
\<close>

lemma write_index_blob_preserves_shard_generation_invariant:
  assumes "base_invariant state"
    and "shard_generation_invariant state"
    and "write_index_blob state state'"
  shows "shard_generation_invariant state'"
proof -
  from assms(2) have written: "written_shard_generations_sound state"
    and chosen: "written_data_uuids_used state"
    and operation: "operation_data_sound state"
    by (simp_all add: shard_generation_invariant_def)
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
  have step: "system_step state state'" using assms(3) by (simp add: system_step_def)
  note effect = system_step_blob_effect[OF assms(1) step]
  from operation in_flight have data_sound: "data_shard_generations_sound (blob_store state) repository_data"
    and data_used: "data_uuids_used (used_uuids state) repository_data"
    by (auto simp: operation_data_sound_def)
  have new_sound: "data_shard_generations_sound (blob_store state') repository_data"
    by (rule data_shard_generations_sound_step[OF data_sound data_used effect(1) effect(2)])
  have new_used: "data_uuids_used (used_uuids state') repository_data"
    by (rule data_uuids_used_mono[OF data_used system_step_used_uuids_grow[OF step]])
  have not_safe: "\<not> set_safe_generation state state'"
  proof
    assume "set_safe_generation state state'"
    then obtain snapshot0 repository_data0 expected0 new0 where
      "in_flight state = Some (Write_index_gen snapshot0
                                 (Set_safe_generation repository_data0 expected0 new0))"
      by (rule set_safe_generation_in_flight)
    with in_flight show False by simp
  qed
  have progress: "snapshots_in_progress state' = snapshots_in_progress state" by (simp add: state')
  have flight: "shard_in_flight state' = shard_in_flight state" by (simp add: state')
  have "written_shard_generations_sound state' \<and> written_data_uuids_used state'"
  proof (cases response)
    case Write_succeeded
    show ?thesis
      unfolding written_shard_generations_sound_def written_data_uuids_used_def
    proof (intro conjI allI impI)
      fix root_generation stored
      assume "written_repository_data state' root_generation = Some stored"
      with Write_succeeded state' have
        stored: "((written_repository_data state)(new \<mapsto> repository_data)) root_generation
                 = Some stored" by simp
      show "data_shard_generations_sound (blob_store state') stored"
      proof (cases "root_generation = new")
        case True
        with stored have "stored = repository_data" by simp
        with new_sound show ?thesis by simp
      next
        case False
        with stored have old: "written_repository_data state root_generation = Some stored" by simp
        from written old have "data_shard_generations_sound (blob_store state) stored"
          by (simp add: written_shard_generations_sound_def)
        moreover from chosen old have "data_uuids_used (used_uuids state) stored"
          by (simp add: written_data_uuids_used_def)
        ultimately show ?thesis
          by (rule data_shard_generations_sound_step[OF _ _ effect(1) effect(2)])
      qed
    next
      fix root_generation stored
      assume "written_repository_data state' root_generation = Some stored"
      with Write_succeeded state' have
        stored: "((written_repository_data state)(new \<mapsto> repository_data)) root_generation
                 = Some stored" by simp
      show "data_uuids_used (used_uuids state') stored"
      proof (cases "root_generation = new")
        case True
        with stored have "stored = repository_data" by simp
        with new_used show ?thesis by simp
      next
        case False
        with stored have old: "written_repository_data state root_generation = Some stored" by simp
        with chosen have "data_uuids_used (used_uuids state) stored"
          by (simp add: written_data_uuids_used_def)
        from data_uuids_used_mono[OF this system_step_used_uuids_grow[OF step]]
        show ?thesis .
      qed
    qed
  next
    case Already_exists
    with state' have "written_repository_data state' = written_repository_data state" by simp
    from written_clauses_frame[OF assms(1,2) step this]
    show ?thesis by blast
  qed
  moreover have "operation_data_sound state'"
  proof (rule operation_clause_step[OF assms(1,2) step])
    fix snapshot0 protocol repository_data0
    assume "in_flight state' = Some (Write_index_gen snapshot0 protocol)"
      and "operation_repository_data protocol = Some repository_data0"
    with state' in_flight show "\<exists>snapshot1 protocol1.
                                  in_flight state = Some (Write_index_gen snapshot1 protocol1)
                                  \<and> operation_repository_data protocol1 = Some repository_data0"
      by (cases response) auto
  qed
  ultimately show ?thesis
    using status_clauses_frame[OF assms(1,2) step progress flight not_safe]
    by (simp add: shard_generation_invariant_def)
qed

subsection \<open>The end of the root-blob protocol\<close>

text \<open>At most one snapshot is in progress.\<close>

lemma in_progress_unique:
  assumes "integrity_invariant state"
    and "snapshots_in_progress state first \<noteq> None"
    and "snapshots_in_progress state second \<noteq> None"
  shows "first = second"
  using assms by (auto simp: integrity_invariant_def in_progress_integrity_def)

text \<open>
  While a finalize is in flight every shard of its snapshot has reported, so no shard snapshot
  record exists.
\<close>

lemma finalize_in_flight_no_shard_records:
  assumes "integrity_invariant state"
    and "in_flight state = Some operation"
    and "shard_in_flight state key = Some shard_operation"
  shows False
proof -
  obtain snapshot index shard where target: "shard_snapshot_target shard_operation = (snapshot, index, shard)"
    by (metis prod.exhaust)
  from assms(1) have "shard_snapshot_integrity state" and "operation_integrity state"
    by (simp_all add: integrity_invariant_def)
  from shard_snapshot_integrity_pending_in_flight[OF this(1) assms(3) target]
  obtain statuses previous where
    progress: "snapshots_in_progress state snapshot = Some statuses"
    and init: "statuses (index, shard) = Some (Shard_init previous)"
    by (auto simp: shard_pending_def)
  from operation_integrity_in_progress[OF \<open>operation_integrity state\<close> assms(2)]
  obtain finalizing where
    finalize_progress: "snapshots_in_progress state (finalizing_snapshot operation) = Some finalizing"
    and succeeded: "all_shards_succeeded finalizing"
    by blast
  from in_progress_unique[OF assms(1)] progress finalize_progress
  have "snapshot = finalizing_snapshot operation" by simp
  with progress finalize_progress have "statuses = finalizing" by simp
  with succeeded init show False by (auto simp: all_shards_succeeded_def)
qed

text \<open>
  The last step of @{text writeIndexGen} completes the finalize's snapshot, which was the only
  snapshot in progress, and moves the safe generation to the data just written. No status and no
  shard record is left, so the clauses about them hold vacuously for the new safe data.
\<close>

lemma set_safe_generation_preserves_shard_generation_invariant:
  assumes "base_invariant state"
    and "shard_generation_invariant state"
    and "set_safe_generation state state'"
  shows "shard_generation_invariant state'"
proof -
  from assms(1) obtain generation_inv: "generation_invariant state"
    and integrity: "integrity_invariant state"
    by (rule base_invariantE)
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
  have step: "system_step state state'" using assms(3) by (simp add: system_step_def)
  from generation_invariant_operation[OF generation_inv in_flight]
  have safe_generation: "generation (repository_metadata state) = expected" by simp
  from generation_invariant_claim[OF generation_inv in_flight, of new]
  have pending: "pending_generation (repository_metadata state) = new" by simp
  from task safe_generation pending have succeeded: "succeeded"
    by (simp add: set_safe_generation_task_def split: if_splits)
  from integrity have "operation_integrity state" by (simp add: integrity_invariant_def)
  from operation_integrity_in_progress[OF this in_flight]
  have progress: "snapshots_in_progress state snapshot \<noteq> None" by auto
  have progress': "\<And>other statuses. snapshots_in_progress state' other = Some statuses \<Longrightarrow> False"
  proof -
    fix other statuses
    assume "snapshots_in_progress state' other = Some statuses"
    with succeeded state' have "other \<noteq> snapshot"
      and old: "snapshots_in_progress state other = Some statuses"
      by (auto simp: complete_snapshot_task_def split: if_splits)
    from in_progress_unique[OF integrity progress] old \<open>other \<noteq> snapshot\<close>
    show False by auto
  qed
  have written': "written_repository_data state' = written_repository_data state" by (simp add: state')
  have "operation_data_sound state'" by (simp add: operation_data_sound_def state')
  moreover have "init_statuses_recorded state'"
    using progress' by (auto simp: init_statuses_recorded_def)
  moreover have "reported_statuses_sound state'"
    using progress' by (auto simp: reported_statuses_sound_def)
  moreover have "shard_records_listed state'"
  proof -
    have "\<And>key shard_operation. shard_in_flight state key = Some shard_operation \<Longrightarrow> False"
      using finalize_in_flight_no_shard_records[OF integrity in_flight] by blast
    then show ?thesis by (auto simp: shard_records_listed_def state')
  qed
  ultimately show ?thesis
    using written_clauses_frame[OF assms(1,2) step written']
    by (simp add: shard_generation_invariant_def)
qed

end
