theory Shard_Generation_Preservation
  imports Snapshots.Shard_Generation_Steps
begin

section \<open>Preservation of the sound shard generation invariant\<close>

text \<open>
  One lemma per rule for the six clauses of @{const shard_generation_invariant}, then the lemma for
  every step. The clauses are inclusions throughout: no lemma here, and none before it in this
  family, needs a shard generation blob to list exactly the files of the data's snapshots.
\<close>

subsection \<open>Transferring soundness to a later store\<close>

text \<open>
  The blobs the clauses name are shard-level @{text "snap-"} blobs and data blobs, which a step never
  changes or removes once present, and shard generation blobs, which the earlier lemmas treat
  separately.
\<close>

lemma shard_snapshots_listed_keeps_read_blobs:
  assumes "shard_snapshots_listed repository_store repository_data index shard listed"
    and "store_keeps_read_blobs repository_store repository_store'"
  shows "shard_snapshots_listed repository_store' repository_data index shard listed"
  using assms
  by (auto simp: shard_snapshots_listed_def store_keeps_read_blobs_def)

lemma stored_data_blobs_present_keeps_read_blobs:
  assumes "stored_data_blobs index shard listed \<subseteq> present_blobs repository_store"
    and "store_keeps_read_blobs repository_store repository_store'"
  shows "stored_data_blobs index shard listed \<subseteq> present_blobs repository_store'"
  using assms
  by (auto simp: stored_data_blobs_def store_keeps_read_blobs_def present_blobs_def)

text \<open>
  The data's shard generation blobs stay sound when the store keeps what a restore reads and does
  not create or change a shard generation blob with a chosen UUID. The data names only chosen UUIDs.
\<close>

lemma data_shard_generations_sound_step:
  assumes "data_shard_generations_sound repository_store repository_data"
    and "data_uuids_used used repository_data"
    and "store_keeps_read_blobs repository_store repository_store'"
    and "\<And>index shard uuid. uuid \<in> used
           \<Longrightarrow> repository_store' (Shard_generation_blob index shard uuid) \<noteq> None
           \<Longrightarrow> repository_store' (Shard_generation_blob index shard uuid)
               = repository_store (Shard_generation_blob index shard uuid)"
  shows "data_shard_generations_sound repository_store' repository_data"
  unfolding data_shard_generations_sound_def
proof (intro allI impI)
  fix index shard uuid
  assume current: "shard_generations repository_data index shard = Some (Shard_generation uuid)"
    and present': "repository_store' (Shard_generation_blob index shard uuid) \<noteq> None"
  from assms(2) current have chosen: "uuid \<in> used" by (auto simp: data_uuids_used_def)
  from assms(4)[OF chosen present'] have same:
    "repository_store' (Shard_generation_blob index shard uuid)
     = repository_store (Shard_generation_blob index shard uuid)" .
  with present' have "repository_store (Shard_generation_blob index shard uuid) \<noteq> None" by simp
  with assms(1) current have "shard_generation_sound
                                  repository_store
                                  repository_data
                                  index
                                  shard
                                  uuid"
    by (simp add: data_shard_generations_sound_def)
  then obtain listed where
    content: "repository_store (Shard_generation_blob index shard uuid)
              = Some (Shard_generation_content listed)"
    and lower: "shard_snapshots_listed repository_store repository_data index shard listed"
    and danger: "stored_data_blobs index shard listed \<subseteq> present_blobs repository_store"
    by (auto simp: shard_generation_sound_def)
  from content same have "repository_store' (Shard_generation_blob index shard uuid)
                          = Some (Shard_generation_content listed)" by simp
  with shard_snapshots_listed_keeps_read_blobs[OF lower assms(3)]
    stored_data_blobs_present_keeps_read_blobs[OF danger assms(3)]
  show "shard_generation_sound repository_store' repository_data index shard uuid"
    by (auto simp: shard_generation_sound_def)
qed

lemma data_uuids_used_mono:
  assumes "data_uuids_used used repository_data"
    and "used \<subseteq> used'"
  shows "data_uuids_used used' repository_data"
  using assms unfolding data_uuids_used_def by blast

text \<open>A reported shard stays sound if its generation blob stays as it is.\<close>

lemma reported_shard_sound_step:
  assumes "reported_shard_sound repository_store repository_data snapshot index shard uuid"
    and "store_keeps_read_blobs repository_store repository_store'"
    and "repository_store' (Shard_generation_blob index shard uuid)
         = repository_store (Shard_generation_blob index shard uuid)"
  shows "reported_shard_sound repository_store' repository_data snapshot index shard uuid"
proof -
  from assms(1) obtain listed files where
    content: "repository_store (Shard_generation_blob index shard uuid)
              = Some (Shard_generation_content listed)"
    and snap: "repository_store (Shard_snapshot_blob index shard snapshot)
               = Some (Shard_snapshot_content files)"
    and files: "files \<subseteq> listed"
    and lower: "shard_snapshots_listed repository_store repository_data index shard listed"
    by (auto simp: reported_shard_sound_def)
  from snap assms(2) have "repository_store' (Shard_snapshot_blob index shard snapshot)
                           = Some (Shard_snapshot_content files)"
    by (simp add: store_keeps_read_blobs_def)
  with content assms(3) files shard_snapshots_listed_keeps_read_blobs[OF lower assms(2)]
  show ?thesis by (auto simp: reported_shard_sound_def)
qed

subsection \<open>Frames shared by the rules\<close>

text \<open>
  A step that leaves the history of the root blobs alone keeps the clauses about it.
\<close>

lemma written_clauses_frame:
  assumes "base_invariant state"
    and "shard_generation_invariant state"
    and "system_step state state'"
    and "written_repository_data state' = written_repository_data state"
  shows "written_shard_generations_sound state'"
    and "written_data_uuids_used state'"
proof -
  from assms(2) have sound: "written_shard_generations_sound state"
    and chosen: "written_data_uuids_used state"
    by (simp_all add: shard_generation_invariant_def)
  note effect = system_step_blob_effect[OF assms(1,3)]
  show "written_shard_generations_sound state'"
    unfolding written_shard_generations_sound_def
  proof (intro allI impI)
    fix root_generation repository_data
    assume "written_repository_data state' root_generation = Some repository_data"
    with assms(4) have old: "written_repository_data state root_generation = Some repository_data"
      by simp
    from sound old have "data_shard_generations_sound (blob_store state) repository_data"
      by (simp add: written_shard_generations_sound_def)
    moreover from chosen old have "data_uuids_used (used_uuids state) repository_data"
      by (simp add: written_data_uuids_used_def)
    ultimately show "data_shard_generations_sound (blob_store state') repository_data"
      by (rule data_shard_generations_sound_step[OF _ _ effect(1) effect(2)])
  qed
  show "written_data_uuids_used state'"
    unfolding written_data_uuids_used_def
  proof (intro allI impI)
    fix root_generation repository_data
    assume "written_repository_data state' root_generation = Some repository_data"
    with assms(4) have old: "written_repository_data state root_generation = Some repository_data"
      by simp
    with chosen have "data_uuids_used (used_uuids state) repository_data"
      by (simp add: written_data_uuids_used_def)
    from data_uuids_used_mono[OF this system_step_used_uuids_grow[OF assms(3)]]
    show "data_uuids_used (used_uuids state') repository_data" .
  qed
qed

text \<open>
  A step that leaves the statuses of the snapshots in progress and the shard records alone, and does
  not move the safe generation, keeps the clauses about them. The generation blobs they name are
  protected, so no step removes or changes them.
\<close>

lemma status_clauses_frame:
  assumes "base_invariant state"
    and "shard_generation_invariant state"
    and "system_step state state'"
    and "snapshots_in_progress state' = snapshots_in_progress state"
    and "shard_in_flight state' = shard_in_flight state"
    and "\<not> set_safe_generation state state'"
  shows "init_statuses_recorded state'"
    and "shard_records_listed state'"
    and "reported_statuses_sound state'"
proof -
  from assms(2) have recorded: "init_statuses_recorded state"
    and records: "shard_records_listed state"
    and reported: "reported_statuses_sound state"
    by (simp_all add: shard_generation_invariant_def)
  note effect = system_step_blob_effect[OF assms(1,3)]
  have safe: "safe_data state' = safe_data state" by (rule effect(4)[OF assms(6)])
  show "init_statuses_recorded state'"
    using recorded safe assms(4) by (simp add: init_statuses_recorded_def)
  show "shard_records_listed state'"
    unfolding shard_records_listed_def
  proof (intro allI impI)
    fix key operation
    assume in_flight': "shard_in_flight state' key = Some operation"
    with assms(5) have in_flight: "shard_in_flight state key = Some operation" by simp
    with records have old: "shard_record_listed state operation"
      by (cases key) (simp add: shard_records_listed_def)
    from in_flight have generation_blobs: "shard_record_generation_blobs operation \<subseteq> protected_blobs state"
      by (intro protected_blobs_shard_record) (auto simp: ranI)
    show "shard_record_listed state' operation"
    proof (cases operation)
      case (Read_shard_generation snapshot index shard previous)
      with old assms(4) show ?thesis by simp
    next
      case (Write_shard_generation_blob snapshot index shard history)
      with old safe shard_snapshots_listed_keeps_read_blobs[OF _ effect(1)]
      show ?thesis by simp
    next
      case (Write_data_blobs snapshot index shard new files outstanding)
      with old obtain listed where
        content: "blob_store state (Shard_generation_blob index shard new)
                  = Some (Shard_generation_content listed)"
        and files: "files \<subseteq> listed"
        and lower: "shard_snapshots_listed (blob_store state) (safe_data state) index shard listed"
        by auto
      from generation_blobs Write_data_blobs
      have "Shard_generation_blob index shard new \<in> protected_blobs state" by auto
      from effect(3)[OF this] content have "blob_store state' (Shard_generation_blob index shard new)
                                            = Some (Shard_generation_content listed)" by simp
      with Write_data_blobs files safe shard_snapshots_listed_keeps_read_blobs[OF lower effect(1)]
      show ?thesis by auto
    next
      case (Report_shard_generation snapshot index shard new)
      with old have sound: "reported_shard_sound
                                (blob_store state)
                                (safe_data state)
                                snapshot
                                index
                                shard
                                new"
        by simp
      from generation_blobs Report_shard_generation
      have protected: "Shard_generation_blob index shard new \<in> protected_blobs state" by auto
      from sound have present: "blob_store state (Shard_generation_blob index shard new) \<noteq> None"
        by (auto simp: reported_shard_sound_def)
      from reported_shard_sound_step[OF sound effect(1) effect(3)[OF protected present]] safe
        Report_shard_generation show ?thesis by simp
    qed
  qed
  show "reported_statuses_sound state'"
    unfolding reported_statuses_sound_def
  proof (intro allI impI)
    fix snapshot statuses index shard reported_generation
    assume progress': "snapshots_in_progress state' snapshot = Some statuses"
      and success: "statuses (index, shard) = Some (Shard_success reported_generation)"
    from progress' assms(4) have progress: "snapshots_in_progress state snapshot = Some statuses"
      by simp
    from reported progress success have
      "\<exists>uuid. reported_generation = Shard_generation uuid
              \<and> reported_shard_sound (blob_store state) (safe_data state) snapshot index shard uuid"
      unfolding reported_statuses_sound_def by blast
    then obtain uuid where
      generation: "reported_generation = Shard_generation uuid"
      and sound: "reported_shard_sound
                      (blob_store state)
                      (safe_data state)
                      snapshot
                      index
                      shard
                      uuid"
      by blast
    have "Shard_generation_blob index shard uuid \<in> protected_blobs state"
    proof -
      from progress have "statuses \<in> ran (snapshots_in_progress state)" by (auto simp: ranI)
      from protected_blobs_status[OF this] success generation
      show ?thesis
        by (auto simp: status_generation_blobs_def)
    qed
    moreover from sound have "blob_store state (Shard_generation_blob index shard uuid) \<noteq> None"
      by (auto simp: reported_shard_sound_def)
    ultimately have "blob_store state' (Shard_generation_blob index shard uuid)
                     = blob_store state (Shard_generation_blob index shard uuid)"
      by (rule effect(3))
    from reported_shard_sound_step[OF sound effect(1) this] safe generation
    show "\<exists>uuid. reported_generation = Shard_generation uuid
                 \<and> reported_shard_sound
                       (blob_store state')
                       (safe_data state')
                       snapshot
                       index
                       shard
                       uuid"
      by auto
  qed
qed

text \<open>
  The data the root-blob protocol is writing stays sound under a step that does not change the
  data: the blobs it names are protected from removal in the sense above, and the UUIDs only grow.
\<close>

lemma operation_clause_step:
  assumes "base_invariant state"
    and "shard_generation_invariant state"
    and "system_step state state'"
    and "\<And>snapshot protocol repository_data.
           in_flight state' = Some (Write_index_gen snapshot protocol)
           \<Longrightarrow> operation_repository_data protocol = Some repository_data
           \<Longrightarrow> \<exists>snapshot0 protocol0.
                 in_flight state = Some (Write_index_gen snapshot0 protocol0)
                 \<and> operation_repository_data protocol0 = Some repository_data"
  shows "operation_data_sound state'"
proof -
  from assms(2) have sound: "operation_data_sound state"
    by (simp add: shard_generation_invariant_def)
  note effect = system_step_blob_effect[OF assms(1,3)]
  show ?thesis
    unfolding operation_data_sound_def
  proof (intro allI impI)
    fix operation
    assume in_flight': "in_flight state' = Some operation"
    show "finalize_data_sound state' operation"
    proof (cases operation)
      case (Get_repository_data snapshot generations expected)
      then show ?thesis by simp
    next
      case (Write_metadata_blobs snapshot generations expected existing metas outstanding)
      then show ?thesis by simp
    next
      case (Write_index_gen snapshot protocol)
      show ?thesis
        unfolding Write_index_gen finalize_data_sound.simps
      proof (intro allI impI)
        fix repository_data
        assume data: "operation_repository_data protocol = Some repository_data"
        from assms(4)[OF in_flight'[unfolded Write_index_gen] data]
        obtain snapshot0 protocol0 where
          old: "in_flight state = Some (Write_index_gen snapshot0 protocol0)"
          and old_data: "operation_repository_data protocol0 = Some repository_data"
          by blast
        from sound old have "finalize_data_sound state (Write_index_gen snapshot0 protocol0)"
          by (simp add: operation_data_sound_def)
        with old_data have old_sound: "data_shard_generations_sound (blob_store state) repository_data"
          and old_used: "data_uuids_used (used_uuids state) repository_data"
          by simp_all
        show "data_shard_generations_sound (blob_store state') repository_data
              \<and> data_uuids_used (used_uuids state') repository_data"
          using data_shard_generations_sound_step[OF old_sound old_used effect(1) effect(2)]
            data_uuids_used_mono[OF old_used system_step_used_uuids_grow[OF assms(3)]]
          by simp
      qed
    qed
  qed
qed

text \<open>
  The steps that change none of the shard records, the statuses and the history of the root blobs,
  and do not move the safe generation, preserve the invariant. They differ in what they do to the
  master's finalize.
\<close>

lemma shard_generation_invariant_frame:
  assumes "base_invariant state"
    and "shard_generation_invariant state"
    and "system_step state state'"
    and "written_repository_data state' = written_repository_data state"
    and "snapshots_in_progress state' = snapshots_in_progress state"
    and "shard_in_flight state' = shard_in_flight state"
    and "\<not> set_safe_generation state state'"
    and "\<And>snapshot protocol repository_data.
           in_flight state' = Some (Write_index_gen snapshot protocol)
           \<Longrightarrow> operation_repository_data protocol = Some repository_data
           \<Longrightarrow> \<exists>snapshot0 protocol0.
                 in_flight state = Some (Write_index_gen snapshot0 protocol0)
                 \<and> operation_repository_data protocol0 = Some repository_data"
  shows "shard_generation_invariant state'"
  using written_clauses_frame[OF assms(1,2,3,4)] status_clauses_frame[OF assms(1,2,3,5,6,7)]
    operation_clause_step[OF assms(1,2,3,8)]
  by (simp add: shard_generation_invariant_def)

lemma set_safe_generation_in_flight:
  assumes "set_safe_generation state state'"
  obtains snapshot repository_data expected new where
    "in_flight state = Some (Write_index_gen snapshot
                               (Set_safe_generation repository_data expected new))"
    and "in_flight state' = None"
  using assms by (auto simp: set_safe_generation_def)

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

end
