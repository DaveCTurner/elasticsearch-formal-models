theory Shard_Generation_Frames
  imports Shard_Generation_Steps
begin

section \<open>Frames for the preservation of the sound shard generation invariant\<close>

text \<open>
  The lemmas the preservation lemmas of @{const shard_generation_invariant} share: transferring
  soundness to a later store, and the preservation of each clause by a step that leaves its
  subject alone. The clauses are inclusions throughout: no lemma here, and none before it in this
  family, needs a shard generation blob to list exactly the files of the data's snapshots.
\<close>

subsection \<open>Transferring soundness to a later store\<close>

text \<open>
  The blobs the clauses name are shard-level @{text "snap-"} blobs and data blobs, which a step never
  changes or removes once present, and shard generation blobs, which the earlier lemmas treat
  separately.
\<close>

lemma shard_snapshots_listed_keeps_read_blobs:
  assumes "shard_snapshots_listed repository_store repository_data index shard entries"
    and "store_keeps_read_blobs repository_store repository_store'"
  shows "shard_snapshots_listed repository_store' repository_data index shard entries"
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
  then obtain entries where
    content: "repository_store (Shard_generation_blob index shard uuid)
              = Some (Shard_generation_content entries)"
    and lower: "shard_snapshots_listed repository_store repository_data index shard entries"
    and danger: "stored_data_blobs index shard (listed_files entries) \<subseteq> present_blobs repository_store"
    and names: "shard_names_recorded repository_data index shard entries"
    by (auto simp: shard_generation_sound_def)
  from content same have "repository_store' (Shard_generation_blob index shard uuid)
                          = Some (Shard_generation_content entries)" by simp
  with shard_snapshots_listed_keeps_read_blobs[OF lower assms(3)]
    stored_data_blobs_present_keeps_read_blobs[OF danger assms(3)] names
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
  from assms(1) obtain entries files where
    content: "repository_store (Shard_generation_blob index shard uuid)
              = Some (Shard_generation_content entries)"
    and snap: "repository_store (Shard_snapshot_blob index shard snapshot)
               = Some (Shard_snapshot_content files)"
    and files: "entry_includes entries (snapshot_name_of snapshot) files"
    and lower: "shard_snapshots_listed repository_store repository_data index shard entries"
    and names: "shard_names_recorded
                    repository_data
                    index
                    shard
                    (entries(snapshot_name_of snapshot := None))"
    by (auto simp: reported_shard_sound_def)
  from snap assms(2) have "repository_store' (Shard_snapshot_blob index shard snapshot)
                           = Some (Shard_snapshot_content files)"
    by (simp add: store_keeps_read_blobs_def)
  with content assms(3) files names shard_snapshots_listed_keeps_read_blobs[OF lower assms(2)]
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
  A shard record that a step leaves in place, and whose subject (the statuses and the data of the
  safe generation) the step leaves as it was, keeps its clause: the generation blob it names is
  protected, so no step removes or changes it.
\<close>

lemma shard_record_listed_transfer:
  assumes "base_invariant state"
    and "system_step state state'"
    and "operation \<in> ran (shard_in_flight state)"
    and "shard_record_listed state operation"
    and "snapshots_in_progress state' = snapshots_in_progress state"
    and "safe_data state' = safe_data state"
  shows "shard_record_listed state' operation"
proof -
  note effect = system_step_blob_effect[OF assms(1,2)]
  from assms(3) have generation_blobs: "shard_record_generation_blobs operation \<subseteq> protected_blobs state"
    by (rule protected_blobs_shard_record)
  show ?thesis
  proof (cases operation)
    case (Read_shard_generation snapshot index shard previous)
    with assms(4,5) show ?thesis by simp
  next
    case (Write_shard_generation_blob snapshot index shard history)
    with assms(4,6) shard_snapshots_listed_keeps_read_blobs[OF _ effect(1)]
    show ?thesis by simp
  next
    case (Write_data_blobs snapshot index shard new files outstanding)
    with assms(4) obtain entries where
      content: "blob_store state (Shard_generation_blob index shard new)
                = Some (Shard_generation_content entries)"
      and files: "entry_includes entries (snapshot_name_of snapshot) files"
      and lower: "shard_snapshots_listed (blob_store state) (safe_data state) index shard entries"
      and names: "shard_names_recorded
                      (safe_data state)
                      index
                      shard
                      (entries(snapshot_name_of snapshot := None))"
      by auto
    from generation_blobs Write_data_blobs
    have "Shard_generation_blob index shard new \<in> protected_blobs state" by auto
    from effect(3)[OF this] content have "blob_store state' (Shard_generation_blob index shard new)
                                          = Some (Shard_generation_content entries)" by simp
    with Write_data_blobs files names assms(6) shard_snapshots_listed_keeps_read_blobs[OF lower effect(1)]
    show ?thesis by auto
  next
    case (Report_shard_generation snapshot index shard new)
    with assms(4) have sound: "reported_shard_sound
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
    from reported_shard_sound_step[OF sound effect(1) effect(3)[OF protected present]] assms(6)
      Report_shard_generation show ?thesis by simp
  qed
qed

text \<open>The same for a status that has reported success and is left in place.\<close>

lemma reported_status_transfer:
  assumes "base_invariant state"
    and "system_step state state'"
    and "snapshots_in_progress state snapshot = Some statuses"
    and "statuses (index, shard) = Some (Shard_success reported_generation)"
    and "reported_statuses_sound state"
    and "safe_data state' = safe_data state"
  shows "\<exists>uuid. reported_generation = Shard_generation uuid
                \<and> reported_shard_sound
                      (blob_store state')
                      (safe_data state')
                      snapshot
                      index
                      shard
                      uuid"
proof -
  note effect = system_step_blob_effect[OF assms(1,2)]
  from assms(5,3,4) have
    "\<exists>uuid. reported_generation = Shard_generation uuid
            \<and> reported_shard_sound (blob_store state) (safe_data state) snapshot index shard uuid"
    unfolding reported_statuses_sound_def by blast
  then obtain uuid where
    generation: "reported_generation = Shard_generation uuid"
    and sound: "reported_shard_sound (blob_store state) (safe_data state) snapshot index shard uuid"
    by blast
  have "Shard_generation_blob index shard uuid \<in> protected_blobs state"
  proof -
    from assms(3) have "statuses \<in> ran (snapshots_in_progress state)" by (auto simp: ranI)
    from protected_blobs_status[OF this] assms(4) generation
    show ?thesis
      by (auto simp: status_generation_blobs_def)
  qed
  moreover from sound have "blob_store state (Shard_generation_blob index shard uuid) \<noteq> None"
    by (auto simp: reported_shard_sound_def)
  ultimately have "blob_store state' (Shard_generation_blob index shard uuid)
                   = blob_store state (Shard_generation_blob index shard uuid)"
    by (rule effect(3))
  from reported_shard_sound_step[OF sound effect(1) this] assms(6) generation
  show ?thesis by auto
qed

text \<open>
  A step that leaves the statuses of the snapshots in progress and the data of the safe generation
  alone, and leaves every shard record but the one at one key alone, preserves the clauses about
  them, once the record at that key has been shown to satisfy its clause. A step that changes no
  record at all can choose any key.
\<close>

lemma status_clauses_shard_step:
  assumes "base_invariant state"
    and "shard_generation_invariant state"
    and "system_step state state'"
    and "snapshots_in_progress state' = snapshots_in_progress state"
    and "\<And>other. other \<noteq> key \<Longrightarrow> shard_in_flight state' other = shard_in_flight state other"
    and "\<not> set_safe_generation state state'"
    and "\<And>operation. shard_in_flight state' key = Some operation
           \<Longrightarrow> shard_record_listed state' operation"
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
    fix other operation
    assume in_flight': "shard_in_flight state' other = Some operation"
    show "shard_record_listed state' operation"
    proof (cases "other = key")
      case True
      with in_flight' assms(7) show ?thesis by simp
    next
      case False
      with in_flight' assms(5) have in_flight: "shard_in_flight state other = Some operation" by simp
      with records have old: "shard_record_listed state operation"
        by (cases other) (simp add: shard_records_listed_def)
      from in_flight have "operation \<in> ran (shard_in_flight state)" by (auto simp: ranI)
      from shard_record_listed_transfer[OF assms(1,3) this old assms(4) safe]
      show ?thesis .
    qed
  qed
  show "reported_statuses_sound state'"
    unfolding reported_statuses_sound_def
  proof (intro allI impI)
    fix snapshot statuses index shard reported_generation
    assume progress': "snapshots_in_progress state' snapshot = Some statuses"
      and success: "statuses (index, shard) = Some (Shard_success reported_generation)"
    from progress' assms(4) have "snapshots_in_progress state snapshot = Some statuses" by simp
    from reported_status_transfer[OF assms(1,3) this success reported safe]
    show "\<exists>uuid. reported_generation = Shard_generation uuid
                 \<and> reported_shard_sound
                       (blob_store state')
                       (safe_data state')
                       snapshot
                       index
                       shard
                       uuid" .
  qed
qed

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
  from assms(2) have records: "shard_records_listed state"
    by (simp add: shard_generation_invariant_def)
  note effect = system_step_blob_effect[OF assms(1,3)]
  have safe: "safe_data state' = safe_data state" by (rule effect(4)[OF assms(6)])
  have listed: "\<And>key operation. shard_in_flight state' key = Some operation
                  \<Longrightarrow> shard_record_listed state' operation"
  proof -
    fix key operation
    assume in_flight': "shard_in_flight state' key = Some operation"
    with assms(5) have in_flight: "shard_in_flight state key = Some operation" by simp
    with records have old: "shard_record_listed state operation"
      by (cases key) (simp add: shard_records_listed_def)
    from in_flight have "operation \<in> ran (shard_in_flight state)" by (auto simp: ranI)
    from shard_record_listed_transfer[OF assms(1,3) this old assms(4) safe]
    show
      "shard_record_listed state' operation" .
  qed
  \<comment> \<open>@{text status_clauses_shard_step} lets one key's record change. No record changes here, so
    any key serves, and the premise about the other keys is the assumption that the records are the
    same.\<close>
  fix unchanged_key :: "index_id \<times> shard_id"
  show "init_statuses_recorded state'"
    "shard_records_listed state'"
    "reported_statuses_sound state'"
    by (rule status_clauses_shard_step[OF assms(1,2,3,4) _ assms(6) listed, of unchanged_key];
        simp add: assms(5))+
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

end
