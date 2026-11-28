theory Shard_Generation_Preservation
  imports Shard_Generation_Master
begin

section \<open>Preservation of the sound shard generation invariant by every step\<close>

text \<open>
  One lemma per rule of the data node and for the start of a snapshot, then the lemma for every
  step. The rules of the data node carry the lower bound from the shard generation blob a snapshot
  reads, through the history it lists, to the blob it writes and reports.
\<close>

subsection \<open>The start of a snapshot and the rules of the data node\<close>

text \<open>
  Starting a snapshot assigns each shard the generation the data of the safe generation records
  for it, which is the clause about the statuses. No snapshot was in progress, so no shard
  snapshot record exists.
\<close>

lemma start_snapshot_preserves_shard_generation_invariant:
  assumes "base_invariant state"
    and "shard_generation_invariant state"
    and "start_snapshot state state'"
  shows "shard_generation_invariant state'"
proof -
  from assms(1) obtain integrity: "integrity_invariant state" by (rule base_invariantE)
  from assms(3) obtain snapshot shards repository_data in_progress' where
    idle: "\<forall>other. snapshots_in_progress state other = None"
    and read: "repository_data_at (blob_store state) (generation (repository_metadata state))
               = Some repository_data"
    and task: "(True, in_progress') =
        create_snapshot_task
            snapshot
            (initial_shard_statuses repository_data shards)
            (snapshots_in_progress state)"
    and state': "state' = state\<lparr>snapshots_in_progress := in_progress'\<rparr>"
    by (auto simp: start_snapshot_def)
  have step: "system_step state state'" using assms(3) by (simp add: system_step_def)
  from task idle have in_progress':
    "in_progress' = (snapshots_in_progress state)
                      (snapshot \<mapsto> initial_shard_statuses repository_data shards)"
    by (simp add: create_snapshot_task_def)
  have safe: "safe_data state' = repository_data"
    using safe_data_read[OF read] by (simp add: state' safe_data_def existing_repository_data_def
        repository_data_at_def)
  have written': "written_repository_data state' = written_repository_data state" by (simp add: state')
  have "operation_data_sound state'"
    by (rule operation_clause_step[OF assms(1,2) step]) (auto simp: state')
  moreover have "init_statuses_recorded state'"
    using in_progress' idle safe
    by (auto simp: init_statuses_recorded_def state' initial_shard_statuses_def
        recorded_shard_generation_def split: if_splits option.splits)
  moreover have "reported_statuses_sound state'"
    using in_progress' idle
    by (auto simp: reported_statuses_sound_def state' initial_shard_statuses_def split: if_splits)
  moreover have "shard_records_listed state'"
  proof -
    have "\<And>key shard_operation. shard_in_flight state key = Some shard_operation \<Longrightarrow> False"
      using shard_record_in_progress[OF integrity] idle by auto
    then show ?thesis by (auto simp: shard_records_listed_def state')
  qed
  ultimately show ?thesis
    using written_clauses_frame[OF assms(1,2) step written']
    by (simp add: shard_generation_invariant_def)
qed

text \<open>
  A rule of the data node that moves one shard record, changes no status and leaves the history
  of the root blobs and the master's record alone preserves the invariant once the moved record
  satisfies its clause.
\<close>

lemma shard_record_step_preserves_shard_generation_invariant:
  assumes "base_invariant state"
    and "shard_generation_invariant state"
    and "system_step state state'"
    and "written_repository_data state' = written_repository_data state"
    and "in_flight state' = in_flight state"
    and "snapshots_in_progress state' = snapshots_in_progress state"
    and "\<And>other. other \<noteq> key \<Longrightarrow> shard_in_flight state' other = shard_in_flight state other"
    and "\<And>operation. shard_in_flight state' key = Some operation
           \<Longrightarrow> shard_record_listed state' operation"
  shows "shard_generation_invariant state'"
proof -
  have not_safe: "\<not> set_safe_generation state state'"
  proof
    assume "set_safe_generation state state'"
    then obtain snapshot repository_data expected new where
      "in_flight state = Some (Write_index_gen snapshot
                                 (Set_safe_generation repository_data expected new))"
      "in_flight state' = None"
      by (rule set_safe_generation_in_flight)
    with assms(5) show False by simp
  qed
  have "operation_data_sound state'"
  proof (rule operation_clause_step[OF assms(1,2,3)])
    fix snapshot protocol repository_data
    assume flight: "in_flight state' = Some (Write_index_gen snapshot protocol)"
      and data: "operation_repository_data protocol = Some repository_data"
    from flight assms(5) have "in_flight state = Some (Write_index_gen snapshot protocol)" by simp
    with data show "\<exists>snapshot0 protocol0.
                      in_flight state = Some (Write_index_gen snapshot0 protocol0)
                      \<and> operation_repository_data protocol0 = Some repository_data"
      by blast
  qed
  with written_clauses_frame[OF assms(1,2,3,4)]
    status_clauses_shard_step[OF assms(1,2,3,6,7) not_safe assms(8)]
  show ?thesis by (simp add: shard_generation_invariant_def)
qed

lemma shard_records_listedD:
  assumes "shard_records_listed state"
    and "shard_in_flight state key = Some operation"
  shows "shard_record_listed state operation"
  using assms by (cases key) (simp add: shard_records_listed_def)

text \<open>
  Adding an entry under a name that no snapshot of the data has keeps the lower bound: the entries
  of the data's snapshots are as they were.
\<close>

lemma shard_snapshots_listed_with_added_snapshot:
  assumes "shard_snapshots_listed repository_store repository_data index shard entries"
    and "name \<notin> snapshot_name_of ` snapshots repository_data"
  shows "shard_snapshots_listed
             repository_store
             repository_data
             index
             shard
             (with_added_snapshot entries name files)"
  using assms
  by (auto simp: shard_snapshots_listed_def entry_includes_def with_added_snapshot_def image_iff)

text \<open>
  A shard of the safe data that records no generation is recorded by no snapshot, and a shard that
  records one has a real generation: the generation a shard is assigned, taken from the new-shard
  marker, means that the data has no generation for it.
\<close>

lemma recorded_new_shard_generation:
  assumes "data_uuids_used used repository_data"
    and "recorded_shard_generation repository_data index shard = New_shard_generation"
  shows "shard_generations repository_data index shard = None"
  using assms
  by (cases "shard_generations repository_data index shard")
    (auto simp: recorded_shard_generation_def data_uuids_used_def)

lemma recorded_shard_generation_uuid:
  assumes "recorded_shard_generation repository_data index shard = Shard_generation uuid"
  shows "shard_generations repository_data index shard = Some (Shard_generation uuid)"
  using assms
  by (cases "shard_generations repository_data index shard")
    (auto simp: recorded_shard_generation_def)

lemma start_snapshot_shard_preserves_shard_generation_invariant:
  assumes "base_invariant state"
    and "shard_generation_invariant state"
    and "start_snapshot_shard state state'"
  shows "shard_generation_invariant state'"
proof -
  from assms(2) have written: "written_data_uuids_used state"
    and recorded: "init_statuses_recorded state"
    by (simp_all add: shard_generation_invariant_def)
  from assms(3) obtain snapshot index shard statuses previous where
    unstarted: "shard_in_flight state (index, shard) = None"
    and progress: "snapshots_in_progress state snapshot = Some statuses"
    and init: "statuses (index, shard) = Some (Shard_init previous)"
    and state': "state' = state\<lparr>
      shard_in_flight := (shard_in_flight state)
                           ((index, shard) \<mapsto> initial_shard_position snapshot index shard previous)
    \<rparr>"
    by (auto simp: start_snapshot_shard_def)
  have step: "system_step state state'" using assms(3) by (simp add: system_step_def)
  have safe: "safe_data state' = safe_data state" by (simp add: state' safe_data_def)
  from recorded progress init have previous: "previous = recorded_shard_generation
                                                             (safe_data state)
                                                             index
                                                             shard"
    by (auto simp: init_statuses_recorded_def)
  show ?thesis
  proof (rule shard_record_step_preserves_shard_generation_invariant[OF assms(1,2) step _ _ _ _ _,
        of "(index, shard)"])
    show "written_repository_data state' = written_repository_data state" by (simp add: state')
    show "in_flight state' = in_flight state" by (simp add: state')
    show "snapshots_in_progress state' = snapshots_in_progress state" by (simp add: state')
    show "\<And>other. other \<noteq> (index, shard) \<Longrightarrow> shard_in_flight state' other = shard_in_flight state other"
      by (simp add: state')
    fix operation
    assume "shard_in_flight state' (index, shard) = Some operation"
    with state' have operation: "operation = initial_shard_position snapshot index shard previous"
      by simp
    show "shard_record_listed state' operation"
    proof (cases previous)
      case New_shard_generation
      with previous have "recorded_shard_generation (safe_data state) index shard = New_shard_generation"
        by simp
      from recorded_new_shard_generation[OF safe_data_uuids_used[OF assms(1) written] this]
      have none: "shard_generations (safe_data state) index shard = None" .
      from shard_snapshots_listed_new[OF safe_data_consistent_state[OF assms(1)] none,
          of "blob_store state"]
      show ?thesis
        using operation New_shard_generation safe by (simp add: state')
    next
      case (Shard_generation uuid)
      with operation progress init show ?thesis by (auto simp: state')
    qed
  qed
qed

lemma read_shard_generation_preserves_shard_generation_invariant:
  assumes "base_invariant state"
    and "shard_generation_invariant state"
    and "read_shard_generation state state'"
  shows "shard_generation_invariant state'"
proof -
  from assms(2) have written: "written_shard_generations_sound state"
    and recorded: "init_statuses_recorded state"
    and records: "shard_records_listed state"
    by (simp_all add: shard_generation_invariant_def)
  from assms(3) obtain snapshot index shard previous history repository_store' where
    in_flight: "shard_in_flight state (index, shard) = Some (Read_shard_generation
                                                                 snapshot
                                                                 index
                                                                 shard
                                                                 previous)"
    and read: "(Blob_content (Shard_generation_content history), repository_store') \<in>
        read_blob (Shard_generation_blob index shard previous) (blob_store state)"
    and state': "state' = state\<lparr>
      blob_store      := repository_store',
      shard_in_flight := (shard_in_flight state)
                           ((index, shard) \<mapsto> Write_shard_generation_blob
                                                 snapshot
                                                 index
                                                 shard
                                                 history)
    \<rparr>"
    by (auto simp: read_shard_generation_def)
  have step: "system_step state state'" using assms(3) by (simp add: system_step_def)
  from read have store': "repository_store' = blob_store state"
    and content: "blob_store state (Shard_generation_blob index shard previous)
                  = Some (Shard_generation_content history)"
    by (auto simp: read_blob_def split: option.splits)
  have safe: "safe_data state' = safe_data state" by (simp add: state' safe_data_def store')
  from shard_records_listedD[OF records in_flight]
  obtain statuses where
    progress: "snapshots_in_progress state snapshot = Some statuses"
    and init: "statuses (index, shard) = Some (Shard_init (Shard_generation previous))"
    by auto
  from recorded progress init have "Shard_generation previous
                                    = recorded_shard_generation (safe_data state) index shard"
    by (auto simp: init_statuses_recorded_def)
  from recorded_shard_generation_uuid[OF this[symmetric]]
  have
    "shard_generations (safe_data state) index shard = Some (Shard_generation previous)" .
  from safe_data_sound[OF assms(1) written] this content
  have
    "shard_generation_sound (blob_store state) (safe_data state) index shard previous"
    by (simp add: data_shard_generations_sound_def)
  with content have lower: "shard_snapshots_listed
                                (blob_store state)
                                (safe_data state)
                                index
                                shard
                                history
                            \<and> shard_names_recorded (safe_data state) index shard history"
    by (auto simp: shard_generation_sound_def)
  show ?thesis
  proof (rule shard_record_step_preserves_shard_generation_invariant[OF assms(1,2) step _ _ _ _ _,
        of "(index, shard)"])
    show "written_repository_data state' = written_repository_data state" by (simp add: state')
    show "in_flight state' = in_flight state" by (simp add: state')
    show "snapshots_in_progress state' = snapshots_in_progress state" by (simp add: state')
    show "\<And>other. other \<noteq> (index, shard) \<Longrightarrow> shard_in_flight state' other = shard_in_flight state other"
      by (simp add: state')
    fix operation
    assume "shard_in_flight state' (index, shard) = Some operation"
    with state' have "operation = Write_shard_generation_blob snapshot index shard history" by simp
    with lower safe store'
    show "shard_record_listed state' operation" by (simp add: state')
  qed
qed

text \<open>
  The data node's local check of @{text snapshotShard} that the history already holds the snapshot's
  name (@{text "BlobStoreRepository.java:3586"}, which aborts the shard snapshot) never fails: the
  names of the history's entries are names of snapshots the data records, and the snapshot in
  progress has a name that no snapshot of the data has. The rule @{const write_shard_generation_blob}
  therefore needs no such guard.
\<close>

lemma write_shard_generation_blob_name_unused:
  assumes "base_invariant state"
    and "shard_generation_invariant state"
    and "shard_in_flight state key = Some (Write_shard_generation_blob snapshot index shard history)"
  shows "history (snapshot_name_of snapshot) = None"
proof (rule ccontr)
  assume "history (snapshot_name_of snapshot) \<noteq> None"
  from assms(2) have records: "shard_records_listed state"
    by (simp add: shard_generation_invariant_def)
  from shard_records_listedD[OF records assms(3)]
  have "shard_names_recorded (safe_data state) index shard history" by simp
  with \<open>history (snapshot_name_of snapshot) \<noteq> None\<close>
  obtain other where
    "other \<in> snapshots (safe_data state)" "snapshot_name_of other = snapshot_name_of snapshot"
    by (auto simp: shard_names_recorded_def)
  moreover from shard_record_name_unused[OF assms(1,3), of snapshot index shard]
  have "snapshot_name_of snapshot \<notin> snapshot_name_of ` snapshots (safe_data state)" by simp
  ultimately show False by (auto simp: image_iff)
qed

text \<open>
  The new shard generation blob lists the history and the files of the snapshot, so it lists
  every file the history listed, and with it every file of the data's snapshots of the shard.
  This is where the lower bound is carried from the old blob to the new.
\<close>

lemma write_shard_generation_blob_preserves_shard_generation_invariant:
  assumes "base_invariant state"
    and "shard_generation_invariant state"
    and "write_shard_generation_blob state state'"
  shows "shard_generation_invariant state'"
proof -
  from assms(2) have records: "shard_records_listed state"
    by (simp add: shard_generation_invariant_def)
  from assms(3) obtain snapshot index shard history new reused new_files response repository_store' where
    in_flight: "shard_in_flight state (index, shard) = Some (Write_shard_generation_blob
                                                                 snapshot
                                                                 index
                                                                 shard
                                                                 history)"
    and written: "(response, repository_store') \<in>
        write_blob
            False
            (Shard_generation_blob index shard new)
            (Shard_generation_content (with_added_snapshot
                                           history
                                           (snapshot_name_of snapshot)
                                           (reused \<union> new_files)))
            (blob_store state)"
    and state': "state' = state\<lparr>
      blob_store       := repository_store',
      shard_in_flight  := (shard_in_flight state)
                            ((index, shard) \<mapsto> Write_data_blobs
                                                  snapshot
                                                  index
                                                  shard
                                                  new
                                                  (reused \<union> new_files)
                                                  {uuid. Stored_file uuid \<in> new_files}),
      blob_overwritten := (blob_overwritten state
                           \<or> blob_store state (Shard_generation_blob index shard new) \<noteq> None),
      used_uuids       := used_uuids state \<union> insert new (data_file_uuid ` new_files)
    \<rparr>"
    by (auto simp: write_shard_generation_blob_def)
  have step: "system_step state state'" using assms(3) by (simp add: system_step_def)
  note effect = system_step_blob_effect[OF assms(1) step]
  from shard_records_listedD[OF records in_flight]
  have both: "shard_snapshots_listed (blob_store state) (safe_data state) index shard history
              \<and> shard_names_recorded (safe_data state) index shard history"
    by simp
  then have lower: "shard_snapshots_listed (blob_store state) (safe_data state) index shard history"
    and history_names: "shard_names_recorded (safe_data state) index shard history"
    by simp_all
  from shard_record_name_unused[OF assms(1) in_flight, of snapshot index shard]
  have name_unused: "snapshot_name_of snapshot \<notin> snapshot_name_of ` snapshots (safe_data state)"
    by simp
  from write_blob_overwrite[OF written] have store': "blob_store state' = (blob_store state)
        (Shard_generation_blob index shard new \<mapsto> Shard_generation_content (with_added_snapshot
                                                                               history
                                                                               (snapshot_name_of snapshot)
                                                                               (reused \<union> new_files)))"
    by (simp add: state')
  have not_safe: "\<not> set_safe_generation state state'"
  proof
    assume "set_safe_generation state state'"
    then obtain snapshot0 repository_data expected new0 where
      "in_flight state = Some (Write_index_gen snapshot0
                                 (Set_safe_generation repository_data expected new0))"
      "in_flight state' = None"
      by (rule set_safe_generation_in_flight)
    then show False by (simp add: state')
  qed
  have safe: "safe_data state' = safe_data state" by (rule effect(4)[OF not_safe])
  show ?thesis
  proof (rule shard_record_step_preserves_shard_generation_invariant[OF assms(1,2) step _ _ _ _ _,
        of "(index, shard)"])
    show "written_repository_data state' = written_repository_data state" by (simp add: state')
    show "in_flight state' = in_flight state" by (simp add: state')
    show "snapshots_in_progress state' = snapshots_in_progress state" by (simp add: state')
    show "\<And>other. other \<noteq> (index, shard) \<Longrightarrow> shard_in_flight state' other = shard_in_flight state other"
      by (simp add: state')
    fix operation
    assume "shard_in_flight state' (index, shard) = Some operation"
    with state' have operation: "operation = Write_data_blobs
                                                 snapshot
                                                 index
                                                 shard
                                                 new
                                                 (reused \<union> new_files)
                                                 {uuid. Stored_file uuid \<in> new_files}"
      by simp
    from shard_snapshots_listed_keeps_read_blobs[OF lower effect(1)]
    have "shard_snapshots_listed (blob_store state') (safe_data state') index shard history"
      by (simp add: safe)
    from shard_snapshots_listed_with_added_snapshot[OF this, of "snapshot_name_of snapshot"
        "reused \<union> new_files"] name_unused safe
    have "shard_snapshots_listed
              (blob_store state')
              (safe_data state')
              index
              shard
              (with_added_snapshot history (snapshot_name_of snapshot) (reused \<union> new_files))"
      by simp
    moreover have "blob_store state' (Shard_generation_blob index shard new)
                   = Some (Shard_generation_content (with_added_snapshot
                                                         history
                                                         (snapshot_name_of snapshot)
                                                         (reused \<union> new_files)))"
      by (simp add: store')
    moreover have "shard_names_recorded
                       (safe_data state')
                       index
                       shard
                       ((with_added_snapshot
                             history
                             (snapshot_name_of snapshot)
                             (reused \<union> new_files))
                          (snapshot_name_of snapshot := None))"
      using history_names safe
      by (simp add: shard_names_recorded_def with_added_snapshot_def fun_upd_apply)
    moreover have "entry_includes
                       (with_added_snapshot history (snapshot_name_of snapshot) (reused \<union> new_files))
                       (snapshot_name_of snapshot)
                       (reused \<union> new_files)"
      by (simp add: entry_includes_def with_added_snapshot_def)
    ultimately show "shard_record_listed state' operation"
      unfolding operation shard_record_listed.simps by blast
  qed
qed

lemma write_data_blob_preserves_shard_generation_invariant:
  assumes "base_invariant state"
    and "shard_generation_invariant state"
    and "write_data_blob state state'"
  shows "shard_generation_invariant state'"
proof -
  from assms(2) have records: "shard_records_listed state"
    by (simp add: shard_generation_invariant_def)
  from assms(3) obtain snapshot index shard new files outstanding uuid response repository_store' where
    in_flight: "shard_in_flight state (index, shard) = Some (Write_data_blobs
                                                                 snapshot
                                                                 index
                                                                 shard
                                                                 new
                                                                 files
                                                                 outstanding)"
    and state': "state' = state\<lparr>
      blob_store       := repository_store',
      shard_in_flight  := (shard_in_flight state)
                            ((index, shard) \<mapsto> Write_data_blobs
                                                  snapshot
                                                  index
                                                  shard
                                                  new
                                                  files
                                                  (outstanding - {uuid})),
      blob_overwritten := (blob_overwritten state
                           \<or> blob_store state (Data_blob index shard uuid) \<noteq> None)
    \<rparr>"
    by (auto simp: write_data_blob_def)
  have step: "system_step state state'" using assms(3) by (simp add: system_step_def)
  have not_safe: "\<not> set_safe_generation state state'"
  proof
    assume "set_safe_generation state state'"
    then obtain snapshot0 repository_data expected new0 where
      "in_flight state = Some (Write_index_gen snapshot0
                                 (Set_safe_generation repository_data expected new0))"
      "in_flight state' = None"
      by (rule set_safe_generation_in_flight)
    then show False by (simp add: state')
  qed
  have safe: "safe_data state' = safe_data state"
    by (rule system_step_blob_effect(4)[OF assms(1) step not_safe])
  from shard_records_listedD[OF records in_flight]
  have old:
    "shard_record_listed state (Write_data_blobs snapshot index shard new files outstanding)" .
  have "Write_data_blobs snapshot index shard new files outstanding \<in> ran (shard_in_flight state)"
    using in_flight by (auto simp: ranI)
  from shard_record_listed_transfer[OF assms(1) step this old _ safe] state'
  have transferred: "shard_record_listed state'
        (Write_data_blobs snapshot index shard new files outstanding)" by simp
  show ?thesis
  proof (rule shard_record_step_preserves_shard_generation_invariant[OF assms(1,2) step _ _ _ _ _,
        of "(index, shard)"])
    show "written_repository_data state' = written_repository_data state" by (simp add: state')
    show "in_flight state' = in_flight state" by (simp add: state')
    show "snapshots_in_progress state' = snapshots_in_progress state" by (simp add: state')
    show "\<And>other. other \<noteq> (index, shard) \<Longrightarrow> shard_in_flight state' other = shard_in_flight state other"
      by (simp add: state')
    fix operation
    assume "shard_in_flight state' (index, shard) = Some operation"
    with state' have operation: "operation = Write_data_blobs
                                                 snapshot
                                                 index
                                                 shard
                                                 new
                                                 files
                                                 (outstanding - {uuid})" by simp
    from transferred have "shard_record_listed state'
        (Write_data_blobs snapshot index shard new files (outstanding - {uuid}))" by simp
    with operation show "shard_record_listed state' operation" by simp
  qed
qed

lemma write_shard_snapshot_blob_preserves_shard_generation_invariant:
  assumes "base_invariant state"
    and "shard_generation_invariant state"
    and "write_shard_snapshot_blob state state'"
  shows "shard_generation_invariant state'"
proof -
  from assms(2) have records: "shard_records_listed state"
    by (simp add: shard_generation_invariant_def)
  from assms(3) obtain snapshot index shard new files response repository_store' where
    in_flight: "shard_in_flight state (index, shard) = Some (Write_data_blobs
                                                                 snapshot
                                                                 index
                                                                 shard
                                                                 new
                                                                 files
                                                                 {})"
    and written: "(response, repository_store') \<in>
        write_blob
            False
            (Shard_snapshot_blob index shard snapshot)
            (Shard_snapshot_content files)
            (blob_store state)"
    and state': "state' = state\<lparr>
      blob_store       := repository_store',
      shard_in_flight  := (shard_in_flight state)
                            ((index, shard) \<mapsto> Report_shard_generation snapshot index shard new),
      blob_overwritten := (blob_overwritten state
                           \<or> blob_store state (Shard_snapshot_blob index shard snapshot) \<noteq> None)
    \<rparr>"
    by (auto simp: write_shard_snapshot_blob_def)
  have step: "system_step state state'" using assms(3) by (simp add: system_step_def)
  have not_safe: "\<not> set_safe_generation state state'"
  proof
    assume "set_safe_generation state state'"
    then obtain snapshot0 repository_data expected new0 where
      "in_flight state = Some (Write_index_gen snapshot0
                                 (Set_safe_generation repository_data expected new0))"
      "in_flight state' = None"
      by (rule set_safe_generation_in_flight)
    then show False by (simp add: state')
  qed
  have safe: "safe_data state' = safe_data state"
    by (rule system_step_blob_effect(4)[OF assms(1) step not_safe])
  from shard_records_listedD[OF records in_flight]
  have old:
    "shard_record_listed state (Write_data_blobs snapshot index shard new files {})" .
  have "Write_data_blobs snapshot index shard new files {} \<in> ran (shard_in_flight state)"
    using in_flight by (auto simp: ranI)
  from shard_record_listed_transfer[OF assms(1) step this old _ safe] state'
  have transferred: "shard_record_listed state' (Write_data_blobs snapshot index shard new files {})"
    by simp
  from transferred obtain entries where
    content: "blob_store state' (Shard_generation_blob index shard new)
              = Some (Shard_generation_content entries)"
    and files: "entry_includes entries (snapshot_name_of snapshot) files"
    and lower: "shard_snapshots_listed (blob_store state') (safe_data state') index shard entries"
    and names: "shard_names_recorded
                    (safe_data state')
                    index
                    shard
                    (entries(snapshot_name_of snapshot := None))"
    by auto
  from write_blob_overwrite[OF written] have snap: "blob_store state' (Shard_snapshot_blob
                                                                           index
                                                                           shard
                                                                           snapshot)
                                                    =
                                                     Some (Shard_snapshot_content files)"
    by (simp add: state')
  show ?thesis
  proof (rule shard_record_step_preserves_shard_generation_invariant[OF assms(1,2) step _ _ _ _ _,
        of "(index, shard)"])
    show "written_repository_data state' = written_repository_data state" by (simp add: state')
    show "in_flight state' = in_flight state" by (simp add: state')
    show "snapshots_in_progress state' = snapshots_in_progress state" by (simp add: state')
    show "\<And>other. other \<noteq> (index, shard) \<Longrightarrow> shard_in_flight state' other = shard_in_flight state other"
      by (simp add: state')
    fix operation
    assume "shard_in_flight state' (index, shard) = Some operation"
    with state' have "operation = Report_shard_generation snapshot index shard new" by simp
    with content snap files lower names show "shard_record_listed state' operation"
      by (auto simp: reported_shard_sound_def)
  qed
qed

text \<open>
  The report moves the shard's status to success and removes its record. The reported generation
  is the one the record has made sound, so the status clause holds for it. The other statuses are
  as before, and the records of the other shards keep their clauses: each is about its own shard.
\<close>

lemma report_shard_generation_preserves_shard_generation_invariant:
  assumes "base_invariant state"
    and "shard_generation_invariant state"
    and "report_shard_generation state state'"
  shows "shard_generation_invariant state'"
proof -
  from assms(1) obtain integrity: "integrity_invariant state" by (rule base_invariantE)
  from assms(2) have recorded: "init_statuses_recorded state"
    and records: "shard_records_listed state"
    and reported: "reported_statuses_sound state"
    by (simp_all add: shard_generation_invariant_def)
  from assms(3) obtain snapshot index shard new succeeded in_progress' where
    in_flight: "shard_in_flight state (index, shard) = Some (Report_shard_generation
                                                                 snapshot
                                                                 index
                                                                 shard
                                                                 new)"
    and task: "(succeeded, in_progress') =
        report_shard_success_task
            snapshot
            index
            shard
            (Shard_generation new)
            (snapshots_in_progress state)"
    and state': "state' = state\<lparr>
      snapshots_in_progress := in_progress',
      shard_in_flight       := (shard_in_flight state)((index, shard) := None)
    \<rparr>"
    by (auto simp: report_shard_generation_def)
  have step: "system_step state state'" using assms(3) by (simp add: system_step_def)
  from integrity have shard_integrity: "shard_snapshot_integrity state"
    by (simp add: integrity_invariant_def)
  from shard_snapshot_integrity_pending_in_flight[OF shard_integrity in_flight, of snapshot index shard]
  obtain statuses previous where
    progress: "snapshots_in_progress state snapshot = Some statuses"
    and init: "statuses (index, shard) = Some (Shard_init previous)"
    by (auto simp: shard_pending_def)
  from task progress init have in_progress':
    "in_progress' = (snapshots_in_progress state)
                      (snapshot \<mapsto> statuses((index, shard) \<mapsto> Shard_success (Shard_generation new)))"
    by (simp add: report_shard_success_task_def)
  have store: "blob_store state' = blob_store state" by (simp add: state')
  have safe: "safe_data state' = safe_data state" by (simp add: state' safe_data_def)
  from shard_records_listedD[OF records in_flight]
  have
    sound: "reported_shard_sound (blob_store state) (safe_data state) snapshot index shard new"
    by simp
  have written': "written_repository_data state' = written_repository_data state" by (simp add: state')
  have "operation_data_sound state'"
  proof (rule operation_clause_step[OF assms(1,2) step])
    fix snapshot0 protocol repository_data
    assume "in_flight state' = Some (Write_index_gen snapshot0 protocol)"
      and "operation_repository_data protocol = Some repository_data"
    then show "\<exists>snapshot1 protocol1.
                 in_flight state = Some (Write_index_gen snapshot1 protocol1)
                 \<and> operation_repository_data protocol1 = Some repository_data"
      by (auto simp: state')
  qed
  moreover have "init_statuses_recorded state'"
    unfolding init_statuses_recorded_def
  proof (intro allI impI)
    fix other other_statuses other_index other_shard other_previous
    assume other: "snapshots_in_progress state' other = Some other_statuses"
      and other_init: "other_statuses (other_index, other_shard) = Some (Shard_init other_previous)"
    show "other_previous = recorded_shard_generation (safe_data state') other_index other_shard"
    proof (cases "other = snapshot")
      case True
      with other in_progress' state' have
        "other_statuses = statuses((index, shard) \<mapsto> Shard_success (Shard_generation new))" by simp
      with other_init have "statuses (other_index, other_shard) = Some (Shard_init other_previous)"
        by (auto split: if_splits)
      with recorded progress True show ?thesis
        by (auto simp: init_statuses_recorded_def safe)
    next
      case False
      with other in_progress' state' have "snapshots_in_progress state other = Some other_statuses"
        by simp
      with recorded other_init show ?thesis by (auto simp: init_statuses_recorded_def safe)
    qed
  qed
  moreover have "reported_statuses_sound state'"
    unfolding reported_statuses_sound_def
  proof (intro allI impI)
    fix other other_statuses other_index other_shard reported_generation
    assume other: "snapshots_in_progress state' other = Some other_statuses"
      and other_success: "other_statuses (other_index, other_shard)
                          = Some (Shard_success reported_generation)"
    show "\<exists>uuid. reported_generation = Shard_generation uuid
                 \<and> reported_shard_sound
                       (blob_store state')
                       (safe_data state')
                       other
                       other_index
                       other_shard
                       uuid"
    proof (cases "other = snapshot")
      case True
      with other in_progress' state' have other_statuses:
        "other_statuses = statuses((index, shard) \<mapsto> Shard_success (Shard_generation new))" by simp
      show ?thesis
      proof (cases "(other_index, other_shard) = (index, shard)")
        case True
        with other_statuses other_success have "reported_generation = Shard_generation new" by simp
        with sound store safe \<open>other = snapshot\<close> True
        show ?thesis by auto
      next
        case False
        with other_statuses other_success have
          "statuses (other_index, other_shard) = Some (Shard_success reported_generation)"
          by (auto split: if_splits)
        from reported progress this \<open>other = snapshot\<close>
        show ?thesis
          unfolding reported_statuses_sound_def by (auto simp: store safe)
      qed
    next
      case False
      with other in_progress' state' have "snapshots_in_progress state other = Some other_statuses"
        by simp
      from reported this other_success show ?thesis
        unfolding reported_statuses_sound_def by (auto simp: store safe)
    qed
  qed
  moreover have "shard_records_listed state'"
    unfolding shard_records_listed_def
  proof (intro allI impI)
    fix key shard_operation
    assume in_flight': "shard_in_flight state' key = Some shard_operation"
    then have key: "key \<noteq> (index, shard)" and in_flight_old: "shard_in_flight state key = Some shard_operation"
      by (auto simp: state' split: if_splits)
    from shard_records_listedD[OF records in_flight_old]
    have old: "shard_record_listed state shard_operation" .
    show "shard_record_listed state' shard_operation"
    proof (cases shard_operation)
      case (Read_shard_generation other other_index other_shard other_previous)
      with old obtain other_statuses where
        other: "snapshots_in_progress state other = Some other_statuses"
        and other_init: "other_statuses (other_index, other_shard)
                         = Some (Shard_init (Shard_generation other_previous))"
        by auto
      from shard_snapshot_integrity_at_in_flight[OF shard_integrity in_flight_old] Read_shard_generation
      have "key = (other_index, other_shard)"
        by (auto simp: shard_snapshot_integrity_at_def dest: shard_record_own_shard_key)
      with key have different: "(other_index, other_shard) \<noteq> (index, shard)" by simp
      show ?thesis
      proof (cases "other = snapshot")
        case True
        with other progress have "other_statuses = statuses" by simp
        with other_init different True Read_shard_generation in_progress' state'
        show ?thesis by simp
      next
        case False
        with other Read_shard_generation other_init in_progress' state'
        show ?thesis by simp
      qed
    next
      case (Write_shard_generation_blob other other_index other_shard history)
      with old store safe show ?thesis by simp
    next
      case (Write_data_blobs other other_index other_shard other_new files outstanding)
      with old store safe show ?thesis by simp
    next
      case (Report_shard_generation other other_index other_shard other_new)
      with old store safe show ?thesis by simp
    qed
  qed
  ultimately show ?thesis
    using written_clauses_frame[OF assms(1,2) step written']
    by (simp add: shard_generation_invariant_def)
qed

subsection \<open>Preservation by every step\<close>

theorem system_step_preserves_shard_generation_invariant:
  assumes "base_invariant state"
    and "shard_generation_invariant state"
    and "system_step state state'"
  shows "shard_generation_invariant state'"
  using assms(3) unfolding system_step_def
  by (blast intro:
      start_snapshot_preserves_shard_generation_invariant[OF assms(1,2)]
      start_snapshot_shard_preserves_shard_generation_invariant[OF assms(1,2)]
      read_shard_generation_preserves_shard_generation_invariant[OF assms(1,2)]
      write_shard_generation_blob_preserves_shard_generation_invariant[OF assms(1,2)]
      write_data_blob_preserves_shard_generation_invariant[OF assms(1,2)]
      write_shard_snapshot_blob_preserves_shard_generation_invariant[OF assms(1,2)]
      report_shard_generation_preserves_shard_generation_invariant[OF assms(1,2)]
      start_finalize_snapshot_preserves_shard_generation_invariant[OF assms(1,2)]
      get_repository_data_preserves_shard_generation_invariant[OF assms(1,2)]
      write_metadata_blob_preserves_shard_generation_invariant[OF assms(1,2)]
      start_write_index_gen_preserves_shard_generation_invariant[OF assms(1,2)]
      set_pending_generation_preserves_shard_generation_invariant[OF assms(1,2)]
      ensure_safe_generation_exists_preserves_shard_generation_invariant[OF assms(1,2)]
      mark_repo_corrupted_preserves_shard_generation_invariant[OF assms(1,2)]
      write_index_blob_preserves_shard_generation_invariant[OF assms(1,2)]
      set_safe_generation_preserves_shard_generation_invariant[OF assms(1,2)]
      delete_old_metadata_blob_preserves_shard_generation_invariant[OF assms(1,2)]
      restore_step_preserves_shard_generation_invariant[OF assms(1,2)])

end
