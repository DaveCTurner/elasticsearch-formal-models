theory Protection_Data_Node
  imports Protection_Invariants
begin

section \<open>Protection under the rules of a snapshot and of the data node\<close>

text \<open>
  The clauses of @{text protection_invariant} are preserved by the start of a snapshot and by the rules of
  @{text snapshotShard} and the data node's report.
\<close>

text \<open>
  The start of a snapshot: its shards are assigned the generations the data of the safe generation
  records, which that data's references already protect.
\<close>

lemma start_snapshot_preserves_protection_invariant:
  assumes "protection_invariant state"
    and "start_snapshot state state'"
  shows "protection_invariant state'"
proof -
  from assms(2) obtain snapshot shards repository_data in_progress' where
    read: "repository_data_at (blob_store state) (generation (repository_metadata state))
           = Some repository_data"
    and task: "(True, in_progress') = create_snapshot_task
                                          snapshot
                                          (initial_shard_statuses repository_data shards)
                                          (snapshots_in_progress state)"
    and state': "state' = state\<lparr>snapshots_in_progress := in_progress'\<rparr>"
    by (auto simp: start_snapshot_def)
  from task have in_progress': "in_progress'
      = (snapshots_in_progress state)(snapshot \<mapsto> initial_shard_statuses repository_data shards)"
    by (auto simp: create_snapshot_task_def split: if_splits)
  have initial: "status_generation_blobs (initial_shard_statuses repository_data shards)
                 \<subseteq> protected_blobs state"
  proof -
    have "status_generation_blobs (initial_shard_statuses repository_data shards)
          \<subseteq> referenced_blobs repository_data"
      by (auto simp: status_generation_blobs_def initial_shard_statuses_def referenced_blobs_def
          shard_generation_blobs_def split: if_splits option.splits)
    with read protected_blobs_referenced[of state]
    show ?thesis
      by (auto simp: existing_repository_data_def)
  qed
  have subset: "protected_blobs state' \<subseteq> protected_blobs state \<union> {}"
  proof (rule protected_blobs_subset)
    show "blob_store state' (Index_generation_blob (generation (repository_metadata state)))
          = blob_store state (Index_generation_blob (generation (repository_metadata state)))"
      using state' by simp
    show "generation (repository_metadata state') = generation (repository_metadata state)"
      using state' by simp
    show "shard_record_generation_blobs shard_record \<subseteq> protected_blobs state \<union> {}"
      if "shard_record \<in> ran (shard_in_flight state')" for shard_record
      by (rule protected_blobs_shard_record_same[OF _ that]) (simp add: state')
    show "status_generation_blobs statuses \<subseteq> protected_blobs state \<union> {}"
      if "statuses \<in> ran (snapshots_in_progress state')" for statuses
    proof -
      from that state' in_progress' have
        "statuses = initial_shard_statuses repository_data shards
         \<or> statuses \<in> ran (snapshots_in_progress state)"
        by (auto dest: ran_update_cases)
      with initial protected_blobs_status show ?thesis by auto
    qed
    show "finalize_protected_blobs operation \<subseteq> protected_blobs state \<union> {}"
      if "in_flight state' = Some operation" for operation
      by (rule protected_blobs_finalize_same[OF _ that]) (simp add: state')
  qed
  from assms(1) show ?thesis
  proof (rule protection_invariant_subset)
    show "protected_blobs state' \<subseteq> protected_blobs state" using subset by simp
  qed (use state' in simp_all)
qed

lemma start_snapshot_shard_preserves_protection_invariant:
  assumes "protection_invariant state"
    and "start_snapshot_shard state state'"
  shows "protection_invariant state'"
proof -
  from assms(2) obtain snapshot index shard statuses previous where
    status: "snapshots_in_progress state snapshot = Some statuses"
    "statuses (index, shard) = Some (Shard_init previous)"
    and state': "state' = state\<lparr>
      shard_in_flight := (shard_in_flight state)
                           ((index, shard) \<mapsto> initial_shard_position snapshot index shard previous)
    \<rparr>"
    by (auto simp: start_snapshot_shard_def)
  have initial: "shard_record_generation_blobs (initial_shard_position snapshot index shard previous)
                 \<subseteq> protected_blobs state"
  proof (cases previous)
    case New_shard_generation
    then show ?thesis by simp
  next
    case (Shard_generation uuid)
    have "Shard_generation_blob index shard uuid \<in> status_generation_blobs statuses"
      using status Shard_generation by (auto simp: status_generation_blobs_def)
    moreover from status(1) have "statuses \<in> ran (snapshots_in_progress state)"
      by (auto simp: ran_def)
    ultimately show ?thesis
      using Shard_generation protected_blobs_status by auto
  qed
  have subset: "protected_blobs state' \<subseteq> protected_blobs state \<union> {}"
  proof (rule protected_blobs_subset)
    show "blob_store state' (Index_generation_blob (generation (repository_metadata state)))
          = blob_store state (Index_generation_blob (generation (repository_metadata state)))"
      using state' by simp
    show "generation (repository_metadata state') = generation (repository_metadata state)"
      using state' by simp
    show "shard_record_generation_blobs shard_record \<subseteq> protected_blobs state \<union> {}"
      if "shard_record \<in> ran (shard_in_flight state')" for shard_record
    proof -
      from that state' have "shard_record = initial_shard_position snapshot index shard previous
                             \<or> shard_record \<in> ran (shard_in_flight state)"
        by (auto dest: ran_update_cases)
      with initial protected_blobs_shard_record show ?thesis by auto
    qed
    show "status_generation_blobs statuses \<subseteq> protected_blobs state \<union> {}"
      if "statuses \<in> ran (snapshots_in_progress state')" for statuses
      by (rule protected_blobs_status_same[OF _ that]) (simp add: state')
    show "finalize_protected_blobs operation \<subseteq> protected_blobs state \<union> {}"
      if "in_flight state' = Some operation" for operation
      by (rule protected_blobs_finalize_same[OF _ that]) (simp add: state')
  qed
  from assms(1) show ?thesis
  proof (rule protection_invariant_subset)
    show "protected_blobs state' \<subseteq> protected_blobs state" using subset by simp
  qed (use state' in simp_all)
qed

lemma read_shard_generation_preserves_protection_invariant:
  assumes "protection_invariant state"
    and "read_shard_generation state state'"
  shows "protection_invariant state'"
proof -
  from assms(2) obtain snapshot index shard previous history repository_store' where
    read: "(Blob_content (Shard_generation_content history), repository_store')
           \<in> read_blob (Shard_generation_blob index shard previous) (blob_store state)"
    and state': "state' = state\<lparr>
      blob_store      := repository_store',
      shard_in_flight := (shard_in_flight state)
                           ((index, shard) \<mapsto> Write_shard_generation_blob
                                                 snapshot
                                                 index
                                                 shard
                                                 history)
    \<rparr>"
    unfolding read_shard_generation_def by blast
  from read_blob_store[OF read] have store: "repository_store' = blob_store state" .
  have subset: "protected_blobs state' \<subseteq> protected_blobs state \<union> {}"
  proof (rule protected_blobs_subset)
    show "blob_store state' (Index_generation_blob (generation (repository_metadata state)))
          = blob_store state (Index_generation_blob (generation (repository_metadata state)))"
      using state' store by simp
    show "generation (repository_metadata state') = generation (repository_metadata state)"
      using state' by simp
    show "shard_record_generation_blobs shard_record \<subseteq> protected_blobs state \<union> {}"
      if "shard_record \<in> ran (shard_in_flight state')" for shard_record
    proof -
      from that state' have "shard_record = Write_shard_generation_blob snapshot index shard history
                             \<or> shard_record \<in> ran (shard_in_flight state)"
        by (auto dest: ran_update_cases)
      with protected_blobs_shard_record show ?thesis by auto
    qed
    show "status_generation_blobs statuses \<subseteq> protected_blobs state \<union> {}"
      if "statuses \<in> ran (snapshots_in_progress state')" for statuses
      by (rule protected_blobs_status_same[OF _ that]) (simp add: state')
    show "finalize_protected_blobs operation \<subseteq> protected_blobs state \<union> {}"
      if "in_flight state' = Some operation" for operation
      by (rule protected_blobs_finalize_same[OF _ that]) (simp add: state')
  qed
  from assms(1) show ?thesis
  proof (rule protection_invariant_subset)
    show "protected_blobs state' \<subseteq> protected_blobs state" using subset by simp
  qed (use state' in simp_all)
qed

text \<open>
  The write of the new shard generation blob. The record protects the new blob from here on. Its
  UUID is fresh, so it differs from every UUID a cleanup lists.
\<close>

lemma write_shard_generation_blob_preserves_protection_invariant:
  assumes "protection_invariant state"
    and "write_shard_generation_blob state state'"
  shows "protection_invariant state'"
proof -
  from assms(2) obtain snapshot index shard history new_generation reused new_files response
    repository_store' where
    fresh: "new_generation \<notin> used_uuids state"
    and written: "(response, repository_store') \<in>
        write_blob
            False
            (Shard_generation_blob index shard new_generation)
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
                                                  new_generation
                                                  (reused \<union> new_files)
                                                  {uuid. Stored_file uuid \<in> new_files}),
      blob_overwritten := (blob_overwritten state
                           \<or> blob_store state (Shard_generation_blob index shard new_generation)
                             \<noteq> None),
      used_uuids       := used_uuids state
                          \<union> insert new_generation (data_file_uuid ` new_files)
    \<rparr>"
    unfolding write_shard_generation_blob_def by blast
  have store: "repository_store' = (blob_store state)
                  (Shard_generation_blob index shard new_generation
                   \<mapsto> Shard_generation_content (with_added_snapshot
                                                   history
                                                   (snapshot_name_of snapshot)
                                                   (reused \<union> new_files)))"
    using write_blob_overwrite[OF written] by simp
  have subset: "protected_blobs state'
                \<subseteq> protected_blobs state \<union> {Shard_generation_blob index shard new_generation}"
  proof (rule protected_blobs_subset)
    show "blob_store state' (Index_generation_blob (generation (repository_metadata state)))
          = blob_store state (Index_generation_blob (generation (repository_metadata state)))"
      using state' store by simp
    show "generation (repository_metadata state') = generation (repository_metadata state)"
      using state' by simp
    show "shard_record_generation_blobs shard_record
          \<subseteq> protected_blobs state \<union> {Shard_generation_blob index shard new_generation}"
      if "shard_record \<in> ran (shard_in_flight state')" for shard_record
    proof -
      from that state' have "shard_record = Write_data_blobs
                                                snapshot
                                                index
                                                shard
                                                new_generation
                                                (reused \<union> new_files)
                                                {uuid. Stored_file uuid \<in> new_files}
                             \<or> shard_record \<in> ran (shard_in_flight state)"
        by (auto dest: ran_update_cases)
      with protected_blobs_shard_record show ?thesis by auto
    qed
    show "status_generation_blobs statuses
          \<subseteq> protected_blobs state \<union> {Shard_generation_blob index shard new_generation}"
      if "statuses \<in> ran (snapshots_in_progress state')" for statuses
      by (rule protected_blobs_status_same[OF _ that]) (simp add: state')
    show "finalize_protected_blobs operation
          \<subseteq> protected_blobs state \<union> {Shard_generation_blob index shard new_generation}"
      if "in_flight state' = Some operation" for operation
      by (rule protected_blobs_finalize_same[OF _ that]) (simp add: state')
  qed
  from assms(1) show ?thesis
  proof (rule protection_invariant_step)
    show "cleanup_in_flight state' = cleanup_in_flight state" by (simp add: state')
    show "used_uuids state \<subseteq> used_uuids state'" by (auto simp: state')
    show "generation (repository_metadata state) \<le> generation (repository_metadata state')"
      by (simp add: state')
    show "\<not> cleanup_blob blob_name
          \<or> (\<exists>index shard uuid. blob_name = Shard_generation_blob index shard uuid
                                \<and> uuid \<notin> used_uuids state)"
      if "blob_name \<in> protected_blobs state'" "blob_name \<notin> protected_blobs state" for blob_name
    proof -
      from that subset have "blob_name = Shard_generation_blob index shard new_generation" by blast
      with fresh show ?thesis by blast
    qed
  qed
qed

text \<open>
  The writes of data blobs and of the shard-level @{text "snap-"} blob keep the shard's generation
  blob and change no root blob.
\<close>

lemma write_data_blob_preserves_protection_invariant:
  assumes "protection_invariant state"
    and "write_data_blob state state'"
  shows "protection_invariant state'"
proof -
  from assms(2) obtain snapshot index shard new_generation files outstanding uuid response
    repository_store' where
    written: "(response, repository_store') \<in>
        write_blob False (Data_blob index shard uuid) Data_content (blob_store state)"
    and state': "state' = state\<lparr>
      blob_store       := repository_store',
      shard_in_flight  := (shard_in_flight state)
                            ((index, shard) \<mapsto> Write_data_blobs
                                                  snapshot
                                                  index
                                                  shard
                                                  new_generation
                                                  files
                                                  (outstanding - {uuid})),
      blob_overwritten := (blob_overwritten state
                           \<or> blob_store state (Data_blob index shard uuid) \<noteq> None)
    \<rparr>"
    and in_flight_record: "shard_in_flight state (index, shard) = Some (Write_data_blobs
                                                                            snapshot
                                                                            index
                                                                            shard
                                                                            new_generation
                                                                            files
                                                                            outstanding)"
    unfolding write_data_blob_def by blast
  have store: "repository_store' = (blob_store state)(Data_blob index shard uuid \<mapsto> Data_content)"
    using write_blob_overwrite[OF written] by simp
  have subset: "protected_blobs state' \<subseteq> protected_blobs state \<union> {}"
  proof (rule protected_blobs_subset)
    show "blob_store state' (Index_generation_blob (generation (repository_metadata state)))
          = blob_store state (Index_generation_blob (generation (repository_metadata state)))"
      using state' store by simp
    show "generation (repository_metadata state') = generation (repository_metadata state)"
      using state' by simp
    show "shard_record_generation_blobs shard_record \<subseteq> protected_blobs state \<union> {}"
      if "shard_record \<in> ran (shard_in_flight state')" for shard_record
    proof -
      from that state' have "shard_record = Write_data_blobs
                                                snapshot
                                                index
                                                shard
                                                new_generation
                                                files
                                                (outstanding - {uuid})
                             \<or> shard_record \<in> ran (shard_in_flight state)"
        by (auto dest: ran_update_cases)
      moreover from in_flight_record have "Write_data_blobs
                                               snapshot
                                               index
                                               shard
                                               new_generation
                                               files
                                               outstanding
                                 \<in> ran (shard_in_flight state)"
        by (auto simp: ran_def)
      ultimately show ?thesis using protected_blobs_shard_record by fastforce
    qed
    show "status_generation_blobs statuses \<subseteq> protected_blobs state \<union> {}"
      if "statuses \<in> ran (snapshots_in_progress state')" for statuses
      by (rule protected_blobs_status_same[OF _ that]) (simp add: state')
    show "finalize_protected_blobs operation \<subseteq> protected_blobs state \<union> {}"
      if "in_flight state' = Some operation" for operation
      by (rule protected_blobs_finalize_same[OF _ that]) (simp add: state')
  qed
  from assms(1) show ?thesis
  proof (rule protection_invariant_subset)
    show "protected_blobs state' \<subseteq> protected_blobs state" using subset by simp
  qed (use state' in simp_all)
qed

lemma write_shard_snapshot_blob_preserves_protection_invariant:
  assumes "protection_invariant state"
    and "write_shard_snapshot_blob state state'"
  shows "protection_invariant state'"
proof -
  from assms(2) obtain snapshot index shard new_generation files response repository_store' where
    in_flight_record: "shard_in_flight state (index, shard) = Some (Write_data_blobs
                                                                        snapshot
                                                                        index
                                                                        shard
                                                                        new_generation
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
                            ((index, shard) \<mapsto> Report_shard_generation
                                                  snapshot
                                                  index
                                                  shard
                                                  new_generation),
      blob_overwritten := (blob_overwritten state
                           \<or> blob_store state (Shard_snapshot_blob index shard snapshot)
                             \<noteq> None)
    \<rparr>"
    unfolding write_shard_snapshot_blob_def by blast
  have store: "repository_store' = (blob_store state)
                  (Shard_snapshot_blob index shard snapshot \<mapsto> Shard_snapshot_content files)"
    using write_blob_overwrite[OF written] by simp
  have old: "Write_data_blobs snapshot index shard new_generation files {}
             \<in> ran (shard_in_flight state)"
    using in_flight_record by (auto simp: ran_def)
  have subset: "protected_blobs state' \<subseteq> protected_blobs state \<union> {}"
  proof (rule protected_blobs_subset)
    show "blob_store state' (Index_generation_blob (generation (repository_metadata state)))
          = blob_store state (Index_generation_blob (generation (repository_metadata state)))"
      using state' store by simp
    show "generation (repository_metadata state') = generation (repository_metadata state)"
      using state' by simp
    show "shard_record_generation_blobs shard_record \<subseteq> protected_blobs state \<union> {}"
      if "shard_record \<in> ran (shard_in_flight state')" for shard_record
    proof -
      from that state' have "shard_record
                             = Report_shard_generation snapshot index shard new_generation
                             \<or> shard_record \<in> ran (shard_in_flight state)"
        by (auto dest: ran_update_cases)
      with protected_blobs_shard_record[OF old] protected_blobs_shard_record
      show ?thesis by fastforce
    qed
    show "status_generation_blobs statuses \<subseteq> protected_blobs state \<union> {}"
      if "statuses \<in> ran (snapshots_in_progress state')" for statuses
      by (rule protected_blobs_status_same[OF _ that]) (simp add: state')
    show "finalize_protected_blobs operation \<subseteq> protected_blobs state \<union> {}"
      if "in_flight state' = Some operation" for operation
      by (rule protected_blobs_finalize_same[OF _ that]) (simp add: state')
  qed
  from assms(1) show ?thesis
  proof (rule protection_invariant_subset)
    show "protected_blobs state' \<subseteq> protected_blobs state" using subset by simp
  qed (use state' in simp_all)
qed

text \<open>
  The report: the shard's status records the generation its record protected, and the record
  goes.
\<close>

lemma report_shard_generation_preserves_protection_invariant:
  assumes "protection_invariant state"
    and "report_shard_generation state state'"
  shows "protection_invariant state'"
proof -
  from assms(2) obtain snapshot index shard new succeeded in_progress' where
    in_flight_record: "shard_in_flight state (index, shard) = Some (Report_shard_generation
                                                                        snapshot
                                                                        index
                                                                        shard
                                                                        new)"
    and task: "(succeeded, in_progress') = report_shard_success_task
                                               snapshot
                                               index
                                               shard
                                               (Shard_generation new)
                                               (snapshots_in_progress state)"
    and state': "state' = state\<lparr>
      snapshots_in_progress := in_progress',
      shard_in_flight       := (shard_in_flight state)((index, shard) := None)
    \<rparr>"
    unfolding report_shard_generation_def by blast
  have old: "Report_shard_generation snapshot index shard new \<in> ran (shard_in_flight state)"
    using in_flight_record by (auto simp: ran_def)
  have status_subset: "status_generation_blobs statuses \<subseteq> protected_blobs state"
    if statuses: "statuses \<in> ran (snapshots_in_progress state')" for statuses
  proof -
    from statuses obtain other where other: "snapshots_in_progress state' other = Some statuses"
      by (auto simp: ran_def)
    show ?thesis
    proof (cases "snapshots_in_progress state other = snapshots_in_progress state' other")
      case True
      with other have "statuses \<in> ran (snapshots_in_progress state)" by (auto simp: ran_def)
      then show ?thesis by (rule protected_blobs_status)
    next
      case False
      with other task state' obtain current previous where
        current: "snapshots_in_progress state snapshot = Some current"
        "current (index, shard) = Some (Shard_init previous)"
        and in_progress': "in_progress' = (snapshots_in_progress state)
                    (snapshot \<mapsto> current((index, shard) \<mapsto> Shard_success (Shard_generation new)))"
        by (auto simp: report_shard_success_task_def split: option.splits shard_snapshot_status.splits
            if_splits)
      from False other state' in_progress' have other_is: "other = snapshot"
        and statuses_is: "statuses = current((index, shard) \<mapsto> Shard_success (Shard_generation new))"
        by (auto split: if_splits)
      show ?thesis
      proof
        fix blob_name
        assume "blob_name \<in> status_generation_blobs statuses"
        then obtain index' shard' uuid where name: "blob_name
                                                    = Shard_generation_blob index' shard' uuid"
          and status: "statuses (index', shard') = Some (Shard_init (Shard_generation uuid))
                       \<or> statuses (index', shard') = Some (Shard_success (Shard_generation uuid))"
          by (auto simp: status_generation_blobs_def)
        show "blob_name \<in> protected_blobs state"
        proof (cases "(index', shard') = (index, shard)")
          case True
          with status statuses_is have "uuid = new" by auto
          with name True protected_blobs_shard_record[OF old]
          show ?thesis by auto
        next
          case False
          with status statuses_is have "current (index', shard') = Some (Shard_init (Shard_generation uuid))
                                        \<or> current (index', shard') = Some (Shard_success (Shard_generation uuid))"
            by auto
          moreover from current(1) have "current \<in> ran (snapshots_in_progress state)"
            by (auto simp: ran_def)
          ultimately have "blob_name \<in> status_generation_blobs current"
            using name by (auto simp: status_generation_blobs_def)
          with protected_blobs_status[of current state] \<open>current \<in> ran _\<close>
          show ?thesis by blast
        qed
      qed
    qed
  qed
  have subset: "protected_blobs state' \<subseteq> protected_blobs state \<union> {}"
  proof (rule protected_blobs_subset)
    show "blob_store state' (Index_generation_blob (generation (repository_metadata state)))
          = blob_store state (Index_generation_blob (generation (repository_metadata state)))"
      using state' by simp
    show "generation (repository_metadata state') = generation (repository_metadata state)"
      using state' by simp
    show "shard_record_generation_blobs shard_record \<subseteq> protected_blobs state \<union> {}"
      if "shard_record \<in> ran (shard_in_flight state')" for shard_record
    proof -
      from that state' have "shard_record \<in> ran (shard_in_flight state)"
        using ran_remove by fastforce
      with protected_blobs_shard_record show ?thesis by auto
    qed
    show "status_generation_blobs statuses \<subseteq> protected_blobs state \<union> {}"
      if "statuses \<in> ran (snapshots_in_progress state')" for statuses
      using status_subset[OF that] by auto
    show "finalize_protected_blobs operation \<subseteq> protected_blobs state \<union> {}"
      if "in_flight state' = Some operation" for operation
      by (rule protected_blobs_finalize_same[OF _ that]) (simp add: state')
  qed
  from assms(1) show ?thesis
  proof (rule protection_invariant_subset)
    show "protected_blobs state' \<subseteq> protected_blobs state" using subset by simp
  qed (use state' in simp_all)
qed

end
