theory Shard_Snapshotter_Writes
  imports Shard_Snapshotter_Steps
begin

section \<open>The data node's uploads and its report keep the guarantee\<close>

text \<open>
  The upload of one data blob (@{text snapshotFile}). The blob is outstanding, so absent, and the
  UUID in its name is one the record has chosen, hence used.
\<close>

lemma upload_data_blob_guarantee:
  assumes "shard_guarantee records shared" and "upload_data_blob records shared records' shared'"
  shows "shard_guarantee records' shared'"
proof -
  from assms(2) obtain snapshot index shard new_generation files outstanding history uuid response
    repository_store' where
    current: "records (index, shard) = Some (Upload_data
                                                 snapshot
                                                 index
                                                 shard
                                                 new_generation
                                                 files
                                                 outstanding
                                                 history)"
    and member: "uuid \<in> outstanding"
    and written: "(Write_succeeded, repository_store') \<in>
        write_blob False (Data_blob index shard uuid) Data_content (shard_store shared)"
    and records': "records' = records
        ((index, shard) \<mapsto> Upload_data
                              snapshot
                              index
                              shard
                              new_generation
                              files
                              (outstanding - {uuid})
                              history)"
    and shared': "shared' = shared\<lparr>
      shard_store    := repository_store',
      overwrote_blob := (overwrote_blob shared
                         \<or> shard_store shared (Data_blob index shard uuid) \<noteq> None)
    \<rparr>"
    unfolding upload_data_blob_def by blast
  from write_blob_overwrite[OF written] have store':
    "repository_store' = (shard_store shared)(Data_blob index shard uuid \<mapsto> Data_content)" by simp
  define moved where "moved
                      = Upload_data
                            snapshot
                            index
                            shard
                            new_generation
                            files
                            (outstanding - {uuid})
                            history"
  from shard_guarantee_sound[OF assms(1) current] have old:
    "shard_record_sound
         (index, shard)
         (Upload_data snapshot index shard new_generation files outstanding history)
         shared" .
  then obtain entries where
    assigned: "shard_assigned shared snapshot index shard"
    and content: "shard_store shared (Shard_generation_blob index shard new_generation)
                  = Some (Shard_generation_content entries)"
    and listed: "files \<subseteq> listed_files entries"
    and covered: "stored_data_blobs index shard (listed_files entries)
                  \<subseteq> present_blobs (shard_store shared) \<union> Data_blob index shard ` outstanding"
    and absent: "\<forall>uuid \<in> outstanding. shard_store shared (Data_blob index shard uuid) = None"
    and chosen: "insert new_generation outstanding \<subseteq> chosen_uuids shared"
    unfolding shard_record_sound_def by auto
  from old obtain entries' where entries_agree:
    "shard_store shared (Shard_generation_blob index shard new_generation)
       = Some (Shard_generation_content entries')
     \<and> entries' (snapshot_name_of snapshot) = Some files
     \<and> entries' = with_added_snapshot history (snapshot_name_of snapshot) files
     \<and> history (snapshot_name_of snapshot) = None"
    unfolding shard_record_sound_def by auto
  from old have own: "shard_record_matches_key (index, shard)
                       (Upload_data snapshot index shard new_generation files outstanding history)"
    by (simp add: shard_record_sound_def)
  from assms(1) have no_overwrite: "\<not> overwrote_blob shared" by (simp add: shard_guarantee_def)
  from absent member have absent_uuid: "shard_store shared (Data_blob index shard uuid) = None" by blast
  have shared'_eq: "shared' = shared\<lparr>shard_store := (shard_store shared)(Data_blob index shard uuid \<mapsto> Data_content)\<rparr>"
    using shared' store' absent_uuid no_overwrite by simp
  have store_state': "shard_store shared' = (shard_store shared)(Data_blob index shard uuid \<mapsto> Data_content)"
    using shared'_eq by simp
  have assigned': "shard_assigned shared' snapshot index shard"
    using assigned shared'_eq by (simp add: shard_assigned_def)
  have position: "shard_position_ok shared' moved"
    unfolding moved_def shard_position_ok.simps
  proof (intro conjI)
    show "shard_assigned shared' snapshot index shard" by (rule assigned')
    show "\<exists>entries. shard_store shared' (Shard_generation_blob index shard new_generation)
                      = Some (Shard_generation_content entries)
                    \<and> files \<subseteq> listed_files entries
                    \<and> stored_data_blobs index shard (listed_files entries)
                      \<subseteq> present_blobs (shard_store shared') \<union> Data_blob index shard ` (outstanding - {uuid})"
      using store_state' content listed covered
      by (intro exI[of _ entries]) (auto simp: present_blobs_def)
    show "\<forall>uuid' \<in> outstanding - {uuid}. shard_store shared' (Data_blob index shard uuid') = None"
      using store_state' absent by auto
  qed
  have entries_agree': "record_entries_agree (shard_store shared') moved"
    unfolding moved_def using store_state' entries_agree by auto
  have sound: "shard_record_sound (index, shard) moved shared'"
    using own position entries_agree' chosen shared'_eq
    by (auto simp: shard_record_sound_def moved_def shard_record_matches_key_def)
  have records'_eq: "records' = records((index, shard) \<mapsto> moved)"
    using records' by (simp add: moved_def)
  show ?thesis
  proof (rule guarantee_after_record_step[OF assms(1) records'_eq])
    show "store_extends (shard_store shared) (shard_store shared')"
      using store_state' absent_uuid by (simp add: store_extends_write)
    show "chosen_uuids shared \<subseteq> chosen_uuids shared'" using shared'_eq by simp
    show "shard_snapshot_statuses shared' = shard_snapshot_statuses shared" using shared'_eq by simp
    show "\<not> overwrote_blob shared'" using shared'_eq no_overwrite by simp
    show "\<And>blob_name. shard_store shared blob_name = None
            \<Longrightarrow> shard_store shared' blob_name \<noteq> None
            \<Longrightarrow> blob_shard blob_name = Some (index, shard)"
      using store_state' by (auto split: if_splits)
    show "\<And>blob_name uuid'. shard_store shared blob_name = None
            \<Longrightarrow> shard_store shared' blob_name \<noteq> None
            \<Longrightarrow> blob_uuid blob_name = Some uuid'
            \<Longrightarrow> uuid' \<in> chosen_uuids shared'"
      using store_state' shared'_eq chosen member by (auto split: if_splits)
    show "shard_record_sound (index, shard) moved shared'" by (rule sound)
    show "\<And>old. records (index, shard) = Some old
            \<Longrightarrow> shard_position_target moved = shard_position_target old
              \<and> (shard_position_written old \<longrightarrow> shard_position_written moved)"
      using current by (simp add: moved_def)
    show "\<And>other_snapshot other_index other_shard.
            shard_store shared (Shard_snapshot_blob other_index other_shard other_snapshot) = None
            \<Longrightarrow> shard_store shared'
                  (Shard_snapshot_blob other_index other_shard other_snapshot) \<noteq> None
            \<Longrightarrow> shard_position_target moved = (other_snapshot, other_index, other_shard)
              \<and> shard_position_written moved
              \<and> (index, shard) = (other_index, other_shard)"
      using store_state' by (auto split: if_splits)
  qed
qed

text \<open>
  The shard-level @{text "snap-"} blob, once every data blob is written. The blob is absent: the
  status is still present and the record has not written it. It lists the files of the snapshot,
  all present.
\<close>

lemma write_shard_level_snapshot_blob_guarantee:
  assumes "shard_guarantee records shared" and "write_shard_level_snapshot_blob
                                                    records
                                                    shared
                                                    records'
                                                    shared'"
  shows "shard_guarantee records' shared'"
proof -
  from assms(2) obtain snapshot index shard new_generation files history response repository_store' where
    current: "records (index, shard) = Some (Upload_data
                                                 snapshot
                                                 index
                                                 shard
                                                 new_generation
                                                 files
                                                 {}
                                                 history)"
    and written: "(Write_succeeded, repository_store') \<in>
        write_blob
            False
            (Shard_snapshot_blob index shard snapshot)
            (Shard_snapshot_content files)
            (shard_store shared)"
    and records': "records' = records
        ((index, shard) \<mapsto> Report_result snapshot index shard new_generation history)"
    and shared': "shared' = shared\<lparr>
      shard_store    := repository_store',
      overwrote_blob := (overwrote_blob shared
                         \<or> shard_store shared (Shard_snapshot_blob index shard snapshot) \<noteq> None)
    \<rparr>"
    unfolding write_shard_level_snapshot_blob_def by blast
  from write_blob_overwrite[OF written] have store':
    "repository_store' = (shard_store shared)
        (Shard_snapshot_blob index shard snapshot \<mapsto> Shard_snapshot_content files)" by simp
  define moved where "moved = Report_result snapshot index shard new_generation history"
  from shard_guarantee_sound[OF assms(1) current] have old:
    "shard_record_sound
         (index, shard)
         (Upload_data snapshot index shard new_generation files {} history)
         shared" .
  then obtain entries where
    assigned: "shard_assigned shared snapshot index shard"
    and content: "shard_store shared (Shard_generation_blob index shard new_generation)
                  = Some (Shard_generation_content entries)"
    and listed: "files \<subseteq> listed_files entries"
    and covered: "stored_data_blobs index shard (listed_files entries) \<subseteq> present_blobs (shard_store shared)"
    and chosen: "new_generation \<in> chosen_uuids shared"
    unfolding shard_record_sound_def by auto
  from old obtain entries' where entries_agree:
    "shard_store shared (Shard_generation_blob index shard new_generation)
       = Some (Shard_generation_content entries')
     \<and> entries' (snapshot_name_of snapshot) = Some files
     \<and> entries' = with_added_snapshot history (snapshot_name_of snapshot) files
     \<and> history (snapshot_name_of snapshot) = None"
    unfolding shard_record_sound_def by auto
  from old have own: "shard_record_matches_key (index, shard)
                       (Upload_data snapshot index shard new_generation files {} history)"
    by (simp add: shard_record_sound_def)
  from assms(1) have owned: "pending_snapshot_blobs_owned records shared"
    and no_overwrite: "\<not> overwrote_blob shared"
    by (simp_all add: shard_guarantee_def)
  have absent_snapshot: "shard_store shared (Shard_snapshot_blob index shard snapshot) = None"
  proof (rule ccontr)
    assume present: "shard_store shared (Shard_snapshot_blob index shard snapshot) \<noteq> None"
    from assigned obtain previous where
      status: "Init_shard_snapshot_status snapshot index shard previous \<in> shard_snapshot_statuses shared"
      by (auto simp: shard_assigned_def)
    from owned[unfolded pending_snapshot_blobs_owned_def, rule_format, OF status present] current
    show False by auto
  qed
  have shared'_eq: "shared' = shared\<lparr>shard_store := (shard_store shared) (Shard_snapshot_blob
                                                                              index
                                                                              shard
                                                                              snapshot \<mapsto> Shard_snapshot_content files)\<rparr>"using shared' store' absent_snapshot no_overwrite by simp
  have store_state': "shard_store shared'
      = (shard_store shared)(Shard_snapshot_blob index shard snapshot \<mapsto> Shard_snapshot_content files)"using shared'_eq by simp
  have assigned': "shard_assigned shared' snapshot index shard"using assigned shared'_eq by (simp add: shard_assigned_def)
  have position: "shard_position_ok shared' moved"unfolding moved_def shard_position_ok.simps
  proof (intro conjI)
    show "shard_assigned shared' snapshot index shard"by (rule assigned')
    show "shard_generation_blob_ok (shard_store shared') index shard new_generation"using store_state' content covered
      by (auto simp: shard_generation_blob_ok_def present_blobs_def)
    show "shard_snapshot_blob_ok (shard_store shared') index shard snapshot"proof -
      have "stored_data_blobs index shard files \<subseteq> stored_data_blobs
                                                      index
                                                      shard
                                                      (listed_files entries)"using listed by (auto simp: stored_data_blobs_def)
      with covered show ?thesis
        using store_state' by (auto simp: shard_snapshot_blob_ok_def present_blobs_def)
    qed
  qed
  have entries_agree': "record_entries_agree (shard_store shared') moved"unfolding moved_def using store_state' entries_agree by auto
  have sound: "shard_record_sound (index, shard) moved shared'"using own
                                                                         position
                                                                         entries_agree'
                                                                         chosen
                                                                         shared'_eq
    by (auto simp: shard_record_sound_def moved_def shard_record_matches_key_def)
  have records'_eq: "records' = records((index, shard) \<mapsto> moved)"using records' by (simp add: moved_def)
  show ?thesis
  proof (rule guarantee_after_record_step[OF assms(1) records'_eq])
    show "store_extends (shard_store shared) (shard_store shared')"using store_state' absent_snapshot by (simp add: store_extends_write)
    show "chosen_uuids shared \<subseteq> chosen_uuids shared'"using shared'_eq by simp
    show "shard_snapshot_statuses shared' = shard_snapshot_statuses shared"using shared'_eq by simp
    show "\<not> overwrote_blob shared'"using shared'_eq no_overwrite by simp
    show "\<And>blob_name. shard_store shared blob_name = None
            \<Longrightarrow> shard_store shared' blob_name \<noteq> None
            \<Longrightarrow> blob_shard blob_name = Some (index, shard)"using store_state' by (auto split: if_splits)
    show "\<And>blob_name uuid. shard_store shared blob_name = None
            \<Longrightarrow> shard_store shared' blob_name \<noteq> None
            \<Longrightarrow> blob_uuid blob_name = Some uuid
            \<Longrightarrow> uuid \<in> chosen_uuids shared'"using store_state' by (auto split: if_splits)
    show "shard_record_sound (index, shard) moved shared'"by (rule sound)
    show "\<And>old. records (index, shard) = Some old
            \<Longrightarrow> shard_position_target moved = shard_position_target old
              \<and> (shard_position_written old \<longrightarrow> shard_position_written moved)"using current by (simp add: moved_def)
    show "\<And>other_snapshot other_index other_shard.
            shard_store shared (Shard_snapshot_blob other_index other_shard other_snapshot) = None
            \<Longrightarrow> shard_store shared'
                  (Shard_snapshot_blob other_index other_shard other_snapshot) \<noteq> None
            \<Longrightarrow> shard_position_target moved = (other_snapshot, other_index, other_shard)
              \<and> shard_position_written moved
              \<and> (index, shard) = (other_index, other_shard)"
      using store_state' by (auto simp: moved_def split: if_splits)
  qed
qed

text \<open>
  The report (@{text notifySuccessfulSnapshotShard}): the record is removed and the shard's status
  is answered. Every other record keeps its shard assigned, because a record's key is its own
  shard, and no other status is touched.
\<close>

lemma report_shard_result_guarantee:
  assumes "shard_guarantee records shared"
    and "report_shard_result snapshot index shard new records shared records' shared'"
  shows "shard_guarantee records' shared'"
proof -
  from assms(2) obtain history where current: "records (index, shard) = Some (Report_result
                                                                                  snapshot
                                                                                  index
                                                                                  shard
                                                                                  new
                                                                                  history)"
    and records': "records' = records((index, shard) := None)"
    and shared': "shared' = shared\<lparr>shard_snapshot_statuses := {status \<in> shard_snapshot_statuses
                                                                            shared.
                                                                            snapshot_status_target
                                                                            status \<noteq> (snapshot, index, shard)}\<rparr>"
    unfolding report_shard_result_def by blast
  have snapshot_statuses_subset: "\<And>status. status \<in> shard_snapshot_statuses shared' \<Longrightarrow> status \<in> shard_snapshot_statuses shared"
    using shared' by simp
  have snapshot_statuses_other: "\<And>status. status \<in> shard_snapshot_statuses shared'
      \<Longrightarrow> snapshot_status_target status \<noteq> (snapshot, index, shard)"
    using shared' by simp
  have store: "shard_store shared' = shard_store shared"
    and used: "chosen_uuids shared' = chosen_uuids shared"
    and overwritten: "overwrote_blob shared' = overwrote_blob shared"
    using shared' by simp_all
  from assms(1) have owned: "pending_snapshot_blobs_owned records shared"
    and generations: "pending_generations_ok shared"
    and uuids: "shard_blobs_uuids_used shared"
    and no_overwrite: "\<not> overwrote_blob shared"
    by (simp_all add: shard_guarantee_def)
  have sound': "\<And>other operation. records' other = Some operation
        \<Longrightarrow> shard_record_sound other operation shared'"
  proof -
    fix other operation
    assume "records' other = Some operation"
    with records' have old_other: "records other = Some operation"
      and different: "other \<noteq> (index, shard)" by (auto split: if_splits)
    from shard_guarantee_sound[OF assms(1) old_other]
    have sound: "shard_record_sound other operation shared" .
    then have own: "shard_record_matches_key other operation" by (simp add: shard_record_sound_def)
    show "shard_record_sound other operation shared'"
    proof (rule record_sound_extends[OF sound])
      show "store_extends (shard_store shared) (shard_store shared')"
        using store by (simp add: store_extends_refl)
      show "chosen_uuids shared \<subseteq> chosen_uuids shared'" using used by simp
      show "\<And>blob_name. shard_store shared blob_name = None
              \<Longrightarrow> shard_store shared' blob_name \<noteq> None
              \<Longrightarrow> blob_name \<notin> shard_position_blobs operation"
        using store by simp
      fix other_snapshot other_index other_shard
      assume target: "shard_position_target operation = (other_snapshot, other_index, other_shard)"
        and "shard_assigned shared other_snapshot other_index other_shard"
      then obtain previous where status: "Init_shard_snapshot_status
                                              other_snapshot
                                              other_index
                                              other_shard
                                              previous
                                           \<in> shard_snapshot_statuses shared"
        by (auto simp: shard_assigned_def)
      from shard_record_matches_key_key[OF own target] different
      have "(other_index, other_shard) \<noteq> (index, shard)" by simp
      with status shared' show "shard_assigned shared' other_snapshot other_index other_shard"
        by (auto simp: shard_assigned_def)
    qed
  qed
  have owned': "pending_snapshot_blobs_owned records' shared'"
    unfolding pending_snapshot_blobs_owned_def
  proof (intro allI impI)
    fix other_snapshot other_index other_shard other_previous
    assume snapshot_status': "Init_shard_snapshot_status
                                  other_snapshot
                                  other_index
                                  other_shard
                                  other_previous \<in> shard_snapshot_statuses shared'"
      and present: "shard_store shared' (Shard_snapshot_blob other_index other_shard other_snapshot) \<noteq> None"
    from snapshot_status' have status: "Init_shard_snapshot_status
                                            other_snapshot
                                            other_index
                                            other_shard
                                            other_previous
                                 \<in> shard_snapshot_statuses shared" by (rule snapshot_statuses_subset)
    from snapshot_statuses_other[OF snapshot_status']
    have not_reported:
      "(other_snapshot, other_index, other_shard) \<noteq> (snapshot, index, shard)" by simp
    from present store have present0: "shard_store shared
        (Shard_snapshot_blob other_index other_shard other_snapshot) \<noteq> None" by simp
    from owned[unfolded pending_snapshot_blobs_owned_def, rule_format, OF status present0]
    obtain operation where operation: "records (other_index, other_shard) = Some operation"
      and target: "shard_position_target operation = (other_snapshot, other_index, other_shard)"
      and written: "shard_position_written operation" by blast
    have different: "(other_index, other_shard) \<noteq> (index, shard)"
    proof
      assume same: "(other_index, other_shard) = (index, shard)"
      with operation current have "operation = Report_result snapshot index shard new history" by simp
      with target same have "other_snapshot = snapshot" by simp
      with not_reported same show False by simp
    qed
    with operation target written records' show "\<exists>operation. records' (other_index, other_shard) = Some operation
                                                             \<and> shard_position_target operation = (other_snapshot, other_index, other_shard)
                                                             \<and> shard_position_written operation" by auto
  qed
  have generations': "pending_generations_ok shared'"
    unfolding pending_generations_ok_def
  proof (intro allI impI)
    fix other_snapshot other_index other_shard uuid
    assume "Init_shard_snapshot_status
                other_snapshot
                other_index
                other_shard
                (Shard_generation uuid) \<in> shard_snapshot_statuses shared'"
    then have "Init_shard_snapshot_status
                   other_snapshot
                   other_index
                   other_shard
                   (Shard_generation uuid)
                 \<in> shard_snapshot_statuses shared" by (rule snapshot_statuses_subset)
    with generations store show "shard_generation_blob_ok
                                     (shard_store shared')
                                     other_index
                                     other_shard
                                     uuid"
      unfolding pending_generations_ok_def by simp
  qed
  have uuids': "shard_blobs_uuids_used shared'"
    using uuids store used by (simp add: shard_blobs_uuids_used_def)
  have no_overwrite': "\<not> overwrote_blob shared'" using no_overwrite overwritten by simp
  show ?thesis
    unfolding shard_guarantee_def using sound' owned' generations' uuids' no_overwrite' by blast
qed

end
