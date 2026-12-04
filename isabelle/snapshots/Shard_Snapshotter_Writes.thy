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
  The write of the target's shard-level blob of a clone. Its name is the derived name of a snapshot
  that no other record writes (the status is still assigned and the blob is absent, SH-G2), and the
  files it lists are files of the history, whose stored data blobs are present.
\<close>

lemma write_clone_snapshot_blob_guarantee:
  assumes "shard_guarantee records shared" and "write_clone_snapshot_blob
                                                    records
                                                    shared
                                                    records'
                                                    shared'"
  shows "shard_guarantee records' shared'"
proof -
  from assms(2) obtain snapshot index shard history files repository_store' where
    current: "records (index, shard) = Some (Clone_write_snapshot snapshot index shard history files)"
    and written: "(Write_succeeded, repository_store') \<in>
        write_blob
            False
            (Shard_snapshot_blob index shard snapshot)
            (Shard_snapshot_content files)
            (shard_store shared)"
    and records': "records' = records
        ((index, shard) \<mapsto> Clone_write_generation snapshot index shard history files)"
    and shared': "shared' = shared\<lparr>
      shard_store    := repository_store',
      overwrote_blob := (overwrote_blob shared
                         \<or> shard_store shared (Shard_snapshot_blob index shard snapshot) \<noteq> None)
    \<rparr>"
    unfolding write_clone_snapshot_blob_def by blast
  from write_blob_overwrite[OF written] have store':
    "repository_store' = (shard_store shared)
        (Shard_snapshot_blob index shard snapshot \<mapsto> Shard_snapshot_content files)" by simp
  define moved where "moved = Clone_write_generation snapshot index shard history files"
  from shard_guarantee_sound[OF assms(1) current] have old:
    "shard_record_sound
         (index, shard)
         (Clone_write_snapshot snapshot index shard history files)
         shared" .
  then have assigned: "shard_assigned shared snapshot index shard"
    and present: "stored_data_blobs index shard (listed_files history) \<subseteq> present_blobs (shard_store shared)"
    and agree: "files \<subseteq> listed_files history \<and> history (snapshot_name_of snapshot) = None"
    and own: "shard_record_matches_key (index, shard)
                (Clone_write_snapshot snapshot index shard history files)"
    by (simp_all add: shard_record_sound_def)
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
                                                                              snapshot \<mapsto> Shard_snapshot_content files)\<rparr>"
    using shared' store' absent_snapshot no_overwrite by simp
  have store_state': "shard_store shared'
      = (shard_store shared)(Shard_snapshot_blob index shard snapshot \<mapsto> Shard_snapshot_content files)"
    using shared'_eq by simp
  have assigned': "shard_assigned shared' snapshot index shard"
    using assigned shared'_eq by (simp add: shard_assigned_def)
  have snapshot_ok: "shard_snapshot_blob_ok (shard_store shared') index shard snapshot"
  proof -
    have "stored_data_blobs index shard files \<subseteq> stored_data_blobs index shard (listed_files history)"
      using agree by (auto simp: stored_data_blobs_def)
    with present show ?thesis
      using store_state' by (auto simp: shard_snapshot_blob_ok_def present_blobs_def)
  qed
  have position: "shard_position_ok shared' moved"
    unfolding moved_def shard_position_ok.simps
    using assigned' snapshot_ok present store_state'
    by (auto simp: present_blobs_def)
  have entries_agree': "record_entries_agree (shard_store shared') moved"
    unfolding moved_def using store_state' agree by auto
  have sound: "shard_record_sound (index, shard) moved shared'"
    using own position entries_agree' shared'_eq
    by (auto simp: shard_record_sound_def moved_def shard_record_matches_key_def)
  have records'_eq: "records' = records((index, shard) \<mapsto> moved)"
    using records' by (simp add: moved_def)
  show ?thesis
  proof (rule guarantee_after_record_step[OF assms(1) records'_eq])
    show "store_extends (shard_store shared) (shard_store shared')"
      using store_state' absent_snapshot by (simp add: store_extends_write)
    show "chosen_uuids shared \<subseteq> chosen_uuids shared'" using shared'_eq by simp
    show "shard_snapshot_statuses shared' = shard_snapshot_statuses shared" using shared'_eq by simp
    show "\<not> overwrote_blob shared'" using shared'_eq no_overwrite by simp
    show "\<And>blob_name. shard_store shared blob_name = None
            \<Longrightarrow> shard_store shared' blob_name \<noteq> None
            \<Longrightarrow> blob_shard blob_name = Some (index, shard)"
      using store_state' by (auto split: if_splits)
    show "\<And>blob_name uuid. shard_store shared blob_name = None
            \<Longrightarrow> shard_store shared' blob_name \<noteq> None
            \<Longrightarrow> blob_uuid blob_name = Some uuid
            \<Longrightarrow> uuid \<in> chosen_uuids shared'"
      using store_state' by (auto split: if_splits)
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
      using store_state' by (auto simp: moved_def split: if_splits)
  qed
qed

text \<open>
  The write of the new generation blob of a clone: its name has a fresh UUID, and it lists the files of
  the history, whose stored data blobs are present. The shard-level blob written before it stays
  complete.
\<close>

lemma write_clone_generation_blob_guarantee:
  assumes "shard_guarantee records shared" and "write_clone_generation_blob
                                                    records
                                                    shared
                                                    records'
                                                    shared'"
  shows "shard_guarantee records' shared'"
proof -
  from assms(2) obtain snapshot index shard history files new_generation repository_store' where
    current: "records (index, shard) = Some (Clone_write_generation
                                                 snapshot
                                                 index
                                                 shard
                                                 history
                                                 files)"
    and fresh_generation: "new_generation \<notin> chosen_uuids shared"
    and written: "(Write_succeeded, repository_store') \<in>
        write_blob
            False
            (Shard_generation_blob index shard new_generation)
            (Shard_generation_content (with_added_snapshot history (snapshot_name_of snapshot) files))
            (shard_store shared)"
    and records': "records' = records
        ((index, shard) \<mapsto> Report_result snapshot index shard new_generation history)"
    and shared': "shared' = shared\<lparr>
      shard_store    := repository_store',
      chosen_uuids   := insert new_generation (chosen_uuids shared),
      overwrote_blob := (overwrote_blob shared
                         \<or> shard_store shared (Shard_generation_blob index shard new_generation) \<noteq> None)
    \<rparr>"
    unfolding write_clone_generation_blob_def by blast
  define entries where "entries = with_added_snapshot history (snapshot_name_of snapshot) files"
  define moved where "moved = Report_result snapshot index shard new_generation history"
  from write_blob_overwrite[OF written] have store':
    "repository_store' = (shard_store shared)
        (Shard_generation_blob index shard new_generation \<mapsto> Shard_generation_content entries)"
    by (simp add: entries_def)
  from assms(1) have uuids: "shard_blobs_uuids_used shared"
    and no_overwrite: "\<not> overwrote_blob shared"
    by (simp_all add: shard_guarantee_def)
  have absent_generation: "shard_store shared (Shard_generation_blob index shard new_generation) = None"
  proof (rule ccontr)
    assume "shard_store shared (Shard_generation_blob index shard new_generation) \<noteq> None"
    with uuids fresh_generation show False
      by (auto simp: shard_blobs_uuids_used_def)
  qed
  from shard_guarantee_sound[OF assms(1) current] have old:
    "shard_record_sound
         (index, shard)
         (Clone_write_generation snapshot index shard history files)
         shared" .
  then have assigned: "shard_assigned shared snapshot index shard"
    and present: "stored_data_blobs index shard (listed_files history) \<subseteq> present_blobs (shard_store shared)"
    and snapshot_ok: "shard_snapshot_blob_ok (shard_store shared) index shard snapshot"
    and agree: "shard_store shared (Shard_snapshot_blob index shard snapshot) = Some (Shard_snapshot_content files)
                \<and> files \<subseteq> listed_files history
                \<and> history (snapshot_name_of snapshot) = None"
    and own: "shard_record_matches_key (index, shard)
                (Clone_write_generation snapshot index shard history files)"
    by (simp_all add: shard_record_sound_def)
  have shared'_eq: "shared' = shared\<lparr>
    shard_store  := (shard_store shared) (Shard_generation_blob index shard new_generation \<mapsto> Shard_generation_content entries),
    chosen_uuids := insert new_generation (chosen_uuids shared)
  \<rparr>"
    using shared' store' absent_generation no_overwrite by simp
  have store_state': "shard_store shared' = (shard_store shared)
      (Shard_generation_blob index shard new_generation \<mapsto> Shard_generation_content entries)"
    using shared'_eq by simp
  have assigned': "shard_assigned shared' snapshot index shard"
    using assigned shared'_eq by (simp add: shard_assigned_def)
  have listed: "listed_files entries \<subseteq> listed_files history \<union> files"
    unfolding entries_def by (rule listed_files_with_added_snapshot_subset)
  have generation_ok: "shard_generation_blob_ok (shard_store shared') index shard new_generation"
  proof -
    have "stored_data_blobs index shard (listed_files entries)
          \<subseteq> stored_data_blobs index shard (listed_files history)"
      using listed agree by (auto simp: stored_data_blobs_def)
    with present show ?thesis
      using store_state' by (auto simp: shard_generation_blob_ok_def present_blobs_def)
  qed
  have snapshot_ok': "shard_snapshot_blob_ok (shard_store shared') index shard snapshot"
    using shard_snapshot_blob_ok_extends[OF _ snapshot_ok] store_state' absent_generation
    by (simp add: store_extends_write)
  have position: "shard_position_ok shared' moved"
    unfolding moved_def shard_position_ok.simps
    using assigned' generation_ok snapshot_ok' by simp
  have entries_name: "entries (snapshot_name_of snapshot) = Some files"
    by (simp add: entries_def with_added_snapshot_def)
  have entries_agree': "record_entries_agree (shard_store shared') moved"
    unfolding moved_def
    using store_state' agree entries_name entries_def
    by auto
  have chosen: "shard_position_uuids moved \<subseteq> chosen_uuids shared'"
    unfolding moved_def using shared'_eq by simp
  have own': "shard_record_matches_key (index, shard) moved"
    by (rule shard_record_matches_key_target) (simp add: moved_def)
  have sound: "shard_record_sound (index, shard) moved shared'"
    using own' position entries_agree' chosen by (simp add: shard_record_sound_def)
  have records'_eq: "records' = records((index, shard) \<mapsto> moved)"
    using records' by (simp add: moved_def)
  show ?thesis
  proof (rule guarantee_after_record_step[OF assms(1) records'_eq])
    show "store_extends (shard_store shared) (shard_store shared')"
      using store_state' absent_generation by (simp add: store_extends_write)
    show "chosen_uuids shared \<subseteq> chosen_uuids shared'" using shared'_eq by auto
    show "shard_snapshot_statuses shared' = shard_snapshot_statuses shared" using shared'_eq by simp
    show "\<not> overwrote_blob shared'" using shared'_eq no_overwrite by simp
    show "\<And>blob_name. shard_store shared blob_name = None
            \<Longrightarrow> shard_store shared' blob_name \<noteq> None
            \<Longrightarrow> blob_shard blob_name = Some (index, shard)"
      using store_state' by (auto split: if_splits)
    show "\<And>blob_name uuid. shard_store shared blob_name = None
            \<Longrightarrow> shard_store shared' blob_name \<noteq> None
            \<Longrightarrow> blob_uuid blob_name = Some uuid
            \<Longrightarrow> uuid \<in> chosen_uuids shared'"
      using store_state' shared'_eq by (auto split: if_splits)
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


text \<open>
  The failure of a shard snapshot (SH-G3): the record is removed and the status the master assigned is
  answered, like a report; the blobs the failed operation left are only new blobs in this shard's
  container (with used UUIDs), and the shard-level @{text "snap-"} blob of the failed snapshot, once
  its status is answered, is no longer owned by anything.
\<close>

lemma guarantee_after_failure_general:
  assumes guarantee: "shard_guarantee records shared"
    and target: "\<forall>operation. records (index, shard) = Some operation
                    \<longrightarrow> shard_position_target operation = (snapshot, index, shard)"
    and records': "records' = records((index, shard) := None)"
    and statuses': "shard_snapshot_statuses shared' = {status \<in> shard_snapshot_statuses
                                                                    shared.
                                                                    snapshot_status_target
                                                                    status \<noteq> (snapshot, index, shard)}"
    and store_ext: "store_extends (shard_store shared) (shard_store shared')"
    and used: "chosen_uuids shared \<subseteq> chosen_uuids shared'"
    and new_names: "\<And>blob_name. shard_store shared blob_name = None \<Longrightarrow> shard_store shared' blob_name \<noteq> None
        \<Longrightarrow> blob_shard blob_name = Some (index, shard)
          \<and> (\<forall>uuid. blob_uuid blob_name = Some uuid \<longrightarrow> uuid \<in> chosen_uuids shared')
          \<and> (\<forall>other_snapshot other_index other_shard.
               blob_name = Shard_snapshot_blob other_index other_shard other_snapshot
               \<longrightarrow> (other_snapshot, other_index, other_shard) = (snapshot, index, shard))"
    and not_overwritten: "\<not> overwrote_blob shared'"
  shows "shard_guarantee records' shared'"
proof -
  from guarantee have owned: "pending_snapshot_blobs_owned records shared"
    and generations: "pending_generations_ok shared"
    and uuids: "shard_blobs_uuids_used shared"
    by (simp_all add: shard_guarantee_def)
  have snapshot_statuses_subset: "\<And>status. status \<in> shard_snapshot_statuses shared' \<Longrightarrow> status \<in> shard_snapshot_statuses shared"
    using statuses' by simp
  have snapshot_statuses_other: "\<And>status. status \<in> shard_snapshot_statuses shared'
      \<Longrightarrow> snapshot_status_target status \<noteq> (snapshot, index, shard)"
    using statuses' by simp
  have sound': "\<And>other operation. records' other = Some operation
        \<Longrightarrow> shard_record_sound other operation shared'"
  proof -
    fix other other_operation
    assume "records' other = Some other_operation"
    with records' have old_other: "records other = Some other_operation"
      and different: "other \<noteq> (index, shard)" by (auto split: if_splits)
    from shard_guarantee_sound[OF guarantee old_other]
    have sound: "shard_record_sound other other_operation shared" .
    then have own: "shard_record_matches_key other other_operation" by (simp add: shard_record_sound_def)
    show "shard_record_sound other other_operation shared'"
    proof (rule record_sound_extends[OF sound store_ext used])
      fix blob_name
      assume "shard_store shared blob_name = None" "shard_store shared' blob_name \<noteq> None"
      from new_names[OF this] different own show "blob_name \<notin> shard_position_blobs other_operation"
        by (auto simp: shard_record_matches_key_def)
    next
      fix other_snapshot other_index other_shard
      assume other_target: "shard_position_target other_operation = (other_snapshot, other_index, other_shard)"
        and "shard_assigned shared other_snapshot other_index other_shard"
      then obtain previous where status: "Init_shard_snapshot_status
                                              other_snapshot
                                              other_index
                                              other_shard
                                              previous
                                           \<in> shard_snapshot_statuses shared"
        by (auto simp: shard_assigned_def)
      from shard_record_matches_key_key[OF own other_target] different
      have "(other_index, other_shard) \<noteq> (index, shard)" by simp
      with status statuses' show "shard_assigned shared' other_snapshot other_index other_shard"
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
    have present0: "shard_store shared (Shard_snapshot_blob other_index other_shard other_snapshot) \<noteq> None"
    proof (rule ccontr)
      assume "\<not> ?thesis"
      then have "shard_store shared (Shard_snapshot_blob other_index other_shard other_snapshot) = None" by simp
      from new_names[OF this present] not_reported
      show False by blast
    qed
    from owned[unfolded pending_snapshot_blobs_owned_def, rule_format, OF status present0]
    obtain other_operation where other_operation: "records (other_index, other_shard) = Some other_operation"
      and other_target: "shard_position_target other_operation = (other_snapshot, other_index, other_shard)"
      and written: "shard_position_written other_operation" by blast
    have different: "(other_index, other_shard) \<noteq> (index, shard)"
    proof
      assume same: "(other_index, other_shard) = (index, shard)"
      with other_operation have "records (index, shard) = Some other_operation" by simp
      from target[rule_format, OF this] other_target same
      have "other_snapshot = snapshot" by simp
      with not_reported same show False by simp
    qed
    with other_operation other_target written records'
    show "\<exists>operation. records' (other_index, other_shard) = Some operation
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
    with generations show "shard_generation_blob_ok
                               (shard_store shared')
                               other_index
                               other_shard
                               uuid"
      using shard_generation_blob_ok_extends[OF store_ext]
      unfolding pending_generations_ok_def by blast
  qed
  have uuids': "shard_blobs_uuids_used shared'"
    unfolding shard_blobs_uuids_used_def
  proof (intro allI impI)
    fix blob_name uuid
    assume present': "shard_store shared' blob_name \<noteq> None"
      and shard: "blob_shard blob_name \<noteq> None" and named: "blob_uuid blob_name = Some uuid"
    show "uuid \<in> chosen_uuids shared'"
    proof (cases "shard_store shared blob_name = None")
      case True
      from new_names[OF True present'] named show ?thesis by blast
    next
      case False
      with uuids shard named have "uuid \<in> chosen_uuids shared"
        unfolding shard_blobs_uuids_used_def by blast
      with used show ?thesis by blast
    qed
  qed
  show ?thesis
    unfolding shard_guarantee_def using sound' owned' generations' uuids' not_overwritten by blast
qed

lemma guarantee_after_failure:
  assumes guarantee: "shard_guarantee records shared"
    and current: "records (index, shard) = Some operation"
    and target: "shard_position_target operation = (snapshot, index, shard)"
    and records': "records' = records((index, shard) := None)"
    and statuses': "shard_snapshot_statuses shared' = {status \<in> shard_snapshot_statuses
                                                                    shared.
                                                                    snapshot_status_target
                                                                    status \<noteq> (snapshot, index, shard)}"
    and store_ext: "store_extends (shard_store shared) (shard_store shared')"
    and used: "chosen_uuids shared \<subseteq> chosen_uuids shared'"
    and new_names: "\<And>blob_name. shard_store shared blob_name = None \<Longrightarrow> shard_store shared' blob_name \<noteq> None
        \<Longrightarrow> blob_shard blob_name = Some (index, shard)
          \<and> (\<forall>uuid. blob_uuid blob_name = Some uuid \<longrightarrow> uuid \<in> chosen_uuids shared')
          \<and> (\<forall>other_snapshot other_index other_shard.
               blob_name = Shard_snapshot_blob other_index other_shard other_snapshot
               \<longrightarrow> (other_snapshot, other_index, other_shard) = (snapshot, index, shard))"
    and not_overwritten: "\<not> overwrote_blob shared'"
  shows "shard_guarantee records' shared'"
proof -
  from target have "\<forall>operation. records (index, shard) = Some operation
                      \<longrightarrow> shard_position_target operation = (snapshot, index, shard)"
    using current by simp
  from guarantee_after_failure_general[OF guarantee this records' statuses' store_ext used new_names not_overwritten]
  show ?thesis .
qed

text \<open>
  Each failure rule keeps the guarantee. A failed write of a name that holds no blob leaves no
  blob, a complete blob or a partial one; the names are absent beforehand because the record's own
  invariants say so (the generation blob's UUID is unused, an outstanding data blob is absent, the
  shard-level @{text "snap-"} blob is not owned by any other record).
\<close>

lemma failed_write_cases:
  assumes "(Write_failed, store') \<in> write_blob False blob_name content store" and "store blob_name = None"
  shows "store' = store \<or> (\<exists>new_content. store' = store(blob_name \<mapsto> new_content))"
  using assms
  by (auto simp: write_blob_def write_blob_atomic_def write_blob_effect_def write_blob_response_def split: if_splits)

lemma failed_write_frame:
  assumes "(Write_failed, store') \<in> write_blob False blob_name content store"
  shows "store' = store \<or> (\<exists>new_content. store' = store(blob_name \<mapsto> new_content))"
  using assms
  by (auto simp: write_blob_def write_blob_atomic_def write_blob_effect_def write_blob_response_def split: if_splits)

lemma failed_write_extends:
  assumes "store' = store \<or> (\<exists>new_content. store' = store(blob_name \<mapsto> new_content))" and "store blob_name = None"
  shows "store_extends store store'"
  using assms by (auto simp: store_extends_def)


lemma fail_shard_base_guarantee:
  assumes guarantee: "shard_guarantee records shared"
    and "fail_read_history snapshot index shard records shared records' shared'
         \<or> fail_write_generation snapshot index shard records shared records' shared'
         \<or> fail_upload_data snapshot index shard records shared records' shared'
         \<or> fail_write_shard_level_snapshot_blob snapshot index shard records shared records' shared'
         \<or> abandon_shard_snapshot snapshot index shard records shared records' shared'"
  shows "shard_guarantee records' shared'"
proof -
  from guarantee have uuids: "shard_blobs_uuids_used shared"
    and no_overwrite: "\<not> overwrote_blob shared"
    and owned: "pending_snapshot_blobs_owned records shared"
    by (simp_all add: shard_guarantee_def)
  from assms(2) consider (read) previous where
      "records (index, shard) = Some (Read_history snapshot index shard previous)"
      "records' = records((index, shard) := None)"
      "shared' = answer_shard_status snapshot index shard shared"
    | (write_generation) history new_generation reused new_files repository_store' where
      "records (index, shard) = Some (Write_generation snapshot index shard history)"
      "new_generation \<notin> chosen_uuids shared"
      "(Write_failed, repository_store') \<in> write_blob
                                               False
                                               (Shard_generation_blob index shard new_generation)
                                               (Shard_generation_content (with_added_snapshot
                                                                              history
                                                                              (snapshot_name_of snapshot)
                                                                              (reused \<union> new_files)))
                                               (shard_store shared)"
      "records' = records((index, shard) := None)"
      "shared' = answer_shard_status
                     snapshot
                     index
                     shard
                     (shared\<lparr>
                       shard_store    := repository_store',
                       chosen_uuids   := chosen_uuids shared \<union> insert new_generation (data_file_uuid ` new_files),
                       overwrote_blob := (overwrote_blob shared
                                          \<or> shard_store shared (Shard_generation_blob
                                                                    index
                                                                    shard
                                                                    new_generation) \<noteq> None)
                     \<rparr>)"
    | (upload) new_generation files outstanding history uuid repository_store' where
      "records (index, shard) = Some (Upload_data
                                          snapshot
                                          index
                                          shard
                                          new_generation
                                          files
                                          outstanding
                                          history)"
      "uuid \<in> outstanding"
      "(Write_failed, repository_store') \<in> write_blob
                                               False
                                               (Data_blob index shard uuid)
                                               Data_content
                                               (shard_store shared)"
      "records' = records((index, shard) := None)"
      "shared' = answer_shard_status
                     snapshot
                     index
                     shard
                     (shared\<lparr>
                       shard_store    := repository_store',
                       overwrote_blob := (overwrote_blob shared
                                          \<or> shard_store shared (Data_blob index shard uuid) \<noteq> None)
                     \<rparr>)"
    | (snapshot_blob) new_generation files history repository_store' where
      "records (index, shard) = Some (Upload_data
                                          snapshot
                                          index
                                          shard
                                          new_generation
                                          files
                                          {}
                                          history)"
      "(Write_failed, repository_store') \<in> write_blob
                                               False
                                               (Shard_snapshot_blob index shard snapshot)
                                               (Shard_snapshot_content files)
                                               (shard_store shared)"
      "records' = records((index, shard) := None)"
      "shared' = answer_shard_status
                     snapshot
                     index
                     shard
                     (shared\<lparr>
                       shard_store    := repository_store',
                       overwrote_blob := (overwrote_blob shared
                                          \<or> shard_store shared (Shard_snapshot_blob
                                                                    index
                                                                    shard
                                                                    snapshot) \<noteq> None)
                     \<rparr>)"
    | (abandon)
      "\<forall>operation. records (index, shard) = Some operation
          \<longrightarrow> shard_position_target operation = (snapshot, index, shard)"
      "records' = records((index, shard) := None)"
      "shared' = answer_shard_status snapshot index shard shared"
    unfolding fail_read_history_def fail_write_generation_def
      fail_upload_data_def fail_write_shard_level_snapshot_blob_def abandon_shard_snapshot_def by blast
  then show ?thesis
  proof cases
    case abandon
    show ?thesis
    proof (rule guarantee_after_failure_general[OF guarantee abandon(1) abandon(2)])
      show "shard_snapshot_statuses shared' = {status \<in> shard_snapshot_statuses
                                                            shared.
                                                            snapshot_status_target
                                                            status \<noteq> (snapshot, index, shard)}"
        using abandon(3) by (simp add: answer_shard_status_def)
      show "store_extends (shard_store shared) (shard_store shared')"
        using abandon(3) by (simp add: answer_shard_status_def store_extends_refl)
      show "chosen_uuids shared \<subseteq> chosen_uuids shared'" using abandon(3) by (simp add: answer_shard_status_def)
      show "\<not> overwrote_blob shared'" using abandon(3) no_overwrite by (simp add: answer_shard_status_def)
      show "\<And>blob_name. shard_store shared blob_name = None \<Longrightarrow> shard_store shared' blob_name \<noteq> None
          \<Longrightarrow> blob_shard blob_name = Some (index, shard)
            \<and> (\<forall>uuid. blob_uuid blob_name = Some uuid \<longrightarrow> uuid \<in> chosen_uuids shared')
            \<and> (\<forall>other_snapshot other_index other_shard.
                 blob_name = Shard_snapshot_blob other_index other_shard other_snapshot
                 \<longrightarrow> (other_snapshot, other_index, other_shard) = (snapshot, index, shard))"
        using abandon(3) by (simp add: answer_shard_status_def)
    qed
  next
    case read
    show ?thesis
    proof (rule guarantee_after_failure[OF guarantee read(1) _ read(2)])
      show "shard_position_target (Read_history snapshot index shard previous) = (snapshot, index, shard)" by simp
      show "shard_snapshot_statuses shared' = {status \<in> shard_snapshot_statuses
                                                            shared.
                                                            snapshot_status_target
                                                            status \<noteq> (snapshot, index, shard)}"
        using read(3) by (simp add: answer_shard_status_def)
      show "store_extends (shard_store shared) (shard_store shared')"
        using read(3) by (simp add: answer_shard_status_def store_extends_refl)
      show "chosen_uuids shared \<subseteq> chosen_uuids shared'" using read(3) by (simp add: answer_shard_status_def)
      show "\<not> overwrote_blob shared'" using read(3) no_overwrite by (simp add: answer_shard_status_def)
      show "\<And>blob_name. shard_store shared blob_name = None \<Longrightarrow> shard_store shared' blob_name \<noteq> None
          \<Longrightarrow> blob_shard blob_name = Some (index, shard)
            \<and> (\<forall>uuid. blob_uuid blob_name = Some uuid \<longrightarrow> uuid \<in> chosen_uuids shared')
            \<and> (\<forall>other_snapshot other_index other_shard.
                 blob_name = Shard_snapshot_blob other_index other_shard other_snapshot
                 \<longrightarrow> (other_snapshot, other_index, other_shard) = (snapshot, index, shard))"
        using read(3) by (simp add: answer_shard_status_def)
    qed
  next
    case write_generation
    let ?name = "Shard_generation_blob index shard new_generation"
    have absent: "shard_store shared ?name = None"
    proof (rule ccontr)
      assume "shard_store shared ?name \<noteq> None"
      from uuids[unfolded shard_blobs_uuids_used_def, rule_format, OF this] write_generation(2)
      show False by simp
    qed
    from failed_write_cases[OF write_generation(3) absent]
    have cases: "repository_store' = shard_store shared
                 \<or> (\<exists>new_content. repository_store' = (shard_store shared)(?name \<mapsto> new_content))" .
    from failed_write_extends[OF cases absent] have extends: "store_extends (shard_store shared) repository_store'" .
    have store_eq: "shard_store shared' = repository_store'" using write_generation(5) by (simp add: answer_shard_status_def)
    have chosen_eq: "chosen_uuids shared' = chosen_uuids shared \<union> insert new_generation (data_file_uuid ` new_files)"
      using write_generation(5) by (simp add: answer_shard_status_def)
    show ?thesis
    proof (rule guarantee_after_failure[OF guarantee write_generation(1) _ write_generation(4)])
      show "shard_position_target (Write_generation snapshot index shard history) = (snapshot, index, shard)" by simp
      show "shard_snapshot_statuses shared' = {status \<in> shard_snapshot_statuses
                                                            shared.
                                                            snapshot_status_target
                                                            status \<noteq> (snapshot, index, shard)}"
        using write_generation(5) by (simp add: answer_shard_status_def)
      show "store_extends (shard_store shared) (shard_store shared')" using extends store_eq by simp
      show "chosen_uuids shared \<subseteq> chosen_uuids shared'" using chosen_eq by blast
      show "\<not> overwrote_blob shared'" using write_generation(5) no_overwrite absent by (simp add: answer_shard_status_def)
      fix blob_name
      assume "shard_store shared blob_name = None" "shard_store shared' blob_name \<noteq> None"
      with cases store_eq have "blob_name = ?name" by (auto split: if_splits)
      then show "blob_shard blob_name = Some (index, shard)
                 \<and> (\<forall>uuid. blob_uuid blob_name = Some uuid \<longrightarrow> uuid \<in> chosen_uuids shared')
                 \<and> (\<forall>other_snapshot other_index other_shard.
                      blob_name = Shard_snapshot_blob other_index other_shard other_snapshot
                      \<longrightarrow> (other_snapshot, other_index, other_shard) = (snapshot, index, shard))"
        using chosen_eq by simp
    qed
  next
    case upload
    let ?name = "Data_blob index shard uuid"
    from shard_guarantee_sound[OF guarantee upload(1)]
    have sound: "shard_record_sound
                     (index, shard)
                     (Upload_data snapshot index shard new_generation files outstanding history)
                     shared" .
    then have absent: "shard_store shared ?name = None" and chosen: "uuid \<in> chosen_uuids shared"
      using upload(2) by (auto simp: shard_record_sound_def)
    from failed_write_cases[OF upload(3) absent]
    have cases: "repository_store' = shard_store shared
                 \<or> (\<exists>new_content. repository_store' = (shard_store shared)(?name \<mapsto> new_content))" .
    from failed_write_extends[OF cases absent] have extends: "store_extends (shard_store shared) repository_store'" .
    have store_eq: "shard_store shared' = repository_store'" using upload(5) by (simp add: answer_shard_status_def)
    have chosen_eq: "chosen_uuids shared' = chosen_uuids shared" using upload(5) by (simp add: answer_shard_status_def)
    show ?thesis
    proof (rule guarantee_after_failure[OF guarantee upload(1) _ upload(4)])
      show "shard_position_target (Upload_data
                                       snapshot
                                       index
                                       shard
                                       new_generation
                                       files
                                       outstanding
                                       history)
            =
             (snapshot, index, shard)" by simp
      show "shard_snapshot_statuses shared' = {status \<in> shard_snapshot_statuses
                                                            shared.
                                                            snapshot_status_target
                                                            status \<noteq> (snapshot, index, shard)}"
        using upload(5) by (simp add: answer_shard_status_def)
      show "store_extends (shard_store shared) (shard_store shared')" using extends store_eq by simp
      show "chosen_uuids shared \<subseteq> chosen_uuids shared'" using chosen_eq by simp
      show "\<not> overwrote_blob shared'" using upload(5) no_overwrite absent by (simp add: answer_shard_status_def)
      fix blob_name
      assume "shard_store shared blob_name = None" "shard_store shared' blob_name \<noteq> None"
      with cases store_eq have "blob_name = ?name" by (auto split: if_splits)
      then show "blob_shard blob_name = Some (index, shard)
                 \<and> (\<forall>uuid. blob_uuid blob_name = Some uuid \<longrightarrow> uuid \<in> chosen_uuids shared')
                 \<and> (\<forall>other_snapshot other_index other_shard.
                      blob_name = Shard_snapshot_blob other_index other_shard other_snapshot
                      \<longrightarrow> (other_snapshot, other_index, other_shard) = (snapshot, index, shard))"
        using chosen_eq chosen by simp
    qed
  next
    case snapshot_blob
    let ?name = "Shard_snapshot_blob index shard snapshot"
    from shard_guarantee_sound[OF guarantee snapshot_blob(1)]
    have sound: "shard_record_sound
                     (index, shard)
                     (Upload_data snapshot index shard new_generation files {} history)
                     shared" .
    then obtain previous where status: "Init_shard_snapshot_status snapshot index shard previous \<in> shard_snapshot_statuses shared"
      by (auto simp: shard_record_sound_def shard_assigned_def)
    have absent: "shard_store shared ?name = None"
    proof (rule ccontr)
      assume present: "shard_store shared ?name \<noteq> None"
      from owned[unfolded pending_snapshot_blobs_owned_def, rule_format, OF status present] snapshot_blob(1)
      show False by auto
    qed
    from failed_write_cases[OF snapshot_blob(2) absent]
    have cases: "repository_store' = shard_store shared
                 \<or> (\<exists>new_content. repository_store' = (shard_store shared)(?name \<mapsto> new_content))" .
    from failed_write_extends[OF cases absent] have extends: "store_extends (shard_store shared) repository_store'" .
    have store_eq: "shard_store shared' = repository_store'" using snapshot_blob(4) by (simp add: answer_shard_status_def)
    have chosen_eq: "chosen_uuids shared' = chosen_uuids shared" using snapshot_blob(4) by (simp add: answer_shard_status_def)
    show ?thesis
    proof (rule guarantee_after_failure[OF guarantee snapshot_blob(1) _ snapshot_blob(3)])
      show "shard_position_target (Upload_data snapshot index shard new_generation files {} history)
            = (snapshot, index, shard)" by simp
      show "shard_snapshot_statuses shared' = {status \<in> shard_snapshot_statuses
                                                            shared.
                                                            snapshot_status_target
                                                            status \<noteq> (snapshot, index, shard)}"
        using snapshot_blob(4) by (simp add: answer_shard_status_def)
      show "store_extends (shard_store shared) (shard_store shared')" using extends store_eq by simp
      show "chosen_uuids shared \<subseteq> chosen_uuids shared'" using chosen_eq by simp
      show "\<not> overwrote_blob shared'" using snapshot_blob(4) no_overwrite absent by (simp add: answer_shard_status_def)
      fix blob_name
      assume "shard_store shared blob_name = None" "shard_store shared' blob_name \<noteq> None"
      with cases store_eq have "blob_name = ?name" by (auto split: if_splits)
      then show "blob_shard blob_name = Some (index, shard)
                 \<and> (\<forall>uuid. blob_uuid blob_name = Some uuid \<longrightarrow> uuid \<in> chosen_uuids shared')
                 \<and> (\<forall>other_snapshot other_index other_shard.
                      blob_name = Shard_snapshot_blob other_index other_shard other_snapshot
                      \<longrightarrow> (other_snapshot, other_index, other_shard) = (snapshot, index, shard))"
        by simp
    qed
  qed
qed

lemma fail_clone_shard_guarantee:
  assumes guarantee: "shard_guarantee records shared"
    and "fail_write_clone_snapshot_blob snapshot index shard records shared records' shared'
         \<or> fail_write_clone_generation_blob snapshot index shard records shared records' shared'"
  shows "shard_guarantee records' shared'"
proof -
  from guarantee have uuids: "shard_blobs_uuids_used shared"
    and no_overwrite: "\<not> overwrote_blob shared"
    and owned: "pending_snapshot_blobs_owned records shared"
    by (simp_all add: shard_guarantee_def)
  from assms(2) show ?thesis
  proof
    assume "fail_write_clone_snapshot_blob snapshot index shard records shared records' shared'"
    then obtain history files repository_store' where
      current: "records (index, shard) = Some (Clone_write_snapshot
                                                   snapshot
                                                   index
                                                   shard
                                                   history
                                                   files)"
      and failed: "(Write_failed, repository_store') \<in> write_blob
                                                           False
                                                           (Shard_snapshot_blob index shard snapshot)
                                                           (Shard_snapshot_content files)
                                                           (shard_store shared)"
      and records': "records' = records((index, shard) := None)"
      and shared': "shared' = answer_shard_status
                                  snapshot
                                  index
                                  shard
                                  (shared\<lparr>
                                    shard_store    := repository_store',
                                    overwrote_blob := (overwrote_blob shared
                                                       \<or> shard_store shared (Shard_snapshot_blob
                                                                                 index
                                                                                 shard
                                                                                 snapshot) \<noteq> None)
                                  \<rparr>)"
      unfolding fail_write_clone_snapshot_blob_def by blast
    let ?name = "Shard_snapshot_blob index shard snapshot"
    from shard_guarantee_sound[OF guarantee current]
    obtain previous where status: "Init_shard_snapshot_status snapshot index shard previous \<in> shard_snapshot_statuses shared"
      by (auto simp: shard_record_sound_def shard_assigned_def)
    have absent: "shard_store shared ?name = None"
    proof (rule ccontr)
      assume present: "shard_store shared ?name \<noteq> None"
      from owned[unfolded pending_snapshot_blobs_owned_def, rule_format, OF status present] current
      show False by auto
    qed
    from failed_write_cases[OF failed absent]
    have cases: "repository_store' = shard_store shared
                 \<or> (\<exists>new_content. repository_store' = (shard_store shared)(?name \<mapsto> new_content))" .
    from failed_write_extends[OF cases absent] have extends: "store_extends (shard_store shared) repository_store'" .
    have store_eq: "shard_store shared' = repository_store'" using shared' by (simp add: answer_shard_status_def)
    have chosen_eq: "chosen_uuids shared' = chosen_uuids shared" using shared' by (simp add: answer_shard_status_def)
    show ?thesis
    proof (rule guarantee_after_failure[OF guarantee current _ records'])
      show "shard_position_target (Clone_write_snapshot snapshot index shard history files)
            = (snapshot, index, shard)" by simp
      show "shard_snapshot_statuses shared' = {status \<in> shard_snapshot_statuses
                                                            shared.
                                                            snapshot_status_target
                                                            status \<noteq> (snapshot, index, shard)}"
        using shared' by (simp add: answer_shard_status_def)
      show "store_extends (shard_store shared) (shard_store shared')" using extends store_eq by simp
      show "chosen_uuids shared \<subseteq> chosen_uuids shared'" using chosen_eq by simp
      show "\<not> overwrote_blob shared'" using shared' no_overwrite absent by (simp add: answer_shard_status_def)
      fix blob_name
      assume "shard_store shared blob_name = None" "shard_store shared' blob_name \<noteq> None"
      with cases store_eq have "blob_name = ?name" by (auto split: if_splits)
      then show "blob_shard blob_name = Some (index, shard)
                 \<and> (\<forall>uuid. blob_uuid blob_name = Some uuid \<longrightarrow> uuid \<in> chosen_uuids shared')
                 \<and> (\<forall>other_snapshot other_index other_shard.
                      blob_name = Shard_snapshot_blob other_index other_shard other_snapshot
                      \<longrightarrow> (other_snapshot, other_index, other_shard) = (snapshot, index, shard))"
        by simp
    qed
  next
    assume "fail_write_clone_generation_blob snapshot index shard records shared records' shared'"
    then obtain history files new_generation repository_store' where
      current: "records (index, shard) = Some (Clone_write_generation
                                                   snapshot
                                                   index
                                                   shard
                                                   history
                                                   files)"
      and fresh: "new_generation \<notin> chosen_uuids shared"
      and failed: "(Write_failed, repository_store') \<in> write_blob
                                                           False
                                                           (Shard_generation_blob
                                                                index
                                                                shard
                                                                new_generation)
                                                           (Shard_generation_content (with_added_snapshot
                                                                                          history
                                                                                          (snapshot_name_of snapshot)
                                                                                          files))
                                                           (shard_store shared)"
      and records': "records' = records((index, shard) := None)"
      and shared': "shared' = answer_shard_status
                                  snapshot
                                  index
                                  shard
                                  (shared\<lparr>
                                    shard_store    := repository_store',
                                    chosen_uuids   := insert new_generation (chosen_uuids shared),
                                    overwrote_blob := (overwrote_blob shared
                                                       \<or> shard_store shared (Shard_generation_blob
                                                                                 index
                                                                                 shard
                                                                                 new_generation) \<noteq> None)
                                  \<rparr>)"
      unfolding fail_write_clone_generation_blob_def by blast
    let ?name = "Shard_generation_blob index shard new_generation"
    have absent: "shard_store shared ?name = None"
    proof (rule ccontr)
      assume "shard_store shared ?name \<noteq> None"
      from uuids[unfolded shard_blobs_uuids_used_def, rule_format, OF this] fresh
      show False by simp
    qed
    from failed_write_cases[OF failed absent]
    have cases: "repository_store' = shard_store shared
                 \<or> (\<exists>new_content. repository_store' = (shard_store shared)(?name \<mapsto> new_content))" .
    from failed_write_extends[OF cases absent] have extends: "store_extends (shard_store shared) repository_store'" .
    have store_eq: "shard_store shared' = repository_store'" using shared' by (simp add: answer_shard_status_def)
    have chosen_eq: "chosen_uuids shared' = insert new_generation (chosen_uuids shared)"
      using shared' by (simp add: answer_shard_status_def)
    show ?thesis
    proof (rule guarantee_after_failure[OF guarantee current _ records'])
      show "shard_position_target (Clone_write_generation snapshot index shard history files)
            = (snapshot, index, shard)" by simp
      show "shard_snapshot_statuses shared' = {status \<in> shard_snapshot_statuses
                                                            shared.
                                                            snapshot_status_target
                                                            status \<noteq> (snapshot, index, shard)}"
        using shared' by (simp add: answer_shard_status_def)
      show "store_extends (shard_store shared) (shard_store shared')" using extends store_eq by simp
      show "chosen_uuids shared \<subseteq> chosen_uuids shared'" using chosen_eq by blast
      show "\<not> overwrote_blob shared'" using shared' no_overwrite absent by (simp add: answer_shard_status_def)
      fix blob_name
      assume "shard_store shared blob_name = None" "shard_store shared' blob_name \<noteq> None"
      with cases store_eq have "blob_name = ?name" by (auto split: if_splits)
      then show "blob_shard blob_name = Some (index, shard)
                 \<and> (\<forall>uuid. blob_uuid blob_name = Some uuid \<longrightarrow> uuid \<in> chosen_uuids shared')
                 \<and> (\<forall>other_snapshot other_index other_shard.
                      blob_name = Shard_snapshot_blob other_index other_shard other_snapshot
                      \<longrightarrow> (other_snapshot, other_index, other_shard) = (snapshot, index, shard))"
        using chosen_eq by simp
    qed
  qed
qed

lemma fail_shard_snapshot_guarantee:
  assumes "shard_guarantee records shared"
    and "fail_shard_snapshot snapshot index shard records shared records' shared'"
  shows "shard_guarantee records' shared'"
  using assms fail_shard_base_guarantee[OF assms(1)] fail_clone_shard_guarantee[OF assms(1)]
  unfolding fail_shard_snapshot_def by blast


text \<open>
  What every failure of a shard snapshot does, whatever the operation that failed: it ends the
  record of that shard, answers its status, only uses more UUIDs and leaves at most one blob in
  the container of that shard.
\<close>

lemma fail_shard_snapshot_effect:
  assumes "fail_shard_snapshot snapshot index shard records shared records' shared'"
  shows "(\<forall>operation. records (index, shard) = Some operation
                      \<longrightarrow> shard_position_target operation = (snapshot, index, shard))
         \<and> records' = records((index, shard) := None)
         \<and> shard_snapshot_statuses shared' = {status \<in> shard_snapshot_statuses
                                                           shared.
                                                           snapshot_status_target
                                                           status \<noteq> (snapshot, index, shard)}
         \<and> chosen_uuids shared \<subseteq> chosen_uuids shared'
         \<and> (shard_store shared' = shard_store shared
            \<or> (\<exists>blob_name content. shard_store shared' = (shard_store shared)(blob_name \<mapsto> content)
                                   \<and> blob_shard blob_name = Some (index, shard)
                                   \<and> (shard_store shared blob_name \<noteq> None \<longrightarrow> overwrote_blob shared')))
         \<and> (records (index, shard) = None \<longrightarrow> shard_store shared' = shard_store shared)"
  using assms unfolding fail_shard_snapshot_def
proof (elim disjE)
  assume "fail_read_history snapshot index shard records shared records' shared'"
  then show ?thesis unfolding fail_read_history_def answer_shard_status_def by auto
next
  assume "fail_write_generation snapshot index shard records shared records' shared'"
  then obtain history new_generation reused new_files repository_store' where
    "records (index, shard) = Some (Write_generation snapshot index shard history)"
    and written: "(Write_failed, repository_store') \<in> write_blob
                                                          False
                                                          (Shard_generation_blob
                                                               index
                                                               shard
                                                               new_generation)
                                                          (Shard_generation_content (with_added_snapshot
                                                                                         history
                                                                                         (snapshot_name_of snapshot)
                                                                                         (reused \<union> new_files)))
                                                          (shard_store shared)"
    and "records' = records((index, shard) := None)"
    and "shared' = answer_shard_status
                       snapshot
                       index
                       shard
                       (shared\<lparr>
                         shard_store    := repository_store',
                         chosen_uuids   := chosen_uuids shared \<union> insert new_generation (data_file_uuid ` new_files),
                         overwrote_blob := (overwrote_blob shared
                                            \<or> shard_store shared (Shard_generation_blob
                                                                      index
                                                                      shard
                                                                      new_generation) \<noteq> None)
                       \<rparr>)"
    unfolding fail_write_generation_def by blast
  with failed_write_frame[OF written] show ?thesis unfolding answer_shard_status_def by auto
next
  assume "fail_upload_data snapshot index shard records shared records' shared'"
  then obtain new_generation files outstanding history file_uuid repository_store' where
    "records (index, shard) = Some (Upload_data
                                        snapshot
                                        index
                                        shard
                                        new_generation
                                        files
                                        outstanding
                                        history)"
    and written: "(Write_failed, repository_store') \<in> write_blob
                                                          False
                                                          (Data_blob index shard file_uuid)
                                                          Data_content
                                                          (shard_store shared)"
    and "records' = records((index, shard) := None)"
    and "shared' = answer_shard_status
                       snapshot
                       index
                       shard
                       (shared\<lparr>
                         shard_store    := repository_store',
                         overwrote_blob := (overwrote_blob shared
                                            \<or> shard_store shared (Data_blob index shard file_uuid) \<noteq> None)
                       \<rparr>)"
    unfolding fail_upload_data_def by blast
  with failed_write_frame[OF written] show ?thesis unfolding answer_shard_status_def by auto
next
  assume "fail_write_shard_level_snapshot_blob snapshot index shard records shared records' shared'"
  then obtain new_generation files history repository_store' where
    "records (index, shard) = Some (Upload_data snapshot index shard new_generation files {} history)"
    and written: "(Write_failed, repository_store') \<in> write_blob
                                                          False
                                                          (Shard_snapshot_blob index shard snapshot)
                                                          (Shard_snapshot_content files)
                                                          (shard_store shared)"
    and "records' = records((index, shard) := None)"
    and "shared' = answer_shard_status
                       snapshot
                       index
                       shard
                       (shared\<lparr>
                         shard_store    := repository_store',
                         overwrote_blob := (overwrote_blob shared
                                            \<or> shard_store shared (Shard_snapshot_blob
                                                                      index
                                                                      shard
                                                                      snapshot) \<noteq> None)
                       \<rparr>)"
    unfolding fail_write_shard_level_snapshot_blob_def by blast
  with failed_write_frame[OF written] show ?thesis unfolding answer_shard_status_def by auto
 next
  assume "abandon_shard_snapshot snapshot index shard records shared records' shared'"
  then show ?thesis unfolding abandon_shard_snapshot_def answer_shard_status_def by auto
next
  assume "fail_write_clone_snapshot_blob snapshot index shard records shared records' shared'"
  then obtain history files repository_store' where
    "records (index, shard) = Some (Clone_write_snapshot snapshot index shard history files)"
    and written: "(Write_failed, repository_store') \<in> write_blob
                                                          False
                                                          (Shard_snapshot_blob index shard snapshot)
                                                          (Shard_snapshot_content files)
                                                          (shard_store shared)"
    and "records' = records((index, shard) := None)"
    and "shared' = answer_shard_status
                       snapshot
                       index
                       shard
                       (shared\<lparr>
                         shard_store    := repository_store',
                         overwrote_blob := (overwrote_blob shared
                                            \<or> shard_store shared (Shard_snapshot_blob
                                                                      index
                                                                      shard
                                                                      snapshot) \<noteq> None)
                       \<rparr>)"
    unfolding fail_write_clone_snapshot_blob_def by blast
  with failed_write_frame[OF written] show ?thesis unfolding answer_shard_status_def by auto
next
  assume "fail_write_clone_generation_blob snapshot index shard records shared records' shared'"
  then obtain history files new_generation repository_store' where
    "records (index, shard) = Some (Clone_write_generation snapshot index shard history files)"
    and written: "(Write_failed, repository_store') \<in> write_blob
                                                          False
                                                          (Shard_generation_blob
                                                               index
                                                               shard
                                                               new_generation)
                                                          (Shard_generation_content (with_added_snapshot
                                                                                         history
                                                                                         (snapshot_name_of snapshot)
                                                                                         files))
                                                          (shard_store shared)"
    and "records' = records((index, shard) := None)"
    and "shared' = answer_shard_status
                       snapshot
                       index
                       shard
                       (shared\<lparr>
                         shard_store    := repository_store',
                         chosen_uuids   := insert new_generation (chosen_uuids shared),
                         overwrote_blob := (overwrote_blob shared
                                            \<or> shard_store shared (Shard_generation_blob
                                                                      index
                                                                      shard
                                                                      new_generation) \<noteq> None)
                       \<rparr>)"
    unfolding fail_write_clone_generation_blob_def by blast
  with failed_write_frame[OF written] show ?thesis unfolding answer_shard_status_def by auto
qed


end
