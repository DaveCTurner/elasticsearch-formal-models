theory Shard_Snapshotter_Footprint
  imports Shard_Snapshotter_Rely Shard_Snapshotter_Writes Repository_Data_Footprints
begin

section \<open>The footprint of the shard snapshotter\<close>

text \<open>
  The blobs the shard snapshots in flight currently rely on (D14). It is the union over the data
  node's records of the blobs a record relies on (@{const record_relied_blobs}), which are exactly
  the blobs the first conjunct of the rely, @{const rely_shard_history_stays}, keeps present: the
  shard generation blob a record reads and the data blobs it lists, the data blobs of the history
  it holds, the new generation blob it has written and the data blobs that blob lists (written or
  still to be written), and the shard-level @{text "snap-"} blob once written with the data blobs
  it lists. A blob stays in the footprint until the record reports its result, which removes the
  record.

  The footprint reads the local records and the blob store, and nothing else of the shared state:
  not the statuses, and not the ghosts. It reads the store through the content of the shard
  generation blobs and shard snapshot blobs of the records, because the data blobs a blob lists are
  named by its content. The blobs a status names (the previous generation of a shard that has not
  started) are not in it: the rely does not say that they stay (it says that every status names an
  intact generation, which the safe generation's data guarantees).
\<close>

definition shard_protects :: "shard_records \<Rightarrow> shard_shared \<Rightarrow> blob_name set"
  where "shard_protects records shared =
    (\<Union>key. case records key of
              None \<Rightarrow> {}
            | Some operation \<Rightarrow> record_relied_blobs (shard_store shared) operation)"

lemma shard_protects_store_only:
  assumes "shard_store shared' = shard_store shared"
  shows "shard_protects records shared' = shard_protects records shared"
  unfolding shard_protects_def assms ..

lemma shard_protects_record:
  assumes "records key = Some operation"
  shows "record_relied_blobs (shard_store shared) operation \<subseteq> shard_protects records shared"
proof
  fix blob_name
  assume "blob_name \<in> record_relied_blobs (shard_store shared) operation"
  with assms show "blob_name \<in> shard_protects records shared"
    unfolding shard_protects_def by (intro UN_I[of key]) simp_all
qed

subsection \<open>The blobs of a record whose content the footprint reads\<close>

text \<open>
  The footprint of a record reads the store at the shard generation blob and the shard snapshot blob
  the record relies on, to find the data blobs they list. A write elsewhere does not change it.
\<close>

lemma record_read_blobs_relied:
  "record_read_blobs operation \<subseteq> record_relied_blobs store operation"
  by (cases operation) auto

lemma record_read_blobs_in_shard:
  "blob_name \<in> record_read_blobs operation \<Longrightarrow> blob_shard blob_name \<noteq> None"
  by (cases operation) auto

lemma record_read_blobs_own_shard:
  assumes "shard_record_matches_key key operation" and "blob_name \<in> record_read_blobs operation"
  shows "blob_shard blob_name = Some key"
  using assms by (cases operation) (auto simp: shard_record_matches_key_def)

lemma record_relied_blobs_same:
  assumes "\<forall>blob_name \<in> record_read_blobs operation. store' blob_name = store blob_name"
  shows "record_relied_blobs store' operation = record_relied_blobs store operation"
proof (cases operation)
  case (Read_history snapshot index shard previous)
  with assms have "store' (Shard_generation_blob index shard previous)
                    = store (Shard_generation_blob index shard previous)" by simp
  then have "blob_children store' (Shard_generation_blob index shard previous)
              = blob_children store (Shard_generation_blob index shard previous)"
    by (rule blob_children_same_content)
  with Read_history show ?thesis by simp
next
  case (Write_generation snapshot index shard history)
  then show ?thesis by simp
next
  case (Upload_data snapshot index shard new files outstanding history)
  with assms have "store' (Shard_generation_blob index shard new)
                    = store (Shard_generation_blob index shard new)" by simp
  then have "blob_children store' (Shard_generation_blob index shard new)
              = blob_children store (Shard_generation_blob index shard new)"
    by (rule blob_children_same_content)
  with Upload_data show ?thesis by simp
next
  case (Report_result snapshot index shard new history)
  with assms have gen: "store' (Shard_generation_blob index shard new)
                         = store (Shard_generation_blob index shard new)"
    and snap: "store' (Shard_snapshot_blob index shard snapshot)
                = store (Shard_snapshot_blob index shard snapshot)" by simp_all
  from gen have "blob_children store' (Shard_generation_blob index shard new)
                  = blob_children store (Shard_generation_blob index shard new)"
    by (rule blob_children_same_content)
  moreover from snap have "blob_children store' (Shard_snapshot_blob index shard snapshot)
                            = blob_children store (Shard_snapshot_blob index shard snapshot)"
    by (rule blob_children_same_content)
  ultimately show ?thesis using Report_result by simp
next
  case (Clone_write_snapshot snapshot index shard history files)
  then show ?thesis by simp
next
  case (Clone_write_generation snapshot index shard history files)
  with assms have snap: "store' (Shard_snapshot_blob index shard snapshot)
                          = store (Shard_snapshot_blob index shard snapshot)" by simp
  then have "blob_children store' (Shard_snapshot_blob index shard snapshot)
              = blob_children store (Shard_snapshot_blob index shard snapshot)"
    by (rule blob_children_same_content)
  with Clone_write_generation show ?thesis by simp
qed

subsection \<open>Where the footprint changes\<close>

text \<open>
  A step of the shard snapshotter changes one record. The other records keep their footprint when
  the step writes a blob of the shard container of the changed record, because every record names
  blobs of its own shard container only (the clause @{const shard_record_matches_key} of the
  guarantee).
\<close>

lemma shard_protects_replace:
  assumes others: "\<And>other operation. other \<noteq> key \<Longrightarrow> records other = Some operation
                     \<Longrightarrow> \<forall>blob_name \<in> record_read_blobs operation.
                           shard_store shared' blob_name = shard_store shared blob_name"
    and update: "records' = records(key := new)"
  shows "shard_protects records' shared'
           \<subseteq> shard_protects records shared
             \<union> (case new of
                   None \<Rightarrow> {}
                 | Some operation \<Rightarrow> record_relied_blobs (shard_store shared') operation)"
proof
  fix blob_name
  assume "blob_name \<in> shard_protects records' shared'"
  then obtain other operation where
    has: "records' other = Some operation"
    and member: "blob_name \<in> record_relied_blobs (shard_store shared') operation"
    unfolding shard_protects_def by (auto split: option.splits)
  show "blob_name \<in> shard_protects records shared
          \<union> (case new of
                None \<Rightarrow> {}
              | Some operation \<Rightarrow> record_relied_blobs (shard_store shared') operation)"
  proof (cases "other = key")
    case True
    with has update member show ?thesis by simp
  next
    case False
    with has update have old: "records other = Some operation" by simp
    from record_relied_blobs_same[OF others[OF False old]] member
    have "blob_name \<in> record_relied_blobs (shard_store shared) operation" by simp
    with shard_protects_record[of records other operation shared, OF old]
    show ?thesis by blast
  qed
qed

lemma shard_protects_replace_some:
  assumes "\<And>other operation'. other \<noteq> key \<Longrightarrow> records other = Some operation'
             \<Longrightarrow> \<forall>blob_name \<in> record_read_blobs operation'.
                   shard_store shared' blob_name = shard_store shared blob_name"
    and "records' = records(key \<mapsto> operation)"
  shows "shard_protects records' shared'
           \<subseteq> shard_protects records shared \<union> record_relied_blobs (shard_store shared') operation"
  using shard_protects_replace[OF assms(1) assms(2)] by simp

lemma shard_protects_replace_none:
  assumes "\<And>other operation'. other \<noteq> key \<Longrightarrow> records other = Some operation'
             \<Longrightarrow> \<forall>blob_name \<in> record_read_blobs operation'.
                   shard_store shared' blob_name = shard_store shared blob_name"
    and "records' = records(key := None)"
  shows "shard_protects records' shared' \<subseteq> shard_protects records shared"
  using shard_protects_replace[OF assms(1) assms(2)] by simp

text \<open>
  A step that writes the blob @{text written}, of the shard container of @{text key}, leaves the
  read blobs of every other record alone.
\<close>

lemma other_records_read_blobs_same:
  assumes sound: "shard_guarantee records shared"
    and frame: "\<forall>blob_name. blob_name \<noteq> written
                  \<longrightarrow> shard_store shared' blob_name = shard_store shared blob_name"
    and written: "blob_shard written = Some key"
    and other: "other \<noteq> key" "records other = Some operation"
  shows "\<forall>blob_name \<in> record_read_blobs operation.
           shard_store shared' blob_name = shard_store shared blob_name"
proof
  fix blob_name
  assume read: "blob_name \<in> record_read_blobs operation"
  from shard_guarantee_sound[OF sound other(2)] have "shard_record_matches_key other operation"
    by (simp add: shard_record_sound_def)
  from record_read_blobs_own_shard[OF this read] written other(1)
  have "blob_name \<noteq> written" by auto
  with frame show "shard_store shared' blob_name = shard_store shared blob_name" by simp
qed

text \<open>A start adds exactly the blobs the new record relies on.\<close>

lemma shard_protects_insert:
  assumes "records key = None"
  shows "shard_protects (records(key \<mapsto> operation)) shared
          = shard_protects records shared \<union> record_relied_blobs (shard_store shared) operation"
proof (rule set_eqI)
  fix blob_name
  show "(blob_name \<in> shard_protects (records(key \<mapsto> operation)) shared)
        = (blob_name \<in> shard_protects records shared
           \<union> record_relied_blobs (shard_store shared) operation)"
  proof
    assume "blob_name \<in> shard_protects (records(key \<mapsto> operation)) shared"
    then obtain other operation' where has: "(records(key \<mapsto> operation)) other = Some operation'"
      and member: "blob_name \<in> record_relied_blobs (shard_store shared) operation'"
      unfolding shard_protects_def by (auto split: option.splits)
    show "blob_name \<in> shard_protects records shared
            \<union> record_relied_blobs (shard_store shared) operation"
    proof (cases "other = key")
      case True
      with has member show ?thesis by simp
    next
      case False
      with has have "records other = Some operation'" by simp
      with member show ?thesis
        using shard_protects_record[of records other operation' shared] by blast
    qed
  next
    assume "blob_name \<in> shard_protects records shared
              \<union> record_relied_blobs (shard_store shared) operation"
    then show "blob_name \<in> shard_protects (records(key \<mapsto> operation)) shared"
    proof
      assume "blob_name \<in> shard_protects records shared"
      then obtain other operation' where has: "records other = Some operation'"
        and member: "blob_name \<in> record_relied_blobs (shard_store shared) operation'"
        unfolding shard_protects_def by (auto split: option.splits)
      from has assms have "other \<noteq> key" by auto
      with has have "(records(key \<mapsto> operation)) other = Some operation'" by simp
      with member show ?thesis
        using shard_protects_record[of "records(key \<mapsto> operation)" other operation' shared] by blast
    next
      assume "blob_name \<in> record_relied_blobs (shard_store shared) operation"
      moreover have "(records(key \<mapsto> operation)) key = Some operation" by simp
      ultimately show ?thesis
        using shard_protects_record[of "records(key \<mapsto> operation)" key operation shared] by blast
    qed
  qed
qed

text \<open>
  A read of the previous shard generation blob replaces the record by one that holds the history, and
  the data blobs of the history are the ones the blob listed: the footprint does not grow.
\<close>

lemma shard_protects_read_history:
  assumes "read_shard_generation_blob records shared records' shared'"
    and "shard_guarantee records shared"
  shows "shard_protects records' shared' \<subseteq> shard_protects records shared"
proof -
  from assms(1) obtain snapshot index shard previous history where
    has_record: "records (index, shard) = Some (Read_history snapshot index shard previous)"
    and read: "(Blob_content (Shard_generation_content history), shard_store shared')
                \<in> read_blob (Shard_generation_blob index shard previous) (shard_store shared)"
    and update: "records' = records((index, shard) \<mapsto> Write_generation snapshot index shard history)"
    by (auto simp: read_shard_generation_blob_def)
  from read have store: "shard_store shared' = shard_store shared" by (simp add: read_blob_def)
  from read have content: "shard_store shared (Shard_generation_blob index shard previous)
                            = Some (Shard_generation_content history)"
    using read_blob_response(1)[OF read, of "Shard_generation_content history"] by simp
  have "shard_protects records' shared' \<subseteq> shard_protects records shared
          \<union> record_relied_blobs (shard_store shared')
              (Write_generation snapshot index shard history)"
    by (rule shard_protects_replace_some[where key = "(index, shard)"]) (simp_all add: store update)
  moreover have "record_relied_blobs (shard_store shared') (Write_generation
                                                                snapshot
                                                                index
                                                                shard
                                                                history)
                  \<subseteq> shard_protects records shared"
  proof -
    have "record_relied_blobs (shard_store shared) (Read_history snapshot index shard previous)
            \<subseteq> shard_protects records shared"
      by (rule shard_protects_record[of records "(index, shard)" _ shared, OF has_record])
    then show ?thesis using content store by (simp add: blob_children_def)
  qed
  ultimately show ?thesis by blast
qed

text \<open>
  The write of the new shard generation blob takes on the new blob and the data blobs the snapshot
  adds: the blob itself, and the stored files that are new. Every other blob the new generation blob
  lists was listed by the history, which the record already relied on.
\<close>

lemma shard_protects_write_generation:
  assumes "write_generation_blob records shared records' shared'"
    and "shard_guarantee records shared"
  shows "\<exists>index shard new_generation new_files.
           shard_protects records' shared'
             \<subseteq> shard_protects records shared
               \<union> insert (Shard_generation_blob index shard new_generation)
                    (stored_data_blobs index shard new_files)
           \<and> new_generation \<notin> chosen_uuids shared
           \<and> data_file_uuid ` new_files \<inter> chosen_uuids shared = {}"
proof -
  from assms(1) obtain snapshot index shard history new_generation reused new_files response
    where has_record: "records (index, shard) = Some (Write_generation snapshot index shard history)"
    and reused: "reused \<subseteq> listed_files history"
    and fresh_generation: "new_generation \<notin> chosen_uuids shared"
    and fresh_files: "data_file_uuid ` new_files \<inter> chosen_uuids shared = {}"
    and wrote: "(Write_succeeded, shard_store shared') \<in>
                  write_blob
                      False
                      (Shard_generation_blob index shard new_generation)
                      (Shard_generation_content
                         (with_added_snapshot
                              history
                              (snapshot_name_of snapshot)
                              (reused \<union> new_files)))
                      (shard_store shared)"
    and update: "records' = records((index, shard) \<mapsto> Upload_data
                                                         snapshot
                                                         index
                                                         shard
                                                         new_generation
                                                         (reused \<union> new_files)
                                                         {uuid. Stored_file uuid \<in> new_files}
                                                         history)"
    by (auto simp: write_generation_blob_def)
  from wrote have store: "shard_store shared' = (shard_store shared)
                            (Shard_generation_blob index shard new_generation
                               \<mapsto> Shard_generation_content
                                   (with_added_snapshot
                                        history
                                        (snapshot_name_of snapshot)
                                        (reused \<union> new_files)))"
    by (simp add: write_blob_overwrite)
  have frame: "\<forall>blob_name. blob_name \<noteq> Shard_generation_blob index shard new_generation
                 \<longrightarrow> shard_store shared' blob_name = shard_store shared blob_name"
    by (simp add: store)
  have "shard_protects records' shared' \<subseteq> shard_protects records shared
          \<union> record_relied_blobs (shard_store shared')
              (Upload_data
                   snapshot
                   index
                   shard
                   new_generation
                   (reused \<union> new_files)
                   {uuid. Stored_file uuid \<in> new_files}
                   history)"
    by (rule shard_protects_replace_some[where key = "(index, shard)", OF other_records_read_blobs_same[OF assms(2) frame] update])
      simp_all
  moreover have "record_relied_blobs (shard_store shared')
                    (Upload_data
                         snapshot
                         index
                         shard
                         new_generation
                         (reused \<union> new_files)
                         {uuid. Stored_file uuid \<in> new_files}
                         history)
                  \<subseteq> shard_protects records shared
                    \<union> insert (Shard_generation_blob index shard new_generation)
                         (stored_data_blobs index shard new_files)"
  proof -
    have old: "stored_data_blobs index shard (listed_files history) \<subseteq> shard_protects records shared"
      using shard_protects_record[of records "(index, shard)" _ shared, OF has_record] by simp
    have listed: "listed_files (with_added_snapshot
                                    history
                                    (snapshot_name_of snapshot)
                                    (reused \<union> new_files)) \<subseteq> listed_files history \<union> new_files"
      using listed_files_with_added_snapshot_subset reused by blast
    show ?thesis
    proof
      fix blob_name
      assume "blob_name \<in> record_relied_blobs (shard_store shared')
                (Upload_data
                     snapshot
                     index
                     shard
                     new_generation
                     (reused \<union> new_files)
                     {uuid. Stored_file uuid \<in> new_files}
                     history)"
      then have "blob_name = Shard_generation_blob index shard new_generation
                 \<or> blob_name \<in> stored_data_blobs
                                   index
                                   shard
                                   (listed_files (with_added_snapshot
                                                      history
                                                      (snapshot_name_of snapshot)
                                                      (reused \<union> new_files)))"
        by (auto simp: store blob_children_def)
      then show "blob_name \<in> shard_protects records shared
                  \<union> insert (Shard_generation_blob index shard new_generation)
                       (stored_data_blobs index shard new_files)"
      proof
        assume "blob_name = Shard_generation_blob index shard new_generation"
        then show ?thesis by simp
      next
        assume "blob_name \<in> stored_data_blobs
                                index
                                shard
                                (listed_files (with_added_snapshot
                                                   history
                                                   (snapshot_name_of snapshot)
                                                   (reused \<union> new_files)))"
        with listed old show ?thesis by (auto simp: stored_data_blobs_def)
      qed
    qed
  qed
  ultimately show ?thesis using fresh_generation fresh_files by blast
qed

text \<open>An upload writes a data blob, which no record reads the content of: the footprint is unchanged.\<close>

lemma shard_protects_upload_data:
  assumes "upload_data_blob records shared records' shared'"
    and "shard_guarantee records shared"
  shows "shard_protects records' shared' = shard_protects records shared"
proof -
  from assms(1) obtain snapshot index shard new_generation files outstanding history uuid response where
    has_record: "records (index, shard) = Some (Upload_data
                                                    snapshot
                                                    index
                                                    shard
                                                    new_generation
                                                    files
                                                    outstanding
                                                    history)"
    and wrote: "(Write_succeeded, shard_store shared') \<in>
                  write_blob False (Data_blob index shard uuid) Data_content (shard_store shared)"
    and update: "records' = records((index, shard) \<mapsto> Upload_data
                                                         snapshot
                                                         index
                                                         shard
                                                         new_generation
                                                         files
                                                         (outstanding - {uuid})
                                                         history)"
    by (auto simp: upload_data_blob_def)
  from wrote have store: "shard_store shared' = (shard_store shared)
                            (Data_blob index shard uuid \<mapsto> Data_content)"
    by (simp add: write_blob_overwrite)
  have frame: "\<forall>blob_name. blob_name \<noteq> Data_blob index shard uuid
                 \<longrightarrow> shard_store shared' blob_name = shard_store shared blob_name"
    by (simp add: store)
  have same: "record_relied_blobs (shard_store shared')
                (Upload_data
                     snapshot
                     index
                     shard
                     new_generation
                     files
                     (outstanding - {uuid})
                     history)
              =
               record_relied_blobs (shard_store shared)
                  (Upload_data snapshot index shard new_generation files outstanding history)"
    by (simp add: store blob_children_def)
  have "shard_protects records' shared' \<subseteq> shard_protects records shared
          \<union> record_relied_blobs (shard_store shared')
              (Upload_data snapshot index shard new_generation files (outstanding - {uuid}) history)"
    by (rule shard_protects_replace_some[where key = "(index, shard)", OF other_records_read_blobs_same[OF assms(2) frame] update])
      simp_all
  then have shrinks: "shard_protects records' shared' \<subseteq> shard_protects records shared"
    using same shard_protects_record[of records "(index, shard)" _ shared, OF has_record] by blast
  have grows: "shard_protects records shared \<subseteq> shard_protects records' shared'"
  proof
    fix blob_name
    assume "blob_name \<in> shard_protects records shared"
    then obtain other operation where has: "records other = Some operation"
      and member: "blob_name \<in> record_relied_blobs (shard_store shared) operation"
      unfolding shard_protects_def by (auto split: option.splits)
    show "blob_name \<in> shard_protects records' shared'"
    proof (cases "other = (index, shard)")
      case True
      with has has_record have "operation
                                = Upload_data
                                      snapshot
                                      index
                                      shard
                                      new_generation
                                      files
                                      outstanding
                                      history"
        by simp
      with member same have "blob_name \<in> record_relied_blobs (shard_store shared')
                (Upload_data
                     snapshot
                     index
                     shard
                     new_generation
                     files
                     (outstanding - {uuid})
                     history)"
        by simp
      moreover have "records' other
          = Some (Upload_data
                      snapshot
                      index
                      shard
                      new_generation
                      files
                      (outstanding - {uuid})
                      history)"
        using True update by simp
      ultimately show ?thesis using shard_protects_record[of records' other _ shared'] by blast
    next
      case False
      from shard_guarantee_sound[OF assms(2) has]
      have matches: "shard_record_matches_key other operation"
        by (simp add: shard_record_sound_def)
      have "\<forall>blob_name \<in> record_read_blobs operation. shard_store shared' blob_name = shard_store shared blob_name"
        by (rule other_records_read_blobs_same[OF assms(2) frame _ False has]) simp
      from record_relied_blobs_same[OF this] member
      have "blob_name \<in> record_relied_blobs (shard_store shared') operation" by simp
      moreover from has False update have "records' other = Some operation" by simp
      ultimately show ?thesis using shard_protects_record[of records' other operation shared'] by blast
    qed
  qed
  from shrinks grows show ?thesis by (rule subset_antisym)
qed

text \<open>
  The write of the shard-level @{text "snap-"} blob takes on the blob itself. The data blobs it lists
  are among those of the new generation blob, which the record relies on already.
\<close>

lemma shard_protects_write_snapshot_blob:
  assumes "write_shard_level_snapshot_blob records shared records' shared'"
    and "shard_guarantee records shared"
  shows "\<exists>snapshot index shard new_generation files history.
           shard_protects records' shared'
             \<subseteq> shard_protects records shared
               \<union> {Shard_snapshot_blob index shard snapshot}
           \<and> records (index, shard) = Some (Upload_data
                                                snapshot
                                                index
                                                shard
                                                new_generation
                                                files
                                                {}
                                                history)"
proof -
  from assms(1) obtain snapshot index shard new_generation files history response where
    has_record: "records (index, shard) = Some (Upload_data
                                                    snapshot
                                                    index
                                                    shard
                                                    new_generation
                                                    files
                                                    {}
                                                    history)"
    and wrote: "(Write_succeeded, shard_store shared') \<in>
                  write_blob
                      False
                      (Shard_snapshot_blob index shard snapshot)
                      (Shard_snapshot_content files)
                      (shard_store shared)"
    and update: "records' = records((index, shard) \<mapsto> Report_result
                                                         snapshot
                                                         index
                                                         shard
                                                         new_generation
                                                         history)"
    by (auto simp: write_shard_level_snapshot_blob_def)
  from wrote have store: "shard_store shared' = (shard_store shared)
                            (Shard_snapshot_blob index shard snapshot \<mapsto> Shard_snapshot_content files)"
    by (simp add: write_blob_overwrite)
  have frame: "\<forall>blob_name. blob_name \<noteq> Shard_snapshot_blob index shard snapshot
                 \<longrightarrow> shard_store shared' blob_name = shard_store shared blob_name"
    by (simp add: store)
  from shard_guarantee_sound[OF assms(2) has_record]
  obtain entries where content: "shard_store shared (Shard_generation_blob
                                                         index
                                                         shard
                                                         new_generation)
                                 =
                                  Some (Shard_generation_content entries)"
    and files: "files \<subseteq> listed_files entries"
    by (auto simp: shard_record_sound_def)
  have "shard_protects records' shared' \<subseteq> shard_protects records shared
          \<union> record_relied_blobs (shard_store shared')
              (Report_result snapshot index shard new_generation history)"
    by (rule shard_protects_replace_some[where key = "(index, shard)", OF other_records_read_blobs_same[OF assms(2) frame] update])
      simp_all
  moreover have "record_relied_blobs (shard_store shared')
                    (Report_result snapshot index shard new_generation history)
                  \<subseteq> shard_protects records shared \<union> {Shard_snapshot_blob index shard snapshot}"
  proof -
    have old: "record_relied_blobs (shard_store shared)
                  (Upload_data snapshot index shard new_generation files {} history)
                \<subseteq> shard_protects records shared"
      by (rule shard_protects_record[of records "(index, shard)" _ shared, OF has_record])
    show ?thesis
    proof
      fix blob_name
      assume "blob_name \<in> record_relied_blobs (shard_store shared')
                (Report_result snapshot index shard new_generation history)"
      then have "blob_name = Shard_generation_blob index shard new_generation
                 \<or> blob_name = Shard_snapshot_blob index shard snapshot
                 \<or> blob_name \<in> stored_data_blobs index shard (listed_files entries)
                 \<or> blob_name \<in> stored_data_blobs index shard files"
        by (auto simp: store blob_children_def content)
      with old files content show "blob_name \<in> shard_protects records shared
                                      \<union> {Shard_snapshot_blob index shard snapshot}"
        by (auto simp: blob_children_def stored_data_blobs_def)
    qed
  qed
  ultimately show ?thesis using has_record by blast
qed

text \<open>
  The write of the target's shard-level blob of a clone takes on the blob itself. The data blobs it
  lists are files of the history, which the record relies on already.
\<close>

lemma shard_protects_write_clone_snapshot_blob:
  assumes "write_clone_snapshot_blob records shared records' shared'"
    and "shard_guarantee records shared"
  shows "\<exists>snapshot index shard history files.
           shard_protects records' shared'
             \<subseteq> shard_protects records shared
               \<union> {Shard_snapshot_blob index shard snapshot}
           \<and> records (index, shard) = Some (Clone_write_snapshot snapshot index shard history files)"
proof -
  from assms(1) obtain snapshot index shard history files response where
    has_record: "records (index, shard) = Some (Clone_write_snapshot
                                                    snapshot
                                                    index
                                                    shard
                                                    history
                                                    files)"
    and wrote: "(Write_succeeded, shard_store shared') \<in>
                  write_blob
                      False
                      (Shard_snapshot_blob index shard snapshot)
                      (Shard_snapshot_content files)
                      (shard_store shared)"
    and update: "records' = records((index, shard) \<mapsto> Clone_write_generation
                                                         snapshot
                                                         index
                                                         shard
                                                         history
                                                         files)"
    by (auto simp: write_clone_snapshot_blob_def)
  from wrote have store: "shard_store shared' = (shard_store shared)
                            (Shard_snapshot_blob index shard snapshot \<mapsto> Shard_snapshot_content files)"
    by (simp add: write_blob_overwrite)
  have frame: "\<forall>blob_name. blob_name \<noteq> Shard_snapshot_blob index shard snapshot
                 \<longrightarrow> shard_store shared' blob_name = shard_store shared blob_name"
    by (simp add: store)
  from shard_guarantee_sound[OF assms(2) has_record]
  have files: "files \<subseteq> listed_files history"
    by (auto simp: shard_record_sound_def)
  have "shard_protects records' shared' \<subseteq> shard_protects records shared
          \<union> record_relied_blobs (shard_store shared')
              (Clone_write_generation snapshot index shard history files)"
    by (rule shard_protects_replace_some[where key = "(index, shard)", OF other_records_read_blobs_same[OF assms(2) frame] update])
      simp_all
  moreover have "record_relied_blobs (shard_store shared')
                    (Clone_write_generation snapshot index shard history files)
                  \<subseteq> shard_protects records shared \<union> {Shard_snapshot_blob index shard snapshot}"
  proof -
    have old: "record_relied_blobs (shard_store shared) (Clone_write_snapshot
                                                             snapshot
                                                             index
                                                             shard
                                                             history
                                                             files)
                \<subseteq> shard_protects records shared"
      by (rule shard_protects_record[of records "(index, shard)" _ shared, OF has_record])
    show ?thesis
    proof
      fix blob_name
      assume "blob_name \<in> record_relied_blobs (shard_store shared')
                (Clone_write_generation snapshot index shard history files)"
      then have "blob_name = Shard_snapshot_blob index shard snapshot
                 \<or> blob_name \<in> stored_data_blobs index shard (listed_files history)
                 \<or> blob_name \<in> stored_data_blobs index shard files"
        by (auto simp: store blob_children_def)
      with old files show "blob_name \<in> shard_protects records shared
                              \<union> {Shard_snapshot_blob index shard snapshot}"
        by (auto simp: stored_data_blobs_def)
    qed
  qed
  ultimately show ?thesis using has_record by blast
qed

text \<open>
  The write of the new generation blob of a clone takes on the blob itself, with a fresh name. The
  data blobs it lists are those of the history, which the record relies on already.
\<close>

lemma shard_protects_write_clone_generation_blob:
  assumes "write_clone_generation_blob records shared records' shared'"
    and "shard_guarantee records shared"
  shows "\<exists>snapshot index shard history files new_generation.
           shard_protects records' shared'
             \<subseteq> shard_protects records shared
               \<union> {Shard_generation_blob index shard new_generation}
           \<and> new_generation \<notin> chosen_uuids shared
           \<and> records (index, shard) = Some (Clone_write_generation
                                                snapshot
                                                index
                                                shard
                                                history
                                                files)"
proof -
  from assms(1) obtain snapshot index shard history files new_generation where
    has_record: "records (index, shard) = Some (Clone_write_generation
                                                    snapshot
                                                    index
                                                    shard
                                                    history
                                                    files)"
    and fresh: "new_generation \<notin> chosen_uuids shared"
    and wrote: "(Write_succeeded, shard_store shared') \<in>
                  write_blob
                      False
                      (Shard_generation_blob index shard new_generation)
                      (Shard_generation_content (with_added_snapshot
                                                     history
                                                     (snapshot_name_of snapshot)
                                                     files))
                      (shard_store shared)"
    and update: "records' = records((index, shard) \<mapsto> Report_result
                                                         snapshot
                                                         index
                                                         shard
                                                         new_generation
                                                         history)"
    by (auto simp: write_clone_generation_blob_def)
  define entries where "entries = with_added_snapshot history (snapshot_name_of snapshot) files"
  from wrote have store: "shard_store shared' = (shard_store shared)
                            (Shard_generation_blob index shard new_generation \<mapsto> Shard_generation_content entries)"
    by (simp add: write_blob_overwrite entries_def)
  have frame: "\<forall>blob_name. blob_name \<noteq> Shard_generation_blob index shard new_generation
                 \<longrightarrow> shard_store shared' blob_name = shard_store shared blob_name"
    by (simp add: store)
  from shard_guarantee_sound[OF assms(2) has_record]
  have files: "files \<subseteq> listed_files history"
    and snapshot_present: "shard_store shared (Shard_snapshot_blob index shard snapshot) = Some (Shard_snapshot_content files)"
    by (auto simp: shard_record_sound_def)
  have listed: "listed_files entries \<subseteq> listed_files history \<union> files"
    unfolding entries_def by (rule listed_files_with_added_snapshot_subset)
  have "shard_protects records' shared' \<subseteq> shard_protects records shared
          \<union> record_relied_blobs (shard_store shared')
              (Report_result snapshot index shard new_generation history)"
    by (rule shard_protects_replace_some[where key = "(index, shard)", OF other_records_read_blobs_same[OF assms(2) frame] update])
      simp_all
  moreover have "record_relied_blobs (shard_store shared')
                    (Report_result snapshot index shard new_generation history)
                  \<subseteq> shard_protects records shared \<union> {Shard_generation_blob
                                                         index
                                                         shard
                                                         new_generation}"
  proof -
    have old: "record_relied_blobs (shard_store shared) (Clone_write_generation
                                                             snapshot
                                                             index
                                                             shard
                                                             history
                                                             files)
                \<subseteq> shard_protects records shared"
      by (rule shard_protects_record[of records "(index, shard)" _ shared, OF has_record])
    have snap_ne: "Shard_snapshot_blob index shard snapshot \<noteq> Shard_generation_blob
                                                                  index
                                                                  shard
                                                                  new_generation" by simp
    show ?thesis
    proof
      fix blob_name
      assume "blob_name \<in> record_relied_blobs (shard_store shared')
                (Report_result snapshot index shard new_generation history)"
      then have "blob_name = Shard_generation_blob index shard new_generation
                 \<or> blob_name = Shard_snapshot_blob index shard snapshot
                 \<or> blob_name \<in> stored_data_blobs index shard (listed_files entries)
                 \<or> blob_name \<in> stored_data_blobs index shard files"
        using snap_ne snapshot_present by (auto simp: store blob_children_def)
      with old files listed snapshot_present show "blob_name \<in> shard_protects records shared
                                      \<union> {Shard_generation_blob index shard new_generation}"
        by (auto simp: blob_children_def stored_data_blobs_def)
    qed
  qed
  ultimately show ?thesis using has_record fresh by blast
qed

text \<open>The report removes the record, and the footprint shrinks by its blobs.\<close>

lemma shard_protects_report:
  assumes "report_shard_result snapshot index shard new records shared records' shared'"
  shows "shard_protects records' shared' \<subseteq> shard_protects records shared"
proof -
  from assms have update: "records' = records((index, shard) := None)"
    and store: "shard_store shared' = shard_store shared"
    by (simp_all add: report_shard_result_def)
  show ?thesis
    by (rule shard_protects_replace_none[where key = "(index, shard)"]) (simp_all add: store update)
qed

text \<open>
  The failure also removes the record, and the footprint shrinks by its blobs. The blob the failed
  operation may have left (complete or partial) belongs to the failed shard's container, so it
  changes no blob another record reads.
\<close>

lemma shard_protects_fail:
  assumes "shard_guarantee records shared"
    and "fail_shard_snapshot snapshot index shard records shared records' shared'"
  shows "shard_protects records' shared' \<subseteq> shard_protects records shared"
proof -
  from fail_shard_snapshot_effect[OF assms(2)] have update: "records' = records((index, shard) := None)"
    and store: "shard_store shared' = shard_store shared
                \<or> (\<exists>blob_name content. shard_store shared' = (shard_store shared)(blob_name \<mapsto> content)
                                       \<and> blob_shard blob_name = Some (index, shard)
                                       \<and> (shard_store shared blob_name \<noteq> None \<longrightarrow> overwrote_blob shared'))"
    by blast+
  show ?thesis
  proof (rule shard_protects_replace_none[where key = "(index, shard)"])
    show "records' = records((index, shard) := None)" by (rule update)
    fix other operation'
    assume other: "other \<noteq> (index, shard)" "records other = Some operation'"
    from store show "\<forall>blob_name \<in> record_read_blobs operation'.
                       shard_store shared' blob_name = shard_store shared blob_name"
    proof
      assume "shard_store shared' = shard_store shared"
      then show ?thesis by simp
    next
      assume "\<exists>blob_name content. shard_store shared' = (shard_store shared)(blob_name \<mapsto> content)
                                  \<and> blob_shard blob_name = Some (index, shard)
                                  \<and> (shard_store shared blob_name \<noteq> None \<longrightarrow> overwrote_blob shared')"
      then obtain written content where frame: "shard_store shared' = (shard_store shared)(written \<mapsto> content)"
        and shard: "blob_shard written = Some (index, shard)" by blast
      from frame have same: "\<forall>blob_name. blob_name \<noteq> written
          \<longrightarrow> shard_store shared' blob_name = shard_store shared blob_name" by simp
      from other_records_read_blobs_same[OF assms(1) same shard other]
      show ?thesis .
    qed
  qed
qed

subsection \<open>The footprint under the environment\<close>

text \<open>
  The footprint is stable under any step that satisfies the rely (D14): the same set after the
  step as before it. No fact about the guarantee is needed: the rely keeps the content of every
  blob a record reads, if it was present, and keeps it absent otherwise.
\<close>

lemma shard_protects_stable_after_rely:
  assumes "shard_rely records shared shared'"
  shows "shard_protects records shared' = shard_protects records shared"
proof -
  from assms have stays: "rely_shard_history_stays records shared shared'"
    and confined: "rely_shard_confined records shared shared'"
    by (simp_all add: shard_rely_def)
  have "\<And>key. (case records key of
                 None \<Rightarrow> {}
               | Some operation \<Rightarrow> record_relied_blobs (shard_store shared') operation)
            = (case records key of
                 None \<Rightarrow> {}
               | Some operation \<Rightarrow> record_relied_blobs (shard_store shared) operation)"
  proof -
    fix key
    show "(case records key of
             None \<Rightarrow> {}
           | Some operation \<Rightarrow> record_relied_blobs (shard_store shared') operation)
          = (case records key of
               None \<Rightarrow> {}
             | Some operation \<Rightarrow> record_relied_blobs (shard_store shared) operation)"
    proof (cases "records key")
      case None
      then show ?thesis by simp
    next
      case (Some operation)
      have "\<forall>blob_name \<in> record_read_blobs operation.
              shard_store shared' blob_name = shard_store shared blob_name"
      proof
        fix blob_name
        assume read: "blob_name \<in> record_read_blobs operation"
        from record_read_blobs_in_shard[OF read] have shard: "blob_shard blob_name \<noteq> None" .
        from record_read_blobs_relied[of operation "shard_store shared"] read
        have relied: "blob_name \<in> record_relied_blobs (shard_store shared) operation" by blast
        show "shard_store shared' blob_name = shard_store shared blob_name"
        proof (cases "shard_store shared blob_name = None")
          case True
          from confined shard True Some read
          have "shard_store shared' blob_name = shard_store shared blob_name
                \<or> shard_store shared' blob_name = None"
            unfolding rely_shard_confined_def by metis
          with True show ?thesis by auto
        next
          case False
          from stays Some have "\<forall>blob_name \<in> record_relied_blobs (shard_store shared) operation.
              shard_store shared blob_name \<noteq> None \<longrightarrow> shard_store shared' blob_name \<noteq> None"
            unfolding rely_shard_history_stays_def by blast
          with relied False have "shard_store shared' blob_name \<noteq> None" by blast
          from rely_kept[OF confined shard False this]
          show ?thesis .
        qed
      qed
      from record_relied_blobs_same[OF this] Some show ?thesis by simp
    qed
  qed
  then show ?thesis by (simp add: shard_protects_def)
qed

subsection \<open>Removing blobs never grows the footprint\<close>

lemma record_relied_blobs_removed:
  assumes "blobs_removed store store'"
  shows "record_relied_blobs store' operation \<subseteq> record_relied_blobs store operation"
  using blob_children_removed[OF assms] by (cases operation) auto

lemma shard_protects_removed:
  assumes "blobs_removed (shard_store shared) repository_store'"
  shows "shard_protects records (shared\<lparr>shard_store := repository_store'\<rparr>)
           \<subseteq> shard_protects records shared"
proof
  fix blob_name
  assume "blob_name \<in> shard_protects records (shared\<lparr>shard_store := repository_store'\<rparr>)"
  then obtain key operation where has: "records key = Some operation"
    and member: "blob_name \<in> record_relied_blobs repository_store' operation"
    unfolding shard_protects_def by (auto split: option.splits)
  from member record_relied_blobs_removed[OF assms]
  have "blob_name \<in> record_relied_blobs (shard_store shared) operation" by blast
  with shard_protects_record[of records key operation shared, OF has]
  show "blob_name \<in> shard_protects records shared" by blast
qed

text \<open>The form the removal component's assumption takes.\<close>

lemma shard_protects_shrink_on_removal:
  "shard_protects records (shared\<lparr>shard_store := delete_blobs_effect blob_names (shard_store shared)\<rparr>)
     \<subseteq> shard_protects records shared"
  by (rule shard_protects_removed[OF delete_blobs_effect_removed])

subsection \<open>The footprint and the rely\<close>

text \<open>
  The first conjunct of the rely is the footprint staying present: a step of the environment
  satisfies it exactly when it removes no blob of the footprint. With
  @{text shard_protects_shrink_on_removal} this is what discharges the removal component's
  guarantee for the shard snapshotter's blobs.
\<close>

lemma rely_shard_history_stays_iff_protects:
  "rely_shard_history_stays records shared shared'
    = (\<forall>blob_name \<in> shard_protects records shared.
         shard_store shared blob_name \<noteq> None \<longrightarrow> shard_store shared' blob_name \<noteq> None)"
  unfolding rely_shard_history_stays_def shard_protects_def
  by (auto split: option.splits)

end
