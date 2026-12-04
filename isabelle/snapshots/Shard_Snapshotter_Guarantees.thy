theory Shard_Snapshotter_Guarantees
  imports Shard_Snapshotter_Writes Shard_Snapshotter_Rely
begin

section \<open>The shard snapshotter's guarantees\<close>

text \<open>
  The three obligations of the framework, the guarantee in every reachable state, and the named
  guarantees SH-G1, SH-G2 and SH-G4 of the contract as consequences of it, with the system-level
  use of the contract. SH-G3 (failure) is the guarantee after a failure of the shard snapshot (@{text fail_shard_snapshot_guarantee}, proved in @{text Shard_Snapshotter_Writes}) and the frame of the step (@{text step_frame}). SH-G5
  (reads only @{text "index-<generation>"}) has no lemma: only @{const read_shard_generation_blob}
  reads a blob, which is its definition.
\<close>

subsection \<open>The three obligations and the guarantee in every reachable state\<close>

lemma shard_guarantee_initial: "shard_snapshotter.guarantee_initial shard_guarantee"
  unfolding shard_snapshotter.guarantee_initial_def
  by (auto simp: shard_initial_def shard_guarantee_def pending_snapshot_blobs_owned_def
      pending_generations_ok_def shard_blobs_uuids_used_def)

lemma shard_step_guarantee:
  assumes "shard_guarantee records shared"
    and "shard_snapshotter_step records shared event records' shared'"
  shows "shard_guarantee records' shared'"
  using assms unfolding shard_snapshotter_step_def
  by (auto intro: start_shard_snapshot_guarantee read_shard_generation_blob_guarantee
      write_generation_blob_guarantee upload_data_blob_guarantee
      write_shard_level_snapshot_blob_guarantee report_shard_result_guarantee
      fail_shard_snapshot_guarantee start_shard_clone_guarantee write_clone_snapshot_blob_guarantee
      write_clone_generation_blob_guarantee)

lemma shard_guarantee_local_step: "shard_snapshotter.guarantee_local_step shard_guarantee"
  unfolding shard_snapshotter.guarantee_local_step_def shard_snapshotter.local_step_def
  using shard_step_guarantee by blast

lemma shard_guarantee_environment_step:
  "shard_snapshotter.guarantee_environment_step shard_guarantee"
  unfolding shard_snapshotter.guarantee_environment_step_def
  using shard_guarantee_after_rely by blast

text \<open>The guarantee holds in every reachable composite state of the shard snapshotter.\<close>

theorem shard_guarantee_holds:
  "shard_snapshotter.reachable_state records shared \<Longrightarrow> shard_guarantee records shared"
  using shard_snapshotter.guarantee_holds[OF shard_guarantee_initial shard_guarantee_local_step
      shard_guarantee_environment_step] .

subsection \<open>SH-G1 to SH-G4 and the use of the contract\<close>

text \<open>
  SH-G1 (success). A record at its last position (it has written the generation blob and the
  shard-level @{text "snap-"} blob) has: the generation blob present, listing the snapshot's files
  under the snapshot's name; the shard-level blob present, naming those files; and every stored
  data file either lists present. The shard is still assigned, so the report will be accepted.
\<close>

lemma sh_g1_success_blobs:
  assumes "shard_snapshotter.reachable_state records shared"
    and "records key = Some (Report_result snapshot index shard new history)"
  shows "shard_assigned shared snapshot index shard
         \<and> (\<exists>entries files.
              shard_store shared (Shard_generation_blob index shard new)
                = Some (Shard_generation_content entries)
              \<and> shard_store shared (Shard_snapshot_blob index shard snapshot)
                = Some (Shard_snapshot_content files)
              \<and> entries (snapshot_name_of snapshot) = Some files
              \<and> stored_data_blobs index shard (listed_files entries) \<subseteq> present_blobs (shard_store shared)
              \<and> stored_data_blobs index shard files \<subseteq> present_blobs (shard_store shared))"
proof -
  from shard_guarantee_sound[OF shard_guarantee_holds[OF assms(1)] assms(2)]
  have "shard_record_sound key (Report_result snapshot index shard new history) shared" .
  then show ?thesis
    by (auto simp: shard_record_sound_def shard_generation_blob_ok_def shard_snapshot_blob_ok_def)
qed

text \<open>
  The use of the contract by the system layer. When a result @{const Shard_snapshot_success} is
  emitted for a shard, after the step the data node has no record for the shard, the shard's status
  is answered, and the generation blob and the shard-level blob the result names are present, with
  every data file they list (SH-G1). The proof uses the guarantee and the shape of the event, not
  the rules: the one fact beyond the guarantee is that the report step writes no blob.
\<close>

lemma shard_result_accepted:
  assumes "shard_snapshotter.reachable_state records shared"
    and "shard_snapshotter_step
             records
             shared
             (Some (Shard_snapshot_result
                        snapshot
                        index
                        shard
                        (Shard_snapshot_success (Shard_generation new))))
             records'
             shared'"
  shows "records' (index, shard) = None
         \<and> (\<forall>status \<in> shard_snapshot_statuses shared'. snapshot_status_target status \<noteq> (snapshot, index, shard))
         \<and> (\<exists>entries files.
              shard_store shared' (Shard_generation_blob index shard new)
                = Some (Shard_generation_content entries)
              \<and> shard_store shared' (Shard_snapshot_blob index shard snapshot)
                = Some (Shard_snapshot_content files)
              \<and> entries (snapshot_name_of snapshot) = Some files
              \<and> stored_data_blobs index shard (listed_files entries) \<subseteq> present_blobs (shard_store shared')
              \<and> stored_data_blobs index shard files \<subseteq> present_blobs (shard_store shared'))"
proof -
  from assms(2) have report: "report_shard_result
                                  snapshot
                                  index
                                  shard
                                  new
                                  records
                                  shared
                                  records'
                                  shared'"
    unfolding shard_snapshotter_step_def by simp
  then obtain history where current: "records (index, shard) = Some (Report_result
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
  from sh_g1_success_blobs[OF assms(1) current] have
    "\<exists>entries files.
         shard_store shared (Shard_generation_blob index shard new)
           = Some (Shard_generation_content entries)
         \<and> shard_store shared (Shard_snapshot_blob index shard snapshot)
           = Some (Shard_snapshot_content files)
         \<and> entries (snapshot_name_of snapshot) = Some files
         \<and> stored_data_blobs index shard (listed_files entries) \<subseteq> present_blobs (shard_store shared)
         \<and> stored_data_blobs index shard files \<subseteq> present_blobs (shard_store shared)" by blast
  with shared' records' show ?thesis by simp
qed

text \<open>
  An in-flight shard snapshot's history is present until its result is accepted: at every position
  of every record the blobs written so far are complete and the history it holds is present (this
  is SH-R1 as the guarantee restates it).
\<close>

lemma in_flight_history_present:
  assumes "shard_snapshotter.reachable_state records shared"
    and "records key = Some operation"
  shows "shard_position_ok shared operation"
  using shard_guarantee_sound[OF shard_guarantee_holds[OF assms(1)] assms(2)]
  by (simp add: shard_record_sound_def)

text \<open>
  SH-G2 (confinement) and SH-G4 (independence), on the labelled step. A step changes the record at
  one key, answers the status of that shard only, and writes at most one blob, in the container of
  that shard. The first alternative of the store is the steps that write no blob.
\<close>

lemma step_frame:
  assumes "shard_snapshotter_step records shared event records' shared'"
  shows "\<exists>key.
    (\<forall>other. other \<noteq> key \<longrightarrow> records' other = records other)
    \<and> (shard_store shared' = shard_store shared
       \<or> (\<exists>blob_name content. shard_store shared' = (shard_store shared)(blob_name \<mapsto> content)
                              \<and> blob_shard blob_name = Some key
                              \<and> (shard_store shared blob_name \<noteq> None \<longrightarrow> overwrote_blob shared')))
    \<and> shard_snapshot_statuses shared' \<subseteq> shard_snapshot_statuses shared
    \<and> (\<forall>status \<in> shard_snapshot_statuses shared - shard_snapshot_statuses shared'.
         \<exists>snapshot. snapshot_status_target status = (snapshot, fst key, snd key))"
  using assms unfolding shard_snapshotter_step_def
proof (elim disjE conjE exE)
  assume "start_shard_snapshot records shared records' shared'"
  then show ?thesis unfolding start_shard_snapshot_def by (auto intro: exI)
next
  assume "read_shard_generation_blob records shared records' shared'"
  then obtain snapshot index shard previous history repository_store' response where
    read: "(response, repository_store') \<in>
      read_blob (Shard_generation_blob index shard previous) (shard_store shared)"
    and "records' = records((index, shard) \<mapsto> Write_generation snapshot index shard history)"
    and "shared' = shared\<lparr>shard_store := repository_store'\<rparr>"
    unfolding read_shard_generation_blob_def by auto
  with read_blob_store[OF read] show ?thesis by (intro exI[of _ "(index, shard)"]) auto
next
  assume "write_generation_blob records shared records' shared'"
  then obtain snapshot index shard history new_generation reused new_files response repository_store'
    where written: "(Write_succeeded, repository_store') \<in>
        write_blob
            False
            (Shard_generation_blob index shard new_generation)
            (Shard_generation_content
               (with_added_snapshot history (snapshot_name_of snapshot) (reused \<union> new_files)))
            (shard_store shared)"
    and records': "records' = records
        ((index, shard) \<mapsto> Upload_data
                              snapshot
                              index
                              shard
                              new_generation
                              (reused \<union> new_files)
                              {uuid. Stored_file uuid \<in> new_files}
                              history)"
    and shared': "shared' = shared\<lparr>
      shard_store    := repository_store',
      chosen_uuids   := chosen_uuids shared
                             \<union> insert new_generation (data_file_uuid ` new_files),
      overwrote_blob := (overwrote_blob shared
                         \<or> shard_store shared (Shard_generation_blob index shard new_generation) \<noteq> None)
    \<rparr>"
    unfolding write_generation_blob_def by blast
  from write_blob_overwrite[OF written] shared' records'
  show ?thesis
    by (intro exI[of _ "(index, shard)"]) auto
next
  assume "upload_data_blob records shared records' shared'"
  then obtain snapshot index shard new_generation files outstanding history uuid response repository_store' where
    written: "(Write_succeeded, repository_store') \<in>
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
  from write_blob_overwrite[OF written] shared' records'
  show ?thesis
    by (intro exI[of _ "(index, shard)"]) auto
next
  assume "write_shard_level_snapshot_blob records shared records' shared'"
  then obtain snapshot index shard new_generation files history response repository_store' where
    written: "(Write_succeeded, repository_store') \<in>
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
  from write_blob_overwrite[OF written] shared' records'
  show ?thesis
    by (intro exI[of _ "(index, shard)"]) auto
next
  assume "start_shard_clone records shared records' shared'"
  then obtain snapshot source index shard previous history files store_after_history store_after_source where
    "records' = records((index, shard) \<mapsto> Clone_write_snapshot snapshot index shard history files)"
    and "shared' = shared\<lparr>shard_store := store_after_source\<rparr>"
    and read: "(Blob_content (Shard_generation_content history), store_after_history) \<in>
        read_blob (Shard_generation_blob index shard previous) (shard_store shared)"
    and read_source: "(Blob_content (Shard_snapshot_content files), store_after_source) \<in>
        read_blob (Shard_snapshot_blob index shard source) store_after_history"
    unfolding start_shard_clone_def by blast
  with read_blob_store[OF read] read_blob_store[OF read_source]
  show ?thesis
    by (intro exI[of _ "(index, shard)"]) auto
next
  assume "write_clone_snapshot_blob records shared records' shared'"
  then obtain snapshot index shard history files repository_store' where
    written: "(Write_succeeded, repository_store') \<in>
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
  from write_blob_overwrite[OF written] shared' records'
  show ?thesis
    by (intro exI[of _ "(index, shard)"]) auto
next
  assume "write_clone_generation_blob records shared records' shared'"
  then obtain snapshot index shard history files new_generation repository_store' where
    written: "(Write_succeeded, repository_store') \<in>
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
  from write_blob_overwrite[OF written] shared' records'
  show ?thesis
    by (intro exI[of _ "(index, shard)"]) auto
next
  fix snapshot index shard new
  assume "report_shard_result snapshot index shard new records shared records' shared'"
  then show ?thesis unfolding report_shard_result_def
    by (intro exI[of _ "(index, shard)"]) auto
next
  fix snapshot index shard
  assume "fail_shard_snapshot snapshot index shard records shared records' shared'"
  then show ?thesis unfolding fail_shard_snapshot_def
  proof (elim disjE)
    assume "fail_read_history snapshot index shard records shared records' shared'"
    then show ?thesis unfolding fail_read_history_def answer_shard_status_def
      by (intro exI[of _ "(index, shard)"]) auto
  next
    assume "fail_write_generation snapshot index shard records shared records' shared'"
    then obtain history new_generation reused new_files repository_store' where
      written: "(Write_failed, repository_store') \<in> write_blob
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
    with failed_write_frame[OF written] show ?thesis unfolding answer_shard_status_def
      by (intro exI[of _ "(index, shard)"]) auto
  next
    assume "fail_upload_data snapshot index shard records shared records' shared'"
    then obtain new_generation files outstanding history uuid repository_store' where
      written: "(Write_failed, repository_store') \<in> write_blob
                                                        False
                                                        (Data_blob index shard uuid)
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
                                              \<or> shard_store shared (Data_blob index shard uuid) \<noteq> None)
                         \<rparr>)"
      unfolding fail_upload_data_def by blast
    with failed_write_frame[OF written] show ?thesis unfolding answer_shard_status_def
      by (intro exI[of _ "(index, shard)"]) auto
  next
    assume "fail_write_shard_level_snapshot_blob
                snapshot
                index
                shard
                records
                shared
                records'
                shared'"
    then obtain new_generation files history repository_store' where
      written: "(Write_failed, repository_store') \<in> write_blob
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
    with failed_write_frame[OF written] show ?thesis unfolding answer_shard_status_def
      by (intro exI[of _ "(index, shard)"]) auto
  next
    assume "abandon_shard_snapshot snapshot index shard records shared records' shared'"
    then show ?thesis unfolding abandon_shard_snapshot_def answer_shard_status_def
      by (intro exI[of _ "(index, shard)"]) auto
  next
    assume "fail_write_clone_snapshot_blob snapshot index shard records shared records' shared'"
    then obtain history files repository_store' where
      written: "(Write_failed, repository_store') \<in> write_blob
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
    with failed_write_frame[OF written] show ?thesis unfolding answer_shard_status_def
      by (intro exI[of _ "(index, shard)"]) auto
  next
    assume "fail_write_clone_generation_blob snapshot index shard records shared records' shared'"
    then obtain history files new_generation repository_store' where
      written: "(Write_failed, repository_store') \<in> write_blob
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
    with failed_write_frame[OF written] show ?thesis unfolding answer_shard_status_def
      by (intro exI[of _ "(index, shard)"]) auto
  qed
qed

text \<open>
  SH-G2. In a reachable state, no step replaces or deletes a blob: the store only gains the one
  blob a write creates, which was absent, in the container of the shard the step belongs to.
\<close>

lemma sh_g2_confinement:
  assumes "shard_snapshotter.reachable_state records shared"
    and "shard_snapshotter_step records shared event records' shared'"
  shows "store_extends (shard_store shared) (shard_store shared')
         \<and> (\<exists>key. \<forall>blob_name. shard_store shared' blob_name \<noteq> shard_store shared blob_name
               \<longrightarrow> blob_shard blob_name = Some key \<and> shard_store shared blob_name = None)"
proof -
  from shard_step_guarantee[OF shard_guarantee_holds[OF assms(1)] assms(2)]
  have not_overwritten: "\<not> overwrote_blob shared'" by (simp add: shard_guarantee_def)
  from step_frame[OF assms(2)] obtain key where
    "shard_store shared' = shard_store shared
     \<or> (\<exists>blob_name content. shard_store shared' = (shard_store shared)(blob_name \<mapsto> content)
                            \<and> blob_shard blob_name = Some key
                            \<and> (shard_store shared blob_name \<noteq> None \<longrightarrow> overwrote_blob shared'))" by blast
  then show ?thesis
  proof
    assume "shard_store shared' = shard_store shared"
    then show ?thesis by (auto simp: store_extends_refl)
  next
    assume "\<exists>blob_name content. shard_store shared' = (shard_store shared)(blob_name \<mapsto> content)
                                \<and> blob_shard blob_name = Some key
                                \<and> (shard_store shared blob_name \<noteq> None \<longrightarrow> overwrote_blob shared')"
    then obtain blob_name content where
      store: "shard_store shared' = (shard_store shared)(blob_name \<mapsto> content)"
      and shard: "blob_shard blob_name = Some key"
      and overwrite: "shard_store shared blob_name \<noteq> None \<longrightarrow> overwrote_blob shared'" by blast
    with not_overwritten have absent: "shard_store shared blob_name = None" by blast
    with store have "store_extends (shard_store shared) (shard_store shared')"
      by (simp add: store_extends_write)
    moreover have "\<forall>other. shard_store shared' other \<noteq> shard_store shared other
        \<longrightarrow> blob_shard other = Some key \<and> shard_store shared other = None"
      using store shard absent by auto
    ultimately show ?thesis by blast
  qed
qed

text \<open>
  SH-G4. A step changes the record of one shard, answers the status of that shard only, and writes
  in that shard's container only, so steps of different shards touch disjoint containers.
\<close>

lemma sh_g4_independence:
  assumes "shard_snapshotter_step records shared event records' shared'"
  shows "\<exists>key.
    (\<forall>other. other \<noteq> key \<longrightarrow> records' other = records other)
    \<and> (\<forall>blob_name. blob_shard blob_name \<noteq> Some key
         \<longrightarrow> shard_store shared' blob_name = shard_store shared blob_name)
    \<and> (\<forall>status \<in> shard_snapshot_statuses shared - shard_snapshot_statuses shared'.
         \<exists>snapshot. snapshot_status_target status = (snapshot, fst key, snd key))"
proof -
  from step_frame[OF assms] obtain key where
    records_frame: "\<forall>other. other \<noteq> key \<longrightarrow> records' other = records other"
    and store_shape: "shard_store shared' = shard_store shared
                      \<or> (\<exists>blob_name content. shard_store shared' = (shard_store shared)(blob_name \<mapsto> content)
                                             \<and> blob_shard blob_name = Some key
                                             \<and> (shard_store shared blob_name \<noteq> None \<longrightarrow> overwrote_blob shared'))"
    and snapshot_statuses_frame: "\<forall>status \<in> shard_snapshot_statuses shared - shard_snapshot_statuses shared'.
         \<exists>snapshot. snapshot_status_target status = (snapshot, fst key, snd key)" by blast
  have "\<forall>blob_name. blob_shard blob_name \<noteq> Some key
         \<longrightarrow> shard_store shared' blob_name = shard_store shared blob_name"
  proof (intro allI impI)
    fix blob_name
    assume other: "blob_shard blob_name \<noteq> Some key"
    from store_shape show "shard_store shared' blob_name = shard_store shared blob_name"
    proof
      assume "shard_store shared' = shard_store shared"
      then show ?thesis by simp
    next
      assume "\<exists>written content. shard_store shared' = (shard_store shared)(written \<mapsto> content)
                                \<and> blob_shard written = Some key
                                \<and> (shard_store shared written \<noteq> None \<longrightarrow> overwrote_blob shared')"
      then obtain written content where "shard_store shared' = (shard_store shared)(written \<mapsto> content)"
        "blob_shard written = Some key" by blast
      with other show ?thesis by auto
    qed
  qed
  with records_frame snapshot_statuses_frame show ?thesis by blast
qed

end
