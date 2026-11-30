theory Shard_Snapshotter_Steps
  imports Snapshots_Base.Shard_Snapshotter_Contract
begin

section \<open>The shard rules keep the guarantee: the generic step lemmas and the rules that start, read and write the generation\<close>

text \<open>
  The local-step obligation of the shard snapshotter's contract. A rule changes one record and the
  blobs of that shard's container, and the report also answers that shard's status. The generic
  lemmas below say what the guarantee needs of such a change, once, and each rule supplies it.
\<close>

subsection \<open>The change of one record\<close>

lemma entries_agree_extends:
  assumes "record_entries_agree store operation" and "store_extends store store'"
  shows "record_entries_agree store' operation"
  using assms by (cases operation) (auto simp: store_extends_def)

text \<open>
  The position of a record that a step does not move. The step only creates blobs outside the
  blobs the record names, and keeps the record's shard assigned.
\<close>

lemma position_ok_extends:
  assumes "shard_position_ok shared operation"
    and "store_extends (shard_store shared) (shard_store shared')"
    and "\<And>snapshot index shard. shard_position_target operation = (snapshot, index, shard)
           \<Longrightarrow> shard_assigned shared snapshot index shard \<Longrightarrow> shard_assigned
                                                              shared'
                                                              snapshot
                                                              index
                                                              shard"
    and "\<And>blob_name. shard_store shared blob_name = None \<Longrightarrow> shard_store shared' blob_name \<noteq> None
           \<Longrightarrow> blob_name \<notin> shard_position_blobs operation"
  shows "shard_position_ok shared' operation"
proof (cases operation)
  case (Read_history snapshot index shard previous)
  with assms(1,3) show ?thesis
    using shard_generation_blob_ok_extends[OF assms(2)] by auto
next
  case (Write_generation snapshot index shard history)
  with assms(1,3) show ?thesis using store_extends_present[OF assms(2)] by auto
next
  case (Upload_data snapshot index shard new files outstanding history)
  from assms(1) Upload_data obtain entries where
    pending: "shard_assigned shared snapshot index shard"
    and content: "shard_store shared (Shard_generation_blob index shard new)
                  = Some (Shard_generation_content entries)"
    and files: "files \<subseteq> listed_files entries"
    and covered: "stored_data_blobs index shard (listed_files entries)
                  \<subseteq> present_blobs (shard_store shared) \<union> Data_blob index shard ` outstanding"
    and absent: "\<forall>uuid \<in> outstanding. shard_store shared (Data_blob index shard uuid) = None"
    by auto
  from content assms(2) have content': "shard_store shared' (Shard_generation_blob index shard new)
                                          = Some (Shard_generation_content entries)"
    by (simp add: store_extends_def)
  have absent': "\<forall>uuid \<in> outstanding. shard_store shared' (Data_blob index shard uuid) = None"
  proof
    fix uuid
    assume member: "uuid \<in> outstanding"
    with absent have none: "shard_store shared (Data_blob index shard uuid) = None" by blast
    from member Upload_data have "Data_blob index shard uuid \<in> shard_position_blobs operation" by simp
    with assms(4)[of "Data_blob index shard uuid"] none
    show "shard_store shared' (Data_blob index shard uuid) = None"
      by (cases "shard_store shared' (Data_blob index shard uuid)") auto
  qed
  from pending assms(3) Upload_data have "shard_assigned shared' snapshot index shard" by simp
  with Upload_data content' files covered store_extends_present[OF assms(2)] absent'
  show ?thesis by auto
next
  case (Report_result snapshot index shard new history)
  with assms(1,3) show ?thesis
    using shard_generation_blob_ok_extends[OF assms(2)] shard_snapshot_blob_ok_extends[OF assms(2)]
    by auto
next
  case (Clone_write_snapshot snapshot index shard history files)
  with assms(1,3) show ?thesis using store_extends_present[OF assms(2)] by auto
next
  case (Clone_write_generation snapshot index shard history files)
  with assms(1,3) show ?thesis
    using store_extends_present[OF assms(2)] shard_snapshot_blob_ok_extends[OF assms(2)] by auto
qed

text \<open>
  The clause of a record that a step does not move: the step only creates blobs outside the blobs
  the record names, keeps its shard assigned, and uses more UUIDs.
\<close>

lemma record_sound_extends:
  assumes "shard_record_sound key operation shared"
    and "store_extends (shard_store shared) (shard_store shared')"
    and "chosen_uuids shared \<subseteq> chosen_uuids shared'"
    and "\<And>snapshot index shard. shard_position_target operation = (snapshot, index, shard)
           \<Longrightarrow> shard_assigned shared snapshot index shard \<Longrightarrow> shard_assigned
                                                              shared'
                                                              snapshot
                                                              index
                                                              shard"
    and "\<And>blob_name. shard_store shared blob_name = None \<Longrightarrow> shard_store shared' blob_name \<noteq> None
           \<Longrightarrow> blob_name \<notin> shard_position_blobs operation"
  shows "shard_record_sound key operation shared'"
proof -
  from assms(1) have own: "shard_record_matches_key key operation"
    and position: "shard_position_ok shared operation"
    and entries: "record_entries_agree (shard_store shared) operation"
    and chosen: "shard_position_uuids operation \<subseteq> chosen_uuids shared"
    by (simp_all add: shard_record_sound_def)
  have "shard_position_ok shared' operation"
    by (rule position_ok_extends[OF position assms(2,4,5)])
  with own entries_agree_extends[OF entries assms(2)] chosen assms(3)
  show ?thesis by (auto simp: shard_record_sound_def)
qed

text \<open>
  A step that sets the record at one key, creates blobs only in that key's container, leaves the
  statuses alone and only uses more UUIDs keeps the whole guarantee, given the clause of the new
  record. The new blob names and the written @{text "snap-"} blob are the rule's own business.
\<close>

lemma guarantee_after_record_step:
  assumes "shard_guarantee records shared"
    and "records' = records(key \<mapsto> new)"
    and "store_extends (shard_store shared) (shard_store shared')"
    and "chosen_uuids shared \<subseteq> chosen_uuids shared'"
    and "shard_snapshot_statuses shared' = shard_snapshot_statuses shared"
    and "\<not> overwrote_blob shared'"
    and "\<And>blob_name. shard_store shared blob_name = None \<Longrightarrow> shard_store shared' blob_name \<noteq> None
           \<Longrightarrow> blob_shard blob_name = Some key"
    and "\<And>blob_name uuid. shard_store shared blob_name = None \<Longrightarrow> shard_store shared' blob_name \<noteq> None
           \<Longrightarrow> blob_uuid blob_name = Some uuid \<Longrightarrow> uuid \<in> chosen_uuids shared'"
    and "shard_record_sound key new shared'"
    and "\<And>old. records key = Some old \<Longrightarrow> shard_position_target new = shard_position_target old
                                        \<and> (shard_position_written old \<longrightarrow> shard_position_written new)"
    and "\<And>snapshot index shard.
           shard_store shared (Shard_snapshot_blob index shard snapshot) = None
           \<Longrightarrow> shard_store shared' (Shard_snapshot_blob index shard snapshot) \<noteq> None
           \<Longrightarrow> shard_position_target new = (snapshot, index, shard)
             \<and> shard_position_written new
             \<and> key = (index, shard)"
  shows "shard_guarantee records' shared'"
proof -
  from assms(1) have owned: "pending_snapshot_blobs_owned records shared"
    and generations: "pending_generations_ok shared"
    and uuids: "shard_blobs_uuids_used shared"
    by (simp_all add: shard_guarantee_def)
  have assigned: "\<And>snapshot index shard. shard_assigned shared snapshot index shard
      \<Longrightarrow> shard_assigned shared' snapshot index shard"
    using assms(5) by (simp add: shard_assigned_def)
  have sound': "\<And>other operation. records' other = Some operation
        \<Longrightarrow> shard_record_sound other operation shared'"
  proof -
    fix other operation
    assume other: "records' other = Some operation"
    show "shard_record_sound other operation shared'"
    proof (cases "other = key")
      case True
      with other assms(2) have "operation = new" by simp
      with True assms(9) show ?thesis by simp
    next
      case False
      with other assms(2) have old: "records other = Some operation" by simp
      from shard_guarantee_sound[OF assms(1) old] have sound: "shard_record_sound
                                                                   other
                                                                   operation
                                                                   shared" .
      then have own: "shard_record_matches_key other operation" by (simp add: shard_record_sound_def)
      show ?thesis
      proof (rule record_sound_extends[OF sound assms(3,4)])
        fix snapshot index shard
        assume "shard_assigned shared snapshot index shard"
        then show "shard_assigned shared' snapshot index shard" by (rule assigned)
      next
        fix blob_name
        assume "shard_store shared blob_name = None" "shard_store shared' blob_name \<noteq> None"
        from assms(7)[OF this] False own show "blob_name \<notin> shard_position_blobs operation"
          by (auto simp: shard_record_matches_key_def)
      qed
    qed
  qed
  have owned': "pending_snapshot_blobs_owned records' shared'"
    unfolding pending_snapshot_blobs_owned_def
  proof (intro allI impI)
    fix snapshot index shard previous
    assume status: "Init_shard_snapshot_status snapshot index shard previous \<in> shard_snapshot_statuses shared'"
      and present': "shard_store shared' (Shard_snapshot_blob index shard snapshot) \<noteq> None"
    from status assms(5) have snapshot_status0: "Init_shard_snapshot_status
                                                     snapshot
                                                     index
                                                     shard
                                                     previous \<in> shard_snapshot_statuses shared"
      by simp
    show "\<exists>operation. records' (index, shard) = Some operation
                      \<and> shard_position_target operation = (snapshot, index, shard)
                      \<and> shard_position_written operation"
    proof (cases "shard_store shared (Shard_snapshot_blob index shard snapshot) = None")
      case True
      from assms(11)[OF True present'] show ?thesis using assms(2) by auto
    next
      case False
      from owned snapshot_status0 False obtain old where
        old: "records (index, shard) = Some old"
        and target: "shard_position_target old = (snapshot, index, shard)"
        and written: "shard_position_written old"
        unfolding pending_snapshot_blobs_owned_def by blast
      show ?thesis
      proof (cases "(index, shard) = key")
        case True
        with old assms(10) target written have "shard_position_target new = (snapshot, index, shard)
                                                \<and> shard_position_written new" by auto
        with True assms(2) show ?thesis by auto
      next
        case False
        with old assms(2) target written show ?thesis by auto
      qed
    qed
  qed
  have generations': "pending_generations_ok shared'"
    using generations shard_generation_blob_ok_extends[OF assms(3)] assms(5)
    unfolding pending_generations_ok_def by auto
  have uuids': "shard_blobs_uuids_used shared'"
    unfolding shard_blobs_uuids_used_def
  proof (intro allI impI)
    fix blob_name uuid
    assume present': "shard_store shared' blob_name \<noteq> None"
      and shard: "blob_shard blob_name \<noteq> None" and named: "blob_uuid blob_name = Some uuid"
    show "uuid \<in> chosen_uuids shared'"
    proof (cases "shard_store shared blob_name = None")
      case True
      from assms(8)[OF True present' named] show ?thesis .
    next
      case False
      with uuids shard named have "uuid \<in> chosen_uuids shared"
        unfolding shard_blobs_uuids_used_def by blast
      with assms(4) show ?thesis by blast
    qed
  qed
  from sound' owned' generations' uuids' assms(6) show ?thesis
    by (auto simp: shard_guarantee_def)
qed

text \<open>A step that only replaces one record, with the shared state unchanged.\<close>

lemma guarantee_after_record_only:
  assumes "shard_guarantee records shared" and "shard_record_sound key new shared"
    and "\<And>old. records key = Some old \<Longrightarrow> shard_position_target new = shard_position_target old
                                        \<and> (shard_position_written old \<longrightarrow> shard_position_written new)"
  shows "shard_guarantee (records(key \<mapsto> new)) shared"
proof -
  from assms(1) have "\<not> overwrote_blob shared" by (simp add: shard_guarantee_def)
  from guarantee_after_record_step[OF assms(1) refl store_extends_refl order_refl refl this _ _ assms(2,3)]
  show ?thesis by simp
qed

subsection \<open>One lemma per rule\<close>

text \<open>
  @{text startNewShards}: the record starts at its first position. The shard is assigned (a status
  is present), and a previous generation blob is complete by the clause on statuses.
\<close>

lemma start_shard_snapshot_guarantee:
  assumes "shard_guarantee records shared" and "start_shard_snapshot records shared records' shared'"
  shows "shard_guarantee records' shared'"
proof -
  from assms(2) obtain snapshot index shard previous where
    no_shard: "records (index, shard) = None"
    and status: "Init_shard_snapshot_status snapshot index shard previous \<in> shard_snapshot_statuses shared"
    and records': "records' = records
        ((index, shard) \<mapsto> shard_start_position snapshot index shard previous)"
    and shared': "shared' = shared"
    unfolding start_shard_snapshot_def by blast
  have assigned: "shard_assigned shared snapshot index shard"
    using status by (auto simp: shard_assigned_def)
  have position: "shard_position_ok shared (shard_start_position snapshot index shard previous)"
  proof (cases previous)
    case New_shard_generation
    with assigned show ?thesis by (simp add: stored_data_blobs_def)
  next
    case (Shard_generation uuid)
    from assms(1) have "pending_generations_ok shared" by (simp add: shard_guarantee_def)
    with status Shard_generation assigned show ?thesis by (auto simp: pending_generations_ok_def)
  qed
  have own: "shard_record_matches_key (index, shard) (shard_start_position
                                                          snapshot
                                                          index
                                                          shard
                                                          previous)"
    by (rule shard_record_matches_key_target[OF shard_start_position_target])
  have sound: "shard_record_sound
                   (index, shard)
                   (shard_start_position snapshot index shard previous)
                   shared"
    unfolding shard_record_sound_def using own position by (cases previous) simp_all
  show ?thesis
    using guarantee_after_record_only[OF assms(1) sound] no_shard records' shared' by simp
qed

text \<open>
  The read of the shard generation blob: the history it returns is the content of a blob whose data
  blobs are present, because the clause of the position says the blob is complete.
\<close>

lemma read_shard_generation_blob_guarantee:
  assumes "shard_guarantee records shared" and "read_shard_generation_blob
                                                    records
                                                    shared
                                                    records'
                                                    shared'"
  shows "shard_guarantee records' shared'"
proof -
  from assms(2) obtain snapshot index shard previous history repository_store' where
    current: "records (index, shard) = Some (Read_history snapshot index shard previous)"
    and read: "(Blob_content (Shard_generation_content history), repository_store') \<in>
        read_blob (Shard_generation_blob index shard previous) (shard_store shared)"
    and records': "records' = records
        ((index, shard) \<mapsto> Write_generation snapshot index shard history)"
    and shared': "shared' = shared\<lparr>shard_store := repository_store'\<rparr>"
    unfolding read_shard_generation_blob_def by blast
  from read_blob_store[OF read] have store': "repository_store' = shard_store shared" .
  with shared' have shared'_eq: "shared' = shared" by simp
  from read have content: "shard_store shared (Shard_generation_blob index shard previous)
                            = Some (Shard_generation_content history)"
    by (cases "shard_store shared (Shard_generation_blob index shard previous)")
      (auto simp: read_blob_def)
  from shard_guarantee_sound[OF assms(1) current] have old: "shard_record_sound
                                                                 (index, shard)
                                                                 (Read_history
                                                                      snapshot
                                                                      index
                                                                      shard
                                                                      previous)
                                                                 shared" .
  then have own: "shard_record_matches_key (index, shard) (Read_history
                                                               snapshot
                                                               index
                                                               shard
                                                               previous)"
    and assigned: "shard_assigned shared snapshot index shard"
    and ok: "shard_generation_blob_ok (shard_store shared) index shard previous"
    by (simp_all add: shard_record_sound_def)
  from ok content have present: "stored_data_blobs index shard (listed_files history)
                                   \<subseteq> present_blobs (shard_store shared)"
    by (auto simp: shard_generation_blob_ok_def)
  have sound: "shard_record_sound
                   (index, shard)
                   (Write_generation snapshot index shard history)
                   shared"
    using own assigned present
    by (auto simp: shard_record_sound_def shard_record_matches_key_def)
  show ?thesis
    using guarantee_after_record_only[OF assms(1) sound] current records' shared'_eq by simp
qed

text \<open>
  The write of the new shard generation blob (@{text doSnapshotShard}, before any data blob). Its
  name has a fresh UUID, so no blob is overwritten, and the data blobs it lists are present
  (reused) or outstanding (new, and absent because their UUIDs are fresh).
\<close>

lemma write_generation_blob_guarantee:
  assumes "shard_guarantee records shared" and "write_generation_blob
                                                    records
                                                    shared
                                                    records'
                                                    shared'"
  shows "shard_guarantee records' shared'"
proof -
  from assms(2) obtain snapshot index shard history new_generation reused new_files response
    repository_store' where
    current: "records (index, shard) = Some (Write_generation snapshot index shard history)"
    and name_free: "history (snapshot_name_of snapshot) = None"
    and reused: "reused \<subseteq> listed_files history"
    and fresh_generation: "new_generation \<notin> chosen_uuids shared"
    and fresh_files: "data_file_uuid ` new_files \<inter> chosen_uuids shared = {}"
    and written: "(Write_succeeded, repository_store') \<in>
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
  define entries where "entries = with_added_snapshot
                                      history
                                      (snapshot_name_of snapshot)
                                      (reused \<union> new_files)"
  define outstanding where "outstanding = {uuid. Stored_file uuid \<in> new_files}"
  define moved where "moved = Upload_data
                                  snapshot
                                  index
                                  shard
                                  new_generation
                                  (reused \<union> new_files)
                                  outstanding
                                  history"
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
  have absent_data: "\<And>uuid. uuid \<in> outstanding \<Longrightarrow> shard_store shared (Data_blob index shard uuid) = None"
  proof (rule ccontr)
    fix uuid
    assume member: "uuid \<in> outstanding" and present: "shard_store shared (Data_blob index shard uuid) \<noteq> None"
    from uuids present have "uuid \<in> chosen_uuids shared"
      by (auto simp: shard_blobs_uuids_used_def)
    moreover from member have "uuid \<in> data_file_uuid ` new_files"
      unfolding outstanding_def by (auto intro: image_eqI[of uuid data_file_uuid "Stored_file uuid"])
    ultimately show False using fresh_files by blast
  qed
  from shard_guarantee_sound[OF assms(1) current] have old:
    "shard_record_sound (index, shard) (Write_generation snapshot index shard history) shared" .
  then have assigned: "shard_assigned shared snapshot index shard"
    and present: "stored_data_blobs index shard (listed_files history) \<subseteq> present_blobs (shard_store shared)"
    by (simp_all add: shard_record_sound_def)
  have shared'_eq: "shared' = shared\<lparr>
    shard_store  := (shard_store shared) (Shard_generation_blob index shard new_generation \<mapsto> Shard_generation_content entries),
    chosen_uuids := chosen_uuids shared \<union> insert new_generation (data_file_uuid ` new_files)
  \<rparr>"using shared' store' absent_generation no_overwrite by simp
  have store_state': "shard_store shared' = (shard_store shared)
      (Shard_generation_blob index shard new_generation \<mapsto> Shard_generation_content entries)"using shared'_eq by simp
  have assigned': "shard_assigned shared' snapshot index shard"using assigned shared'_eq by (simp add: shard_assigned_def)
  have entries_name: "entries (snapshot_name_of snapshot) = Some (reused \<union> new_files)"by (simp add: entries_def with_added_snapshot_def)
  have listed: "listed_files entries \<subseteq> listed_files history \<union> (reused \<union> new_files)"unfolding entries_def by (rule listed_files_with_added_snapshot_subset)
  have files_listed: "reused \<union> new_files \<subseteq> listed_files entries"unfolding entries_def by (rule listed_files_with_added_snapshot_files)
  have covered: "stored_data_blobs index shard (listed_files entries)
      \<subseteq> present_blobs (shard_store shared')
         \<union> Data_blob index shard ` outstanding"proof
    fix blob_name
    assume "blob_name \<in> stored_data_blobs index shard (listed_files entries)"then obtain uuid where name: "blob_name = Data_blob
                                                                                                                           index
                                                                                                                           shard
                                                                                                                           uuid"and member: "Stored_file uuid \<in> listed_files entries"by (auto simp: stored_data_blobs_def)
    with listed have "Stored_file uuid \<in> listed_files history
                      \<or> Stored_file uuid \<in> reused
                      \<or> Stored_file uuid \<in> new_files"by auto
    then show "blob_name \<in> present_blobs (shard_store shared') \<union> Data_blob index shard ` outstanding"proof (elim disjE)
      assume "Stored_file uuid \<in> listed_files history"with present name store_state' show ?thesis by (auto simp: stored_data_blobs_def present_blobs_def)
    next
      assume "Stored_file uuid \<in> reused"with reused present name store_state' show ?thesis
        by (auto simp: stored_data_blobs_def present_blobs_def)
    next
      assume "Stored_file uuid \<in> new_files"with name show ?thesis by (auto simp: outstanding_def)
    qed
  qed
  have absent_outstanding: "\<forall>uuid \<in> outstanding. shard_store shared' (Data_blob index shard uuid) = None"using absent_data store_state' by simp
  have position: "shard_position_ok shared' moved"unfolding moved_def shard_position_ok.simps
  proof (intro conjI)
    show "shard_assigned shared' snapshot index shard"by (rule assigned')
    show "\<exists>entries'. shard_store shared' (Shard_generation_blob index shard new_generation)
                      = Some (Shard_generation_content entries')
                     \<and> reused \<union> new_files \<subseteq> listed_files entries'
                     \<and> stored_data_blobs index shard (listed_files entries')
                       \<subseteq> present_blobs (shard_store shared') \<union> Data_blob index shard ` outstanding"using store_state' files_listed covered by (intro exI[of _ entries]) simp
    show "\<forall>uuid \<in> outstanding. shard_store shared' (Data_blob index shard uuid) = None"by (rule absent_outstanding)
  qed
  have chosen: "shard_position_uuids moved \<subseteq> chosen_uuids shared'"proof -
    have "outstanding \<subseteq> data_file_uuid ` new_files"unfolding outstanding_def by (auto intro: image_eqI[of _ data_file_uuid "Stored_file _"])
    then show ?thesis unfolding moved_def using shared'_eq by auto
  qed
  have own: "shard_record_matches_key (index, shard) moved"by (rule shard_record_matches_key_target) (simp add: moved_def)
  have entries_agree: "record_entries_agree (shard_store shared') moved"unfolding moved_def using store_state' entries_name name_free by (auto simp: entries_def)
  have sound: "shard_record_sound (index, shard) moved shared'"using own
                                                                         position
                                                                         chosen
                                                                         entries_agree by (simp add: shard_record_sound_def)
  have records'_eq: "records' = records((index, shard) \<mapsto> moved)"using records' by (simp add: moved_def outstanding_def)
  show ?thesis
  proof (rule guarantee_after_record_step[OF assms(1) records'_eq])
    show "store_extends (shard_store shared) (shard_store shared')"using store_state' absent_generation by (simp add: store_extends_write)
    show "chosen_uuids shared \<subseteq> chosen_uuids shared'"using shared'_eq by auto
    show "shard_snapshot_statuses shared' = shard_snapshot_statuses shared"using shared'_eq by simp
    show "\<not> overwrote_blob shared'"using shared'_eq no_overwrite by simp
    show "\<And>blob_name. shard_store shared blob_name = None
            \<Longrightarrow> shard_store shared' blob_name \<noteq> None
            \<Longrightarrow> blob_shard blob_name = Some (index, shard)"using store_state' by (auto split: if_splits)
    show "\<And>blob_name uuid. shard_store shared blob_name = None
            \<Longrightarrow> shard_store shared' blob_name \<noteq> None
            \<Longrightarrow> blob_uuid blob_name = Some uuid
            \<Longrightarrow> uuid \<in> chosen_uuids shared'"using store_state' shared'_eq by (auto split: if_splits)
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
      using store_state' by (auto split: if_splits)
  qed
qed

text \<open>
  The start of the clone of a shard: the two reads leave the store as it is, and the record starts
  with the history that the (complete) previous generation blob holds and the files of the source's
  entry, which the history lists.
\<close>

lemma start_shard_clone_guarantee:
  assumes "shard_guarantee records shared" and "start_shard_clone records shared records' shared'"
  shows "shard_guarantee records' shared'"
proof -
  from assms(2) obtain snapshot source index shard previous history files store_after_history
    store_after_source where
    no_shard: "records (index, shard) = None"
    and status: "Init_shard_snapshot_status snapshot index shard (Shard_generation previous)
                   \<in> shard_snapshot_statuses shared"
    and read: "(Blob_content (Shard_generation_content history), store_after_history) \<in>
        read_blob (Shard_generation_blob index shard previous) (shard_store shared)"
    and source_entry: "history (snapshot_name_of source) = Some files"
    and target_free: "history (snapshot_name_of snapshot) = None"
    and records': "records' = records
        ((index, shard) \<mapsto> Clone_write_snapshot snapshot index shard history files)"
    and shared': "shared' = shared\<lparr>shard_store := store_after_source\<rparr>"
    and read_source: "(Blob_content (Shard_snapshot_content files), store_after_source) \<in>
        read_blob (Shard_snapshot_blob index shard source) store_after_history"
    unfolding start_shard_clone_def by blast
  from read_blob_store[OF read] have store1: "store_after_history = shard_store shared" .
  from read_blob_store[OF read_source] store1 have store2: "store_after_source = shard_store shared" by simp
  with shared' have shared'_eq: "shared' = shared" by simp
  from read have content: "shard_store shared (Shard_generation_blob index shard previous)
                            = Some (Shard_generation_content history)"
    by (cases "shard_store shared (Shard_generation_blob index shard previous)")
      (auto simp: read_blob_def)
  from assms(1) have "pending_generations_ok shared" by (simp add: shard_guarantee_def)
  with status have ok: "shard_generation_blob_ok (shard_store shared) index shard previous"
    by (auto simp: pending_generations_ok_def)
  from ok content have present: "stored_data_blobs index shard (listed_files history)
                                   \<subseteq> present_blobs (shard_store shared)"
    by (auto simp: shard_generation_blob_ok_def)
  from source_entry have files_listed: "files \<subseteq> listed_files history"
    unfolding listed_files_def by auto
  have assigned: "shard_assigned shared snapshot index shard"
    using status by (auto simp: shard_assigned_def)
  have sound: "shard_record_sound
                   (index, shard)
                   (Clone_write_snapshot snapshot index shard history files)
                   shared"
    using assigned present files_listed target_free
    by (auto simp: shard_record_sound_def shard_record_matches_key_def)
  show ?thesis
    using guarantee_after_record_only[OF assms(1) sound] no_shard records' shared'_eq by simp
qed

end
