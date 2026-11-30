theory Shard_Snapshotter_Rely
  imports Snapshots_Base.Shard_Snapshotter_Contract
begin

section \<open>The environment keeps the guarantee\<close>

text \<open>
  The environment obligation of the framework: any step that satisfies the rely keeps the
  guarantee, whether or not the state is reachable (@{text shard_guarantee_after_rely}). The
  rely says what survives: the blobs a record relies on are not removed, no snapshot or data
  blob and no existing blob is written in a shard container, a status of a recorded shard stays until its report, and used UUIDs stay used.
  The lemmas below first turn that into statements about single blobs.
\<close>

text \<open>
  A shard-confined blob that is present (complete) stays present while it stays stored: the
  environment may remove it but not replace it, so it is never replaced by a partial blob.
\<close>

lemma present_blob_stays:
  assumes "\<forall>blob_name. blob_shard blob_name \<noteq> None \<longrightarrow> store blob_name \<noteq> None \<longrightarrow>
           store' blob_name = store blob_name \<or> store' blob_name = None"
    and "blob_name \<in> present_blobs store" and "blob_shard blob_name \<noteq> None"
    and "store' blob_name \<noteq> None"
  shows "blob_name \<in> present_blobs store'"
proof -
  from assms(2) have old: "store blob_name \<noteq> None" "store blob_name \<noteq> Some partial_content"
    by (simp_all add: present_blobs_def)
  from assms(1)[rule_format, OF assms(3) old(1)] assms(4)
  have "store' blob_name = store blob_name"
    by blast
  with old show ?thesis by (simp add: present_blobs_def)
qed

text \<open>
  A shard generation blob that the environment does not remove, and whose data blobs it does not
  remove, is still complete. The environment writes nothing in a shard container, so what stays
  has its content.
\<close>

lemma generation_ok_after_rely:
  assumes "shard_generation_blob_ok store index shard uuid"
    and "\<forall>blob_name. blob_shard blob_name \<noteq> None \<longrightarrow> store blob_name \<noteq> None \<longrightarrow>
           store' blob_name = store blob_name \<or> store' blob_name = None"
    and "\<forall>blob_name \<in> insert (Shard_generation_blob index shard uuid)
                              (blob_children store (Shard_generation_blob index shard uuid)).
           store blob_name \<noteq> None \<longrightarrow> store' blob_name \<noteq> None"
  shows "shard_generation_blob_ok store' index shard uuid"
proof -
  from assms(1) obtain entries where
    content: "store (Shard_generation_blob index shard uuid) = Some (Shard_generation_content entries)"
    and present: "stored_data_blobs index shard (listed_files entries) \<subseteq> present_blobs store"
    by (auto simp: shard_generation_blob_ok_def)
  have children: "blob_children store (Shard_generation_blob index shard uuid)
                  = stored_data_blobs index shard (listed_files entries)"
    using content by (simp add: blob_children_def)
  have kept: "store' (Shard_generation_blob index shard uuid)
                = store (Shard_generation_blob index shard uuid)"
  proof -
    have "store' (Shard_generation_blob index shard uuid) = store (Shard_generation_blob
                                                                       index
                                                                       shard
                                                                       uuid)
          \<or> store' (Shard_generation_blob index shard uuid) = None"
      using assms(2)[rule_format, of "Shard_generation_blob index shard uuid"] content by simp
    moreover have "store' (Shard_generation_blob index shard uuid) \<noteq> None"
      using assms(3) content by simp
    ultimately show ?thesis by simp
  qed
  have "stored_data_blobs index shard (listed_files entries) \<subseteq> present_blobs store'"
  proof
    fix blob_name
    assume member: "blob_name \<in> stored_data_blobs index shard (listed_files entries)"
    with present have old: "store blob_name \<noteq> None" "store blob_name \<noteq> Some partial_content"
      by (auto simp: present_blobs_def)
    from member obtain data_uuid where "blob_name = Data_blob index shard data_uuid"
      by (auto simp: stored_data_blobs_def)
    with assms(2) old(1) have same: "store' blob_name = store blob_name \<or> store' blob_name = None"
      by simp
    from member assms(3) children old(1) have "store' blob_name \<noteq> None" by simp
    with same old show "blob_name \<in> present_blobs store'" by (auto simp: present_blobs_def)
  qed
  with kept content show ?thesis by (auto simp: shard_generation_blob_ok_def)
qed

lemma snapshot_ok_after_rely:
  assumes "shard_snapshot_blob_ok store index shard snapshot"
    and "\<forall>blob_name. blob_shard blob_name \<noteq> None \<longrightarrow> store blob_name \<noteq> None \<longrightarrow>
           store' blob_name = store blob_name \<or> store' blob_name = None"
    and "\<forall>blob_name \<in> insert (Shard_snapshot_blob index shard snapshot)
                              (blob_children store (Shard_snapshot_blob index shard snapshot)).
           store blob_name \<noteq> None \<longrightarrow> store' blob_name \<noteq> None"
  shows "shard_snapshot_blob_ok store' index shard snapshot"
proof -
  from assms(1) obtain files where
    content: "store (Shard_snapshot_blob index shard snapshot) = Some (Shard_snapshot_content files)"
    and present: "stored_data_blobs index shard files \<subseteq> present_blobs store"
    by (auto simp: shard_snapshot_blob_ok_def)
  have children: "blob_children store (Shard_snapshot_blob index shard snapshot)
                  = stored_data_blobs index shard files"
    using content by (simp add: blob_children_def)
  have kept: "store' (Shard_snapshot_blob index shard snapshot)
                = store (Shard_snapshot_blob index shard snapshot)"
  proof -
    have "store' (Shard_snapshot_blob index shard snapshot) = store (Shard_snapshot_blob
                                                                         index
                                                                         shard
                                                                         snapshot)
          \<or> store' (Shard_snapshot_blob index shard snapshot) = None"
      using assms(2)[rule_format, of "Shard_snapshot_blob index shard snapshot"] content by simp
    moreover have "store' (Shard_snapshot_blob index shard snapshot) \<noteq> None"
      using assms(3) content by simp
    ultimately show ?thesis by simp
  qed
  have "stored_data_blobs index shard files \<subseteq> present_blobs store'"
  proof
    fix blob_name
    assume member: "blob_name \<in> stored_data_blobs index shard files"
    with present have old: "store blob_name \<noteq> None" "store blob_name \<noteq> Some partial_content"
      by (auto simp: present_blobs_def)
    from member obtain data_uuid where "blob_name = Data_blob index shard data_uuid"
      by (auto simp: stored_data_blobs_def)
    with assms(2) old(1) have same: "store' blob_name = store blob_name \<or> store' blob_name = None"
      by simp
    from member assms(3) children old(1) have "store' blob_name \<noteq> None" by simp
    with same old show "blob_name \<in> present_blobs store'" by (auto simp: present_blobs_def)
  qed
  with kept content show ?thesis by (auto simp: shard_snapshot_blob_ok_def)
qed

lemma rely_kept:
  assumes "rely_shard_confined records shared shared'" and "blob_shard blob_name \<noteq> None"
    and "shard_store shared blob_name \<noteq> None" and "shard_store shared' blob_name \<noteq> None"
  shows "shard_store shared' blob_name = shard_store shared blob_name"
  using assms unfolding rely_shard_confined_def by metis

text \<open>A blob that is not a shard generation blob is never new after a rely step.\<close>

lemma rely_kept_not_generation:
  assumes "rely_shard_confined records shared shared'" and "blob_shard blob_name \<noteq> None"
    and "\<forall>index shard uuid. blob_name \<noteq> Shard_generation_blob index shard uuid"
    and "shard_store shared' blob_name \<noteq> None"
  shows "shard_store shared' blob_name = shard_store shared blob_name"
  using assms unfolding rely_shard_confined_def by metis

text \<open>
  The stored data blobs that a history lists stay present when the environment removes none of them
  and replaces none.
\<close>

lemma history_present_after_rely:
  assumes "\<forall>blob_name. blob_shard blob_name \<noteq> None \<longrightarrow> store blob_name \<noteq> None \<longrightarrow>
           store' blob_name = store blob_name \<or> store' blob_name = None"
    and "stored_data_blobs index shard (listed_files history) \<subseteq> present_blobs store"
    and "\<forall>blob_name \<in> stored_data_blobs index shard (listed_files history).
           store blob_name \<noteq> None \<longrightarrow> store' blob_name \<noteq> None"
  shows "stored_data_blobs index shard (listed_files history) \<subseteq> present_blobs store'"
proof
  fix blob_name
  assume member: "blob_name \<in> stored_data_blobs index shard (listed_files history)"
  then obtain data_uuid where "blob_name = Data_blob index shard data_uuid"
    by (auto simp: stored_data_blobs_def)
  moreover from member assms(2) have old: "blob_name \<in> present_blobs store" by blast
  moreover from assms(3) member old have "store' blob_name \<noteq> None" by (auto simp: present_blobs_def)
  ultimately show "blob_name \<in> present_blobs store'"
    by (intro present_blob_stays[OF assms(1)]) simp_all
qed

text \<open>
  The clause of a record's position is kept by a rely step: the status stays, and the blobs the
  record relies on stay, with their content.
\<close>

lemma position_after_rely:
  assumes "shard_position_ok shared operation"
    and "rely_shard_history_stays records shared shared'"
    and "rely_shard_confined records shared shared'"
    and "rely_shard_snapshot_statuses records shared shared'"
    and "records key = Some operation"
  shows "shard_position_ok shared' operation"
proof -
  have conf: "\<forall>blob_name. blob_shard blob_name \<noteq> None \<longrightarrow>
      shard_store shared blob_name \<noteq> None \<longrightarrow>
      shard_store shared' blob_name = shard_store shared blob_name
      \<or> shard_store shared' blob_name = None"
    using assms(3) unfolding rely_shard_confined_def by metis
  have stays: "\<forall>blob_name \<in> record_relied_blobs (shard_store shared) operation.
      shard_store shared blob_name \<noteq> None \<longrightarrow> shard_store shared' blob_name \<noteq> None"
    using assms(2,5) unfolding rely_shard_history_stays_def by blast
  have assigned: "\<And>snapshot index shard. shard_position_target operation = (snapshot, index, shard)
      \<Longrightarrow> shard_assigned shared snapshot index shard \<Longrightarrow> shard_assigned shared' snapshot index shard"
    using assms(4,5) unfolding rely_shard_snapshot_statuses_def shard_assigned_def by blast
  show ?thesis
  proof (cases operation)
    case (Read_history snapshot index shard previous)
    with assms(1) have ok: "shard_generation_blob_ok (shard_store shared) index shard previous"
      and pend: "shard_assigned shared snapshot index shard" by simp_all
    from assigned[OF _ pend] Read_history have "shard_assigned shared' snapshot index shard" by simp
    moreover have "shard_generation_blob_ok (shard_store shared') index shard previous"
      using generation_ok_after_rely[OF ok conf] stays Read_history by simp
    ultimately show ?thesis using Read_history by simp
  next
    case (Write_generation snapshot index shard history)
    with assms(1) have present: "stored_data_blobs index shard (listed_files history)
                                   \<subseteq> present_blobs (shard_store shared)"
      and pend: "shard_assigned shared snapshot index shard" by simp_all
    from assigned[OF _ pend] Write_generation have "shard_assigned shared' snapshot index shard" by simp
    moreover have "stored_data_blobs index shard (listed_files history)
                     \<subseteq> present_blobs (shard_store shared')"
    proof
      fix blob_name
      assume member: "blob_name \<in> stored_data_blobs index shard (listed_files history)"
      then obtain data_uuid where "blob_name = Data_blob index shard data_uuid"
        by (auto simp: stored_data_blobs_def)
      moreover from member present have old: "blob_name \<in> present_blobs (shard_store shared)" by blast
      moreover from stays Write_generation member old
      have "shard_store shared' blob_name \<noteq> None" by (auto simp: present_blobs_def)
      ultimately show "blob_name \<in> present_blobs (shard_store shared')"
        by (intro present_blob_stays[OF conf]) simp_all
    qed
    ultimately show ?thesis using Write_generation by simp
  next
    case (Upload_data snapshot index shard new files outstanding history)
    from assms(1) Upload_data obtain entries where
      pend: "shard_assigned shared snapshot index shard"
      and content: "shard_store shared (Shard_generation_blob index shard new)
                    = Some (Shard_generation_content entries)"
      and files: "files \<subseteq> listed_files entries"
      and covered: "stored_data_blobs index shard (listed_files entries)
                    \<subseteq> present_blobs (shard_store shared) \<union> Data_blob index shard ` outstanding"
      and absent: "\<forall>uuid \<in> outstanding. shard_store shared (Data_blob index shard uuid) = None"
      by auto
    have children: "blob_children (shard_store shared) (Shard_generation_blob index shard new)
                    = stored_data_blobs index shard (listed_files entries)"
      using content by (simp add: blob_children_def)
    have kept: "shard_store shared' (Shard_generation_blob index shard new)
                  = shard_store shared (Shard_generation_blob index shard new)"
    proof -
      have "shard_store shared' (Shard_generation_blob index shard new)
            = shard_store shared (Shard_generation_blob index shard new)
            \<or> shard_store shared' (Shard_generation_blob index shard new) = None"
        using conf[rule_format, of "Shard_generation_blob index shard new"] content by simp
      moreover have "shard_store shared' (Shard_generation_blob index shard new) \<noteq> None"
        using stays content Upload_data by simp
      ultimately show ?thesis by simp
    qed
    have covered': "stored_data_blobs index shard (listed_files entries)
                    \<subseteq> present_blobs (shard_store shared') \<union> Data_blob index shard ` outstanding"
    proof
      fix blob_name
      assume member: "blob_name \<in> stored_data_blobs index shard (listed_files entries)"
      show "blob_name \<in> present_blobs (shard_store shared') \<union> Data_blob index shard ` outstanding"
      proof (cases "shard_store shared blob_name = None")
        case True
        with member covered show ?thesis by (auto simp: present_blobs_def)
      next
        case False
        with member covered have "blob_name \<in> present_blobs (shard_store shared)
                                  \<or> blob_name \<in> Data_blob index shard ` outstanding" by blast
        then show ?thesis
        proof (elim disjE)
          assume old: "blob_name \<in> present_blobs (shard_store shared)"
          from member obtain data_uuid where data: "blob_name = Data_blob index shard data_uuid"
            by (auto simp: stored_data_blobs_def)
          from stays member children Upload_data old
          have "shard_store shared' blob_name \<noteq> None"
            by (auto simp: present_blobs_def)
          with data present_blob_stays[OF conf old]
          show ?thesis by simp
        qed blast
      qed
    qed
    have absent': "\<forall>uuid \<in> outstanding. shard_store shared' (Data_blob index shard uuid) = None"
    proof
      fix uuid
      assume "uuid \<in> outstanding"
      with absent have "shard_store shared (Data_blob index shard uuid) = None" by blast
      show "shard_store shared' (Data_blob index shard uuid) = None"
      proof (rule ccontr)
        assume present: "shard_store shared' (Data_blob index shard uuid) \<noteq> None"
        from rely_kept_not_generation[OF assms(3) _ _ present] \<open>shard_store shared (Data_blob index
                                                                         shard
                                                                         uuid) = None\<close>
        show False using present by simp
      qed
    qed
    from assigned[OF _ pend] Upload_data have "shard_assigned shared' snapshot index shard" by simp
    with Upload_data kept content files covered' absent'
    show ?thesis by auto
  next
    case (Report_result snapshot index shard new history)
    with assms(1) have gen_ok: "shard_generation_blob_ok (shard_store shared) index shard new"
      and snapshot_ok: "shard_snapshot_blob_ok (shard_store shared) index shard snapshot"
      and pend: "shard_assigned shared snapshot index shard" by simp_all
    from assigned[OF _ pend] Report_result have "shard_assigned shared' snapshot index shard" by simp
    moreover have "shard_generation_blob_ok (shard_store shared') index shard new"
      using generation_ok_after_rely[OF gen_ok conf] stays Report_result by auto
    moreover have "shard_snapshot_blob_ok (shard_store shared') index shard snapshot"
      using snapshot_ok_after_rely[OF snapshot_ok conf] stays Report_result by auto
    ultimately show ?thesis using Report_result by simp
  next
    case (Clone_write_snapshot snapshot index shard history files)
    with assms(1) have present: "stored_data_blobs index shard (listed_files history)
                                   \<subseteq> present_blobs (shard_store shared)"
      and pend: "shard_assigned shared snapshot index shard" by simp_all
    from assigned[OF _ pend] Clone_write_snapshot have "shard_assigned shared' snapshot index shard" by simp
    moreover have "stored_data_blobs index shard (listed_files history) \<subseteq> present_blobs (shard_store shared')"
      by (rule history_present_after_rely[OF conf present]) (use stays Clone_write_snapshot in simp)
    ultimately show ?thesis using Clone_write_snapshot by simp
  next
    case (Clone_write_generation snapshot index shard history files)
    with assms(1) have present: "stored_data_blobs index shard (listed_files history)
                                   \<subseteq> present_blobs (shard_store shared)"
      and snapshot_ok: "shard_snapshot_blob_ok (shard_store shared) index shard snapshot"
      and pend: "shard_assigned shared snapshot index shard" by simp_all
    from assigned[OF _ pend] Clone_write_generation have "shard_assigned shared' snapshot index shard" by simp
    moreover have "stored_data_blobs index shard (listed_files history) \<subseteq> present_blobs (shard_store shared')"
      by (rule history_present_after_rely[OF conf present]) (use stays Clone_write_generation in auto)
    moreover have "shard_snapshot_blob_ok (shard_store shared') index shard snapshot"
      using snapshot_ok_after_rely[OF snapshot_ok conf] stays Clone_write_generation by auto
    ultimately show ?thesis using Clone_write_generation by simp
  qed
qed

lemma entries_agree_after_rely:
  assumes "record_entries_agree (shard_store shared) operation"
    and "rely_shard_history_stays records shared shared'"
    and "rely_shard_confined records shared shared'"
    and "records key = Some operation"
  shows "record_entries_agree (shard_store shared') operation"
proof -
  have stays: "\<forall>blob_name \<in> record_relied_blobs (shard_store shared) operation.
      shard_store shared blob_name \<noteq> None \<longrightarrow> shard_store shared' blob_name \<noteq> None"
    using assms(2,4) unfolding rely_shard_history_stays_def by blast
  show ?thesis
  proof (cases operation)
    case (Upload_data snapshot index shard new files outstanding history)
    with assms(1) obtain entries where
      content: "shard_store shared (Shard_generation_blob index shard new)
                = Some (Shard_generation_content entries)"
      and entry: "entries (snapshot_name_of snapshot) = Some files"
      and built: "entries = with_added_snapshot history (snapshot_name_of snapshot) files"
      and fresh: "history (snapshot_name_of snapshot) = None" by auto
    from stays Upload_data content
    have "shard_store shared' (Shard_generation_blob index shard new) \<noteq> None" by simp
    from rely_kept[OF assms(3) _ _ this] content entry built fresh Upload_data
    show ?thesis by auto
  next
    case (Report_result snapshot index shard new history)
    with assms(1) obtain entries files where
      content: "shard_store shared (Shard_generation_blob index shard new)
                = Some (Shard_generation_content entries)"
      and written: "shard_store shared (Shard_snapshot_blob index shard snapshot)
                    = Some (Shard_snapshot_content files)"
      and entry: "entries (snapshot_name_of snapshot) = Some files"
      and built: "entries = with_added_snapshot history (snapshot_name_of snapshot) files"
      and fresh: "history (snapshot_name_of snapshot) = None" by auto
    from stays Report_result content written
    have gen_present: "shard_store shared' (Shard_generation_blob index shard new) \<noteq> None"
      and written_present: "shard_store shared' (Shard_snapshot_blob index shard snapshot) \<noteq> None"
      by simp_all
    from rely_kept[OF assms(3) _ _ gen_present] rely_kept[OF assms(3) _ _ written_present]
      content written entry built fresh Report_result show ?thesis by auto
  next
    case (Clone_write_snapshot snapshot index shard history files)
    with assms(1) show ?thesis by simp
  next
    case (Clone_write_generation snapshot index shard history files)
    with assms(1) have written: "shard_store shared (Shard_snapshot_blob index shard snapshot)
                                 = Some (Shard_snapshot_content files)"
      and rest: "files \<subseteq> listed_files history \<and> history (snapshot_name_of snapshot) = None" by simp_all
    from stays Clone_write_generation written
    have "shard_store shared' (Shard_snapshot_blob index shard snapshot) \<noteq> None" by simp
    from rely_kept[OF assms(3) _ _ this] written rest Clone_write_generation show ?thesis by auto
  qed simp_all
qed

text \<open>
  The environment obligation: every step that satisfies the rely keeps the guarantee, for any such
  step, whatever the other components are. The statement does not need the state to be reachable.
\<close>

lemma shard_guarantee_after_rely:
  assumes "shard_guarantee records shared" and "shard_rely records shared shared'"
  shows "shard_guarantee records shared'"
proof -
  from assms(1) have sound: "\<And>key operation. records key = Some operation
        \<Longrightarrow> shard_record_sound key operation shared"
    by (rule shard_guarantee_sound)
  from assms(1) have owned: "pending_snapshot_blobs_owned records shared"
    and uuids: "shard_blobs_uuids_used shared"
    and no_overwrite: "\<not> overwrote_blob shared"
    by (simp_all add: shard_guarantee_def)
  from assms(2) have history: "rely_shard_history_stays records shared shared'"
    and confined: "rely_shard_confined records shared shared'"
    and statuses: "rely_shard_snapshot_statuses records shared shared'"
    and fresh: "rely_shard_fresh shared shared'"
    by (simp_all add: shard_rely_def)
  have sound': "\<And>key operation. records key = Some operation
        \<Longrightarrow> shard_record_sound key operation shared'"
  proof -
    fix key operation
    assume key: "records key = Some operation"
    from sound[OF key] have own: "shard_record_matches_key key operation"
      and position: "shard_position_ok shared operation"
      and entries: "record_entries_agree (shard_store shared) operation"
      and chosen: "shard_position_uuids operation \<subseteq> chosen_uuids shared"
      by (simp_all add: shard_record_sound_def)
    from fresh chosen have "shard_position_uuids operation \<subseteq> chosen_uuids shared'"
      by (auto simp: rely_shard_fresh_def)
    with own position_after_rely[OF position history confined statuses key]
      entries_agree_after_rely[OF entries history confined key]
    show "shard_record_sound key operation shared'" by (simp add: shard_record_sound_def)
  qed
  have owned': "pending_snapshot_blobs_owned records shared'"
    unfolding pending_snapshot_blobs_owned_def
  proof (intro allI impI)
    fix snapshot index shard previous
    assume snapshot_status': "Init_shard_snapshot_status snapshot index shard previous \<in> shard_snapshot_statuses shared'"
      and present': "shard_store shared' (Shard_snapshot_blob index shard snapshot) \<noteq> None"
    show "\<exists>operation. records (index, shard) = Some operation
                      \<and> shard_position_target operation = (snapshot, index, shard)
                      \<and> shard_position_written operation"
    proof (cases "Init_shard_snapshot_status snapshot index shard previous \<in> shard_snapshot_statuses shared")
      case True
      moreover from rely_kept_not_generation[OF confined _ _ present'] present'
      have "shard_store shared (Shard_snapshot_blob index shard snapshot) \<noteq> None" by simp
      ultimately show ?thesis
        using owned unfolding pending_snapshot_blobs_owned_def by blast
    next
      case False
      with statuses snapshot_status' have "shard_store shared' (Shard_snapshot_blob
                                                                    index
                                                                    shard
                                                                    snapshot)
                                           =
                                            None"
        unfolding rely_shard_snapshot_statuses_def by blast
      with present' show ?thesis by simp
    qed
  qed
  have generations': "pending_generations_ok shared'"
    using statuses unfolding pending_generations_ok_def rely_shard_snapshot_statuses_def by blast
  have uuids': "shard_blobs_uuids_used shared'"
    unfolding shard_blobs_uuids_used_def
  proof (intro allI impI)
    fix blob_name uuid
    assume present': "shard_store shared' blob_name \<noteq> None"
      and shard: "blob_shard blob_name \<noteq> None" and named: "blob_uuid blob_name = Some uuid"
    show "uuid \<in> chosen_uuids shared'"
    proof (cases "shard_store shared blob_name = None")
      case True
      with confined shard present' obtain index shard_id uuid' where
        "blob_name = Shard_generation_blob index shard_id uuid'" "uuid' \<in> chosen_uuids shared'"
        unfolding rely_shard_confined_def by metis
      with named show ?thesis by simp
    next
      case False
      with uuids shard named have "uuid \<in> chosen_uuids shared"
        by (auto simp: shard_blobs_uuids_used_def)
      with fresh show ?thesis by (auto simp: rely_shard_fresh_def)
    qed
  qed
  from fresh no_overwrite have "\<not> overwrote_blob shared'" by (auto simp: rely_shard_fresh_def)
  with sound' owned' generations' uuids' show ?thesis by (auto simp: shard_guarantee_def)
qed

end
