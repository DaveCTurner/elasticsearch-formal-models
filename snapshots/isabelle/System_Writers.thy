theory System_Writers
  imports System_Frame
begin

section \<open>Who writes the shared part in a step\<close>

text \<open>
  A system step changes the shared part through at most one writer: the shard snapshotter, the root
  protocol, the finalizer, the delete, the removal tails or the restore, each through its
  injection, or the master's publication of a marker. In every other step (the master alone, and
  the joint events whose other side writes nothing) the shared part is as it was. The lemma below
  says which, with the writer's own step. It is the case split that the discharge of every
  obligation starts from.
\<close>

definition shard_writes :: "component set \<Rightarrow> system \<Rightarrow> system \<Rightarrow> bool"
  where "shard_writes participants sys sys' \<longleftrightarrow>
    Shard_component \<in> participants
    \<and> (\<exists>event shared_after.
         shard_snapshotter_step
             (system_shard sys)
             (shard_view (system_common sys))
             event
             (system_shard sys')
             shared_after
         \<and> system_common sys' = shard_inject shared_after (system_common sys))"

definition root_writes :: "component set \<Rightarrow> system \<Rightarrow> system \<Rightarrow> bool"
  where "root_writes participants sys sys' \<longleftrightarrow>
    Root_component \<in> participants
    \<and> (\<exists>event shared_after.
         (root_protocol_step
              (system_root sys)
              (root_view (system_common sys))
              event
              (system_root sys')
              shared_after
          \<or> root_fault_alone_step
                (system_root sys)
                (root_view (system_common sys))
                (system_root sys')
                shared_after
          \<or> root_adopt_step
                (system_root sys)
                (root_view (system_common sys))
                (system_root sys')
                shared_after)
         \<and> system_common sys' = root_inject shared_after (system_common sys))"

definition finalize_writes :: "component set \<Rightarrow> system \<Rightarrow> system \<Rightarrow> bool"
  where "finalize_writes participants sys sys' \<longleftrightarrow>
    Finalize_component \<in> participants
    \<and> (\<exists>event shared_after.
         finalizer_fault_step
             (system_finalize sys)
             (finalize_view (system_common sys))
             event
             (system_finalize sys')
             shared_after
         \<and> system_common sys' = finalize_inject shared_after (system_common sys))"

definition delete_writes :: "component set \<Rightarrow> system \<Rightarrow> system \<Rightarrow> bool"
  where "delete_writes participants sys sys' \<longleftrightarrow>
    Delete_component \<in> participants
    \<and> (\<exists>event shared_after.
         delete_fault_step
             (system_delete sys)
             (delete_view (system_common sys))
             event
             (system_delete sys')
             shared_after
         \<and> system_common sys' = delete_inject shared_after (system_common sys))"

definition removal_writes :: "component set \<Rightarrow> system \<Rightarrow> system \<Rightarrow> bool"
  where "removal_writes participants sys sys' \<longleftrightarrow>
    Removal_component \<in> participants
    \<and> (\<exists>event shared_after.
         system_removal.removal_step
             (system_removal sys)
             (removal_shared_of sys)
             event
             (system_removal sys')
             shared_after
         \<and> system_common sys' = removal_inject shared_after (system_common sys))"

definition restore_writes :: "component set \<Rightarrow> system \<Rightarrow> system \<Rightarrow> bool"
  where "restore_writes participants sys sys' \<longleftrightarrow>
    Restore_component \<in> participants
    \<and> (\<exists>event shared_after.
         restore_step
             (system_restore sys)
             (restore_view (system_common sys))
             event
             (system_restore sys')
             shared_after
         \<and> system_common sys' = restore_inject shared_after (system_common sys))"

definition snapshot_status_published :: "system \<Rightarrow> system \<Rightarrow> bool"
  where "snapshot_status_published sys sys' \<longleftrightarrow>
    (\<exists>entry index shard previous.
       entry \<in> set (entries (system_sip sys))
       \<and> shards entry (index, shard) = Some (Shard_Snapshot_Status.Shard_init previous)
       \<and> system_common sys' = (system_common sys)\<lparr>system_snapshot_statuses :=
             publish_statuses
                 entry
                 index
                 shard
                 previous
                 (system_snapshot_statuses (system_common sys))\<rparr>)"

lemma system_step_writer:
  assumes "system_step participants sys sys'"
  shows "system_common sys' = system_common sys
         \<or> snapshot_status_published sys sys'
         \<or> shard_writes participants sys sys'
         \<or> root_writes participants sys sys'
         \<or> finalize_writes participants sys sys'
         \<or> delete_writes participants sys sys'
         \<or> removal_writes participants sys sys'
         \<or> restore_writes participants sys sys'
         \<or> system_restart sys sys'"
  using assms
proof (cases rule: system_step.cases)
  case (sip_alone event sip_after)
  then show ?thesis by simp
next
  case (publish_snapshot_statuses snapshot_status_entry snapshot_status_index snapshot_status_shard snapshot_status_previous)
  then show ?thesis by (auto simp: snapshot_status_published_def)
next
  case (shard_alone shard_after shared_after)
  then have "shard_writes participants sys sys'"
    by (auto simp: shard_writes_def shard_inject_def intro!: exI[of _ None] exI[of _ shared_after])
  then show ?thesis by simp
next
  case (root_alone root_after shared_after)
  then have "root_writes participants sys sys'"
    by (auto simp: root_writes_def intro!: exI[of _ None] exI[of _ shared_after])
  then show ?thesis by simp
next
  case (root_fault_alone root_after shared_after)
  then have "root_writes participants sys sys'"
    by (auto simp: root_writes_def intro!: exI[of _ None] exI[of _ shared_after])
  then show ?thesis by simp
next
  case (finalize_alone finalize_after shared_after)
  then have "finalize_writes participants sys sys'"
    by (auto simp: finalize_writes_def finalizer_fault_step_def intro!: exI[of _ None] exI[of _ shared_after])
  then show ?thesis by simp
next
  case (root_fail_answer_finalize root_after snapshot_id expected existing new_data finalize_after sip_after)
  then show ?thesis by simp
next
  case (finalize_write_failed snapshot_id finalize_after shared_after sip_after)
  then have "finalize_writes participants sys sys'"
    by (auto simp: finalize_writes_def
        intro!: exI[of _ "Some (Finalize_failure_reported snapshot_id)"] exI[of _ shared_after])
  then show ?thesis by simp
next
  case (delete_alone delete_after shared_after)
  then have "delete_writes participants sys sys'"
    by (auto simp: delete_writes_def delete_fault_step_def intro!: exI[of _ None] exI[of _ shared_after])
  then show ?thesis by simp
next
  case (root_fail_answer_delete root_after run rewrite_map new_data delete_after sip_after)
  then show ?thesis by simp
next
  case (delete_write_failed key delete_after shared_after sip_after)
  then have "delete_writes participants sys sys'"
    by (auto simp: delete_writes_def delete_fault_step_def
        intro!: exI[of _ "Some (Delete_reported Delete_failed)"] exI[of _ shared_after]
        exI[of _ "fst key"] exI[of _ "snd key"])
  then show ?thesis by simp
next
  case (removal_alone removal_after shared_after)
  then have "removal_writes participants sys sys'"
    by (auto simp: removal_writes_def intro!: exI[of _ None] exI[of _ shared_after])
  then show ?thesis by simp
next
  case (restore_alone restore_after shared_after)
  then have "restore_writes participants sys sys'"
    by (auto simp: restore_writes_def intro!: exI[of _ None] exI[of _ shared_after])
  then show ?thesis by simp
next
  case (shard_result result shard_after shared_after sip_after)
  then have "shard_writes participants sys sys'"
    by (auto simp: shard_writes_def intro!: exI[of _ "Some result"] exI[of _ shared_after])
  then show ?thesis by simp
next
  case (finalize_request request sip_after finalize_after)
  then show ?thesis by simp
next
  case (root_request_finalize request finalize_after root_after)
  then show ?thesis by simp
next
  case (root_publish_finalize new_generation root_after shared_after snapshot_id expected existing new_data finalize_after sip_after)
  then have "root_writes participants sys sys'"
    by (auto simp: root_writes_def intro!: exI[of _ "Some (Root_answered (Published new_generation))"] exI[of _ shared_after])
  then show ?thesis by simp
next
  case (root_resolve_adopt candidate repository_data root_after shared_after sip_after)
  from root_fault_step_adopt[OF root_resolve_adopt(2)] root_resolve_adopt(4)
  have step: "root_adopt_step
                  (system_root sys)
                  (root_view (system_common sys))
                  (system_root sys')
                  shared_after"
    by simp
  have "root_writes participants sys sys'"
    unfolding root_writes_def
    by (rule conjI, use root_resolve_adopt(1) in simp,
        rule exI[of _ "Some (Root_resolved candidate repository_data)"], rule exI[of _ shared_after],
        rule conjI, rule disjI2, rule disjI2, rule step, use root_resolve_adopt(4) in simp)
  then show ?thesis by simp
next
  case (delete_request request sip_after delete_after)
  then show ?thesis by simp
next
  case (root_request_delete request delete_after root_after)
  then show ?thesis by simp
next
  case (root_publish_delete publish_generation root_after shared_after publish_run publish_rewrite publish_data delete_after publish_sip)
  then have "root_writes participants sys sys'"
    by (auto simp: root_writes_def intro!: exI[of _ "Some (Root_answered (Published publish_generation))"] exI[of _ shared_after])
  then show ?thesis by simp
next
  case (delete_report reported_generation reported_shards delete_after sip_after)
  then show ?thesis by simp
next
  case (finalize_list request finalize_after removal_after)
  then show ?thesis by simp
next
  case (delete_list request delete_after removal_after)
  then show ?thesis by simp
next
  case (repository_cleanup_list old blobs containers removal_after)
  then show ?thesis by simp
next
  case (restore_marker marker restore_after sip_after)
  then show ?thesis by simp
next
  case master_takeover
  then show ?thesis by (simp add: system_takeover_def)
next
  case full_cluster_restart
  then show ?thesis by simp
qed

subsection \<open>What each writer does to the store and the ghosts\<close>

text \<open>
  The used UUIDs only grow in every step of a writer of blobs. Each writer's other facts (the
  store only gains blobs, and which blobs) are in its own guarantee theory.
\<close>

lemma shard_step_chosen:
  assumes "shard_snapshotter_step records shared event records' shared'"
  shows "chosen_uuids shared \<subseteq> chosen_uuids shared'"
  using assms
  unfolding shard_snapshotter_step_def start_shard_snapshot_def read_shard_generation_blob_def
    write_generation_blob_def upload_data_blob_def write_shard_level_snapshot_blob_def
    report_shard_result_def fail_shard_snapshot_def fail_read_history_def fail_write_generation_def
    fail_upload_data_def fail_write_shard_level_snapshot_blob_def abandon_shard_snapshot_def answer_shard_status_def
    start_shard_clone_def write_clone_snapshot_blob_def write_clone_generation_blob_def
    fail_write_clone_snapshot_blob_def fail_write_clone_generation_blob_def
  by auto

lemma delete_step_chosen:
  assumes "delete_step local shared event local' shared'"
  shows "chosen_uuids shared \<subseteq> chosen_uuids shared'"
  using assms
  unfolding delete_step_def delete_list_root_blobs_def delete_read_old_data_def
    delete_list_index_containers_def delete_list_shard_def delete_read_shard_generation_def
    delete_write_shard_generation_def delete_start_def delete_send_write_index_gen_def
    delete_receive_published_def delete_report_done_def delete_emit_removal_list_def
  by auto

text \<open>
  The shard generation blobs a record reads have used UUIDs, so a UUID that a writer chooses
  afresh is none of theirs.
\<close>

lemma record_read_uuid_used:
  assumes "shard_guarantee records shared" and "records key = Some operation"
    and "blob_name \<in> record_read_blobs operation" and "blob_uuid blob_name = Some uuid"
  shows "uuid \<in> chosen_uuids shared"
proof -
  from shard_guarantee_sound[OF assms(1,2)] have position: "shard_position_ok shared operation"
    and chosen: "shard_position_uuids operation \<subseteq> chosen_uuids shared"
    by (simp_all add: shard_record_sound_def)
  from assms(1) have used: "shard_blobs_uuids_used shared" by (simp add: shard_guarantee_def)
  show ?thesis
  proof (cases operation)
    case (Read_history snapshot index shard previous)
    with assms(3,4) have name: "blob_name = Shard_generation_blob index shard previous"
      and uuid: "uuid = previous" by auto
    from position Read_history name have "shard_store shared blob_name \<noteq> None"
      by (auto simp: shard_generation_blob_ok_def)
    with used name uuid assms(4) show ?thesis by (auto simp: shard_blobs_uuids_used_def)
  next
    case (Write_generation snapshot index shard history)
    with assms(3) show ?thesis by simp
  next
    case (Upload_data snapshot index shard new files outstanding history)
    with assms(3,4) have "uuid = new" by auto
    with chosen Upload_data show ?thesis by auto
  next
    case (Report_result snapshot index shard new history)
    with assms(3,4) have "uuid = new" by auto
    with chosen Report_result show ?thesis by auto
  next
    case (Clone_write_snapshot snapshot index shard history files)
    with assms(3) show ?thesis by simp
  next
    case (Clone_write_generation snapshot index shard history files)
    with assms(3,4) show ?thesis by auto
  qed
qed

text \<open>
  The store after a step of the shard snapshotter: it only gains a blob, absent before, in a shard
  container. The guarantee is what rules out the overwrite.
\<close>

lemma shard_step_store:
  assumes "shard_guarantee records shared"
    and "shard_snapshotter_step records shared event records' shared'"
  shows "store_extends (shard_store shared) (shard_store shared')"
    and "\<And>blob_name. shard_store shared' blob_name \<noteq> shard_store shared blob_name
            \<Longrightarrow> shard_store shared blob_name = None \<and> blob_shard blob_name \<noteq> None"
proof -
  from shard_step_guarantee[OF assms(1,2)] have not_overwritten: "\<not> overwrote_blob shared'"
    by (simp add: shard_guarantee_def)
  from step_frame[OF assms(2)] obtain key where
    shape: "shard_store shared' = shard_store shared
            \<or> (\<exists>blob_name content. shard_store shared' = (shard_store shared)(blob_name \<mapsto> content)
                                   \<and> blob_shard blob_name = Some key
                                   \<and> (shard_store shared blob_name \<noteq> None \<longrightarrow> overwrote_blob shared'))"
    by blast
  from shape show "store_extends (shard_store shared) (shard_store shared')"
  proof
    assume "shard_store shared' = shard_store shared"
    then show ?thesis by (simp add: store_extends_refl)
  next
    assume "\<exists>blob_name content. shard_store shared' = (shard_store shared)(blob_name \<mapsto> content)
                                \<and> blob_shard blob_name = Some key
                                \<and> (shard_store shared blob_name \<noteq> None \<longrightarrow> overwrote_blob shared')"
    then obtain blob_name content where store: "shard_store shared' = (shard_store shared)(blob_name \<mapsto> content)"
      and "shard_store shared blob_name \<noteq> None \<longrightarrow> overwrote_blob shared'" by blast
    with not_overwritten have "shard_store shared blob_name = None" by blast
    with store show ?thesis by (simp add: store_extends_write)
  qed
  fix blob_name
  assume changed: "shard_store shared' blob_name \<noteq> shard_store shared blob_name"
  from shape show "shard_store shared blob_name = None \<and> blob_shard blob_name \<noteq> None"
  proof
    assume "shard_store shared' = shard_store shared"
    with changed show ?thesis by simp
  next
    assume "\<exists>written content. shard_store shared' = (shard_store shared)(written \<mapsto> content)
                              \<and> blob_shard written = Some key
                              \<and> (shard_store shared written \<noteq> None \<longrightarrow> overwrote_blob shared')"
    then obtain written content where store: "shard_store shared' = (shard_store shared)(written \<mapsto> content)"
      and shard: "blob_shard written = Some key"
      and "shard_store shared written \<noteq> None \<longrightarrow> overwrote_blob shared'" by blast
    with not_overwritten have absent: "shard_store shared written = None" by blast
    from changed store have "blob_name = written" by (auto split: if_splits)
    with absent shard show ?thesis by simp
  qed
qed

text \<open>
  A step of the shard snapshotter changes the blob of a shard generation only for a UUID that was
  not yet chosen: the generation blob is written under the fresh UUID of the record's new generation.
\<close>

lemma shard_step_generation_blob:
  assumes "shard_snapshotter_step records shared event records' shared'"
    and "shard_store shared' (Shard_generation_blob index shard uuid)
         \<noteq> shard_store shared (Shard_generation_blob index shard uuid)"
  shows "uuid \<notin> chosen_uuids shared"
  using assms(1) unfolding shard_snapshotter_step_def
proof (elim disjE conjE exE)
  assume "start_shard_snapshot records shared records' shared'"
  with assms(2) show ?thesis unfolding start_shard_snapshot_def by auto
next
  assume "read_shard_generation_blob records shared records' shared'"
  then obtain repository_store' response blob_name where
    read: "(response, repository_store') \<in> read_blob blob_name (shard_store shared)"
    and "shared' = shared\<lparr>shard_store := repository_store'\<rparr>"
    unfolding read_shard_generation_blob_def by auto
  with read_blob_store[OF read] assms(2) show ?thesis by auto
next
  assume "write_generation_blob records shared records' shared'"
  then obtain index' shard' new_generation content repository_store' where
    written: "(Write_succeeded, repository_store') \<in>
        write_blob
            False
            (Shard_generation_blob index' shard' new_generation)
            content
            (shard_store shared)"
    and fresh: "new_generation \<notin> chosen_uuids shared"
    and store': "shard_store shared' = repository_store'"
    unfolding write_generation_blob_def by auto
  show ?thesis
  proof (cases "Shard_generation_blob index shard uuid
                = Shard_generation_blob index' shard' new_generation")
    case True
    then show ?thesis using fresh by simp
  next
    case False
    from write_blob_frame[OF written False] store' assms(2)
    show ?thesis by simp
  qed
next
  assume "upload_data_blob records shared records' shared'"
  then obtain index' shard' file_uuid repository_store' where
    written: "(Write_succeeded, repository_store') \<in>
        write_blob False (Data_blob index' shard' file_uuid) Data_content (shard_store shared)"
    and store': "shard_store shared' = repository_store'"
    unfolding upload_data_blob_def by auto
  from write_blob_frame[OF written] store' assms(2)
  show ?thesis by simp
next
  assume "write_shard_level_snapshot_blob records shared records' shared'"
  then obtain index' shard' snapshot files repository_store' where
    written: "(Write_succeeded, repository_store') \<in>
        write_blob
            False
            (Shard_snapshot_blob index' shard' snapshot)
            (Shard_snapshot_content files)
            (shard_store shared)"
    and store': "shard_store shared' = repository_store'"
    unfolding write_shard_level_snapshot_blob_def by auto
  from write_blob_frame[OF written] store' assms(2)
  show ?thesis by simp
next
  assume "start_shard_clone records shared records' shared'"
  then have "shared' = shared" by (rule start_shard_clone_shared)
  with assms(2) show ?thesis by auto
next
  assume "write_clone_snapshot_blob records shared records' shared'"
  then obtain index' shard' snapshot files repository_store' where
    written: "(Write_succeeded, repository_store') \<in>
        write_blob
            False
            (Shard_snapshot_blob index' shard' snapshot)
            (Shard_snapshot_content files)
            (shard_store shared)"
    and store': "shard_store shared' = repository_store'"
    unfolding write_clone_snapshot_blob_def by auto
  from write_blob_frame[OF written] store' assms(2)
  show ?thesis by simp
next
  assume "write_clone_generation_blob records shared records' shared'"
  then obtain index' shard' new_generation content repository_store' where
    written: "(Write_succeeded, repository_store') \<in>
        write_blob
            False
            (Shard_generation_blob index' shard' new_generation)
            content
            (shard_store shared)"
    and fresh: "new_generation \<notin> chosen_uuids shared"
    and store': "shard_store shared' = repository_store'"
    unfolding write_clone_generation_blob_def by auto
  show ?thesis
  proof (cases "Shard_generation_blob index shard uuid
                = Shard_generation_blob index' shard' new_generation")
    case True
    then show ?thesis using fresh by simp
  next
    case False
    from write_blob_frame[OF written False] store' assms(2)
    show ?thesis by simp
  qed
next
  fix snapshot index' shard' new
  assume "report_shard_result snapshot index' shard' new records shared records' shared'"
  with assms(2) show ?thesis unfolding report_shard_result_def by auto
next
  fix snapshot index' shard'
  assume "fail_shard_snapshot snapshot index' shard' records shared records' shared'"
  then show ?thesis unfolding fail_shard_snapshot_def
  proof (elim disjE)
    assume "fail_write_clone_snapshot_blob snapshot index' shard' records shared records' shared'"
    then obtain history files repository_store' where
      written: "(Write_failed, repository_store') \<in> write_blob
                                                        False
                                                        (Shard_snapshot_blob index' shard' snapshot)
                                                        (Shard_snapshot_content files)
                                                        (shard_store shared)"
      and "shared' = answer_shard_status
                         snapshot
                         index'
                         shard'
                         (shared\<lparr>
                           shard_store    := repository_store',
                           overwrote_blob := (overwrote_blob shared
                                              \<or> shard_store shared (Shard_snapshot_blob
                                                                        index'
                                                                        shard'
                                                                        snapshot) \<noteq> None)
                         \<rparr>)"
      unfolding fail_write_clone_snapshot_blob_def by blast
    then have store': "shard_store shared' = repository_store'" by (simp add: answer_shard_status_def)
    from failed_write_frame[OF written] store' assms(2)
    show ?thesis by (auto split: if_splits)
  next
    assume "fail_write_clone_generation_blob snapshot index' shard' records shared records' shared'"
    then obtain history files new_generation repository_store' where
      written: "(Write_failed, repository_store') \<in> write_blob
                                                        False
                                                        (Shard_generation_blob
                                                             index'
                                                             shard'
                                                             new_generation)
                                                        (Shard_generation_content (with_added_snapshot
                                                                                       history
                                                                                       (snapshot_name_of snapshot)
                                                                                       files))
                                                        (shard_store shared)"
      and fresh: "new_generation \<notin> chosen_uuids shared"
      and shared': "shared' = answer_shard_status
                                  snapshot
                                  index'
                                  shard'
                                  (shared\<lparr>
                                    shard_store    := repository_store',
                                    chosen_uuids   := insert new_generation (chosen_uuids shared),
                                    overwrote_blob := (overwrote_blob shared
                                                       \<or> shard_store shared (Shard_generation_blob
                                                                                 index'
                                                                                 shard'
                                                                                 new_generation) \<noteq> None)
                                  \<rparr>)"
      unfolding fail_write_clone_generation_blob_def by blast
    from shared' have store': "shard_store shared' = repository_store'" by (simp add: answer_shard_status_def)
    show ?thesis
    proof (cases "Shard_generation_blob index shard uuid
                  = Shard_generation_blob index' shard' new_generation")
      case True
      then show ?thesis using fresh by simp
    next
      case False
      from failed_write_frame[OF written] store' assms(2) False
      show ?thesis by (auto split: if_splits)
    qed
  next
    assume "fail_read_history snapshot index' shard' records shared records' shared'"
    with assms(2) show ?thesis unfolding fail_read_history_def answer_shard_status_def by auto
  next
    assume "fail_write_generation snapshot index' shard' records shared records' shared'"
    then obtain history new_generation reused new_files repository_store' where
      written: "(Write_failed, repository_store') \<in> write_blob
                                                        False
                                                        (Shard_generation_blob
                                                             index'
                                                             shard'
                                                             new_generation)
                                                        (Shard_generation_content (with_added_snapshot
                                                                                       history
                                                                                       (snapshot_name_of snapshot)
                                                                                       (reused \<union> new_files)))
                                                        (shard_store shared)"
      and fresh: "new_generation \<notin> chosen_uuids shared"
      and shared': "shared' = answer_shard_status
                                  snapshot
                                  index'
                                  shard'
                                  (shared\<lparr>
                                    shard_store    := repository_store',
                                    chosen_uuids   := chosen_uuids shared \<union> insert new_generation (data_file_uuid ` new_files),
                                    overwrote_blob := (overwrote_blob shared
                                                       \<or> shard_store shared (Shard_generation_blob
                                                                                 index'
                                                                                 shard'
                                                                                 new_generation) \<noteq> None)
                                  \<rparr>)"
      unfolding fail_write_generation_def by blast
    from shared' have store': "shard_store shared' = repository_store'" by (simp add: answer_shard_status_def)
    show ?thesis
    proof (cases "Shard_generation_blob index shard uuid
                  = Shard_generation_blob index' shard' new_generation")
      case True
      then show ?thesis using fresh by simp
    next
      case False
      from failed_write_frame[OF written] store' assms(2) False
      show ?thesis by (auto split: if_splits)
    qed
  next
    assume "fail_upload_data snapshot index' shard' records shared records' shared'"
    then obtain new_generation files outstanding history file_uuid repository_store' where
      written: "(Write_failed, repository_store') \<in> write_blob
                                                        False
                                                        (Data_blob index' shard' file_uuid)
                                                        Data_content
                                                        (shard_store shared)"
      and "shared' = answer_shard_status
                         snapshot
                         index'
                         shard'
                         (shared\<lparr>
                           shard_store    := repository_store',
                           overwrote_blob := (overwrote_blob shared
                                              \<or> shard_store shared (Data_blob
                                                                        index'
                                                                        shard'
                                                                        file_uuid) \<noteq> None)
                         \<rparr>)"
      unfolding fail_upload_data_def by blast
    then have store': "shard_store shared' = repository_store'" by (simp add: answer_shard_status_def)
    from failed_write_frame[OF written] store' assms(2)
    show ?thesis by (auto split: if_splits)
  next
    assume "fail_write_shard_level_snapshot_blob
                snapshot
                index'
                shard'
                records
                shared
                records'
                shared'"
    then obtain new_generation files history repository_store' where
      written: "(Write_failed, repository_store') \<in> write_blob
                                                        False
                                                        (Shard_snapshot_blob index' shard' snapshot)
                                                        (Shard_snapshot_content files)
                                                        (shard_store shared)"
      and "shared' = answer_shard_status
                         snapshot
                         index'
                         shard'
                         (shared\<lparr>
                           shard_store    := repository_store',
                           overwrote_blob := (overwrote_blob shared
                                              \<or> shard_store shared (Shard_snapshot_blob
                                                                        index'
                                                                        shard'
                                                                        snapshot) \<noteq> None)
                         \<rparr>)"
      unfolding fail_write_shard_level_snapshot_blob_def by blast
    then have store': "shard_store shared' = repository_store'" by (simp add: answer_shard_status_def)
    from failed_write_frame[OF written] store' assms(2)
    show ?thesis by (auto split: if_splits)
  next
    assume "abandon_shard_snapshot snapshot index' shard' records shared records' shared'"
    with assms(2) show ?thesis unfolding abandon_shard_snapshot_def answer_shard_status_def by auto
  qed
qed

text \<open>
  The root protocol only creates a root blob, absent before (the write is create-if-absent).
\<close>

lemma root_step_store:
  assumes "root_protocol_step local shared event local' shared'"
  shows "root_store shared' = root_store shared
         \<or> (\<exists>root_generation content.
               root_store shared (Index_generation_blob root_generation) = None
               \<and> root_store shared'
                   = (root_store shared)(Index_generation_blob root_generation \<mapsto> content))"
  using assms unfolding root_protocol_step_def
proof (elim disjE conjE exE)
  assume "root_set_pending_generation local shared local' shared'"
  then show ?thesis by (auto simp: root_set_pending_generation_def)
next
  assume "root_ensure_safe_generation_exists local shared local' shared'"
  then show ?thesis
    by (auto simp: root_ensure_safe_generation_exists_def blob_exists_store split: if_splits)
next
  assume "root_mark_repo_corrupted local shared local' shared'"
  then show ?thesis by (auto simp: root_mark_repo_corrupted_def)
next
  assume "root_write_index_blob local shared local' shared'"
  then obtain repository_data expected new response repository_store' where
    written: "(response, repository_store') \<in>
        write_blob_atomic
            True
            (Index_generation_blob new)
            (Repository_data_blob repository_data)
            (root_store shared)"
    and shared': "shared' = shared\<lparr>root_store := repository_store'\<rparr>"
    and not_failed: "response \<noteq> Write_failed"
    by (auto simp: root_write_index_blob_def)
  show ?thesis
  proof (cases "root_store shared (Index_generation_blob new)")
    case None
    from write_blob_atomic_create_if_absent_absent[OF written None not_failed] shared' None
    show ?thesis by auto
  next
    case (Some existing)
    from write_blob_atomic_create_if_absent_exists[OF written Some] shared'
    show ?thesis by auto
  qed
next
  fix repository_data expected
  assume "root_start_write_index_gen repository_data expected local shared local' shared'"
  then show ?thesis by (auto simp: root_start_write_index_gen_def)
next
  fix new
  assume "root_set_safe_generation new local shared local' shared'"
  then show ?thesis by (auto simp: root_set_safe_generation_def)
qed

lemma root_step_store_all:
  assumes "root_protocol_step local shared event local' shared'
           \<or> root_fault_alone_step local shared local' shared'
           \<or> root_adopt_step local shared local' shared'"
  shows "root_store shared' = root_store shared
         \<or> (\<exists>root_generation content.
               root_store shared (Index_generation_blob root_generation) = None
               \<and> root_store shared'
                   = (root_store shared)(Index_generation_blob root_generation \<mapsto> content))"
  using assms
proof (elim disjE)
  assume "root_protocol_step local shared event local' shared'"
  from root_step_store[OF this] show ?thesis .
next
  assume "root_fault_alone_step local shared local' shared'"
  from root_fault_alone_step_store[OF this] show ?thesis .
next
  assume "root_adopt_step local shared local' shared'"
  from root_adopt_step_store[OF this] show ?thesis by simp
qed

text \<open>
  The delete creates a shard generation blob of a UUID that it has just chosen, which no blob and no
  record of the shard snapshotter had used.
\<close>

lemma delete_step_fresh:
  assumes "delete_step local shared event local' shared'"
  shows "delete_store shared' = delete_store shared
         \<or> (\<exists>index shard uuid content.
               uuid \<notin> chosen_uuids shared
               \<and> uuid \<in> chosen_uuids shared'
               \<and> delete_store shared'
                   = (delete_store shared)(Shard_generation_blob index shard uuid \<mapsto> content)
               \<and> content_fits (Shard_generation_blob index shard uuid) content)"
  using assms unfolding delete_step_def
proof (elim disjE conjE exE)
  assume "delete_list_root_blobs local shared local' shared'"
  then show ?thesis by (auto simp: delete_list_root_blobs_def list_blobs_by_prefix_store)
next
  assume "delete_read_old_data local shared local' shared'"
  then show ?thesis by (auto simp: delete_read_old_data_def read_blob_store split: if_splits)
next
  assume "delete_list_index_containers local shared local' shared'"
  then show ?thesis
    by (auto simp: delete_list_index_containers_def list_blobs_by_prefix_store)
next
  fix key
  assume "delete_list_shard key local shared local' shared'"
  then show ?thesis by (auto simp: delete_list_shard_def list_blobs_by_prefix_store)
next
  fix key
  assume "delete_read_shard_generation key local shared local' shared'"
  then obtain run rewrite_map names entries repository_store' where
    position: "local = Some (Rewrite_shards run rewrite_map)"
    and listed: "rewrite_map key = Some (Shard_listed names)"
    and read: "case shard_generations (run_old run) (fst key) (snd key) of
            Some New_shard_generation \<Rightarrow> entries_empty entries
            \<and> repository_store' = delete_store shared
          | Some (Shard_generation uuid) \<Rightarrow>
              (Blob_content (Shard_generation_content entries), repository_store') \<in>
                read_blob (Shard_generation_blob (fst key) (snd key) uuid) (delete_store shared)
          | None \<Rightarrow> False"
    and shared': "shared' = shared\<lparr>delete_store := repository_store'\<rparr>"
    by (auto simp: delete_read_shard_generation_def)
  have "repository_store' = delete_store shared"
    using read read_blob_store by (auto split: option.splits shard_generation.splits)
  with shared' show ?thesis by simp
next
  fix key
  assume "delete_write_shard_generation key local shared local' shared'"
  then obtain run rewrite_map names entries new_uuid response repository_store' where
    position: "local = Some (Rewrite_shards run rewrite_map)"
    and read: "rewrite_map key = Some (Shard_read names entries)"
    and fresh: "new_uuid \<notin> chosen_uuids shared"
    and written: "(Write_succeeded, repository_store') \<in>
        write_blob
            False
            (Shard_generation_blob (fst key) (snd key) new_uuid)
            (Shard_generation_content
               (retain_entries (surviving_names (run_old run) (run_targets run) (fst key)) entries))
            (delete_store shared)"
    and shared': "shared' = shared\<lparr>
      delete_store   := repository_store',
      chosen_uuids   := insert new_uuid (chosen_uuids shared),
      overwrote_blob := (overwrote_blob shared
                         \<or> delete_store shared (Shard_generation_blob (fst key) (snd key) new_uuid) \<noteq> None)
    \<rparr>"
    by (auto simp: delete_write_shard_generation_def)
  from write_blob_overwrite[OF written] shared' fresh
  show ?thesis
    by (intro disjI2 exI[of _ "fst key"] exI[of _ "snd key"] exI[of _ new_uuid]
        exI[of _ "Shard_generation_content
                    (retain_entries (surviving_names (run_old run) (run_targets run) (fst key)) entries)"]
        conjI; simp add: content_fits_def)
next
  fix targets expected
  assume "delete_start targets expected local shared local' shared'"
  then show ?thesis by (auto simp: delete_start_def)
next
  fix new_data expected
  assume "delete_send_write_index_gen new_data expected local shared local' shared'"
  then show ?thesis by (auto simp: delete_send_write_index_gen_def)
next
  fix new_generation preserved
  assume "delete_receive_published new_generation preserved local shared local' shared'"
  then show ?thesis by (auto simp: delete_receive_published_def)
next
  fix new_generation shard_gens
  assume "delete_report_done new_generation shard_gens local shared local' shared'"
  then show ?thesis by (auto simp: delete_report_done_def)
next
  fix blobs containers
  assume "delete_emit_removal_list blobs containers local shared local' shared'"
  then show ?thesis by (auto simp: delete_emit_removal_list_def)
qed

text \<open>
  The failed write of a shard generation blob leaves the store alone or adds the blob under the
  UUID it has just chosen.
\<close>

lemma delete_write_failed_fresh:
  assumes "delete_guarantee local shared"
    and "delete_write_shard_generation_failed key local shared local' shared'"
  shows "delete_store shared' = delete_store shared
         \<or> (\<exists>index shard uuid content.
               delete_store shared (Shard_generation_blob index shard uuid) = None
               \<and> uuid \<notin> chosen_uuids shared
               \<and> uuid \<in> chosen_uuids shared'
               \<and> delete_store shared'
                   = (delete_store shared)(Shard_generation_blob index shard uuid \<mapsto> content)
               \<and> content_fits (Shard_generation_blob index shard uuid) content)"
    and "chosen_uuids shared \<subseteq> chosen_uuids shared'"
proof -
  from assms(2) obtain run rewrite_map names entries new_uuid repository_store' where
    position: "local = Some (Rewrite_shards run rewrite_map)"
    and read: "rewrite_map key = Some (Shard_read names entries)"
    and fresh: "new_uuid \<notin> chosen_uuids shared"
    and written: "(Write_failed, repository_store') \<in>
        write_blob
            False
            (Shard_generation_blob (fst key) (snd key) new_uuid)
            (Shard_generation_content
               (retain_entries (surviving_names (run_old run) (run_targets run) (fst key)) entries))
            (delete_store shared)"
    and shared': "shared' = shared\<lparr>
      delete_store   := repository_store',
      chosen_uuids   := insert new_uuid (chosen_uuids shared),
      overwrote_blob := (overwrote_blob shared
                         \<or> delete_store shared (Shard_generation_blob (fst key) (snd key) new_uuid) \<noteq> None)
    \<rparr>"
    by (auto simp: delete_write_shard_generation_failed_def)
  from assms(1) have used: "delete_uuid_blobs_used shared" by (simp add: delete_guarantee_def)
  have absent: "delete_store shared (Shard_generation_blob (fst key) (snd key) new_uuid) = None"
  proof (rule ccontr)
    assume present: "delete_store shared (Shard_generation_blob (fst key) (snd key) new_uuid) \<noteq> None"
    have "blob_uuid (Shard_generation_blob (fst key) (snd key) new_uuid) = Some new_uuid" by simp
    with present used have "new_uuid \<in> chosen_uuids shared"
      unfolding delete_uuid_blobs_used_def by blast
    with fresh show False by blast
  qed
  have effect: "repository_store' = delete_store shared
                \<or> repository_store' = (delete_store shared)(Shard_generation_blob
                                                                (fst key)
                                                                (snd key)
                                                                new_uuid
                    \<mapsto> Shard_generation_content
                          (retain_entries (surviving_names (run_old run) (run_targets run) (fst key)) entries))
                \<or> repository_store' = (delete_store shared)(Shard_generation_blob
                                                                (fst key)
                                                                (snd key)
                                                                new_uuid \<mapsto> Partial_blob_content)"
    using write_blob_store_cases[OF written] absent by (auto simp: write_blob_effect_def)
  show "delete_store shared' = delete_store shared
        \<or> (\<exists>index shard uuid content.
              delete_store shared (Shard_generation_blob index shard uuid) = None
              \<and> uuid \<notin> chosen_uuids shared
              \<and> uuid \<in> chosen_uuids shared'
              \<and> delete_store shared'
                  = (delete_store shared)(Shard_generation_blob index shard uuid \<mapsto> content)
              \<and> content_fits (Shard_generation_blob index shard uuid) content)"
  proof (rule disjE[OF effect])
    assume "repository_store' = delete_store shared"
    then show ?thesis using shared' by simp
  next
    assume "repository_store' = (delete_store shared)(Shard_generation_blob
                                                          (fst key)
                                                          (snd key)
                                                          new_uuid
          \<mapsto> Shard_generation_content
                (retain_entries (surviving_names (run_old run) (run_targets run) (fst key)) entries))
            \<or> repository_store' = (delete_store shared)(Shard_generation_blob
                                                            (fst key)
                                                            (snd key)
                                                            new_uuid
                                                         \<mapsto> Partial_blob_content)"
    then show ?thesis
    proof (elim disjE)
      assume store: "repository_store' = (delete_store shared)(Shard_generation_blob
                                                                   (fst key)
                                                                   (snd key)
                                                                   new_uuid
          \<mapsto> Shard_generation_content
                (retain_entries (surviving_names (run_old run) (run_targets run) (fst key)) entries))"
      show ?thesis
        by (rule disjI2, rule exI[of _ "fst key"], rule exI[of _ "snd key"], rule exI[of _ new_uuid],
            rule exI[of _ "Shard_generation_content
                  (retain_entries (surviving_names (run_old run) (run_targets run) (fst key)) entries)"])
           (use absent fresh store shared' in \<open>simp add: content_fits_def\<close>)
    next
      assume store: "repository_store' = (delete_store shared)(Shard_generation_blob
                                                                   (fst key)
                                                                   (snd key)
                                                                   new_uuid
                                                       \<mapsto> Partial_blob_content)"
      show ?thesis
        by (rule disjI2, rule exI[of _ "fst key"], rule exI[of _ "snd key"], rule exI[of _ new_uuid],
            rule exI[of _ Partial_blob_content])
           (use absent fresh store shared' in \<open>simp add: content_fits_def\<close>)
    qed
  qed
  show "chosen_uuids shared \<subseteq> chosen_uuids shared'" using shared' by auto
qed

lemma delete_fault_step_chosen:
  assumes "delete_guarantee local shared" and "delete_fault_step local shared event local' shared'"
  shows "chosen_uuids shared \<subseteq> chosen_uuids shared'"
  using assms(2) unfolding delete_fault_step_def
proof (elim disjE conjE exE)
  assume "delete_step local shared event local' shared'"
  then show ?thesis by (rule delete_step_chosen)
next
  fix key
  assume "delete_write_shard_generation_failed key local shared local' shared'"
  then show ?thesis using delete_write_failed_fresh(2)[OF assms(1)] by blast
next
  assume "delete_receive_publish_failed local shared local' shared'"
  then show ?thesis by (auto simp: delete_receive_publish_failed_def)
qed

lemma delete_fault_step_fresh:
  assumes "delete_guarantee local shared" and "delete_fault_step local shared event local' shared'"
  shows "delete_store shared' = delete_store shared
         \<or> (\<exists>index shard uuid content.
               delete_store shared (Shard_generation_blob index shard uuid) = None
               \<and> uuid \<notin> chosen_uuids shared
               \<and> uuid \<in> chosen_uuids shared'
               \<and> delete_store shared'
                   = (delete_store shared)(Shard_generation_blob index shard uuid \<mapsto> content)
               \<and> content_fits (Shard_generation_blob index shard uuid) content)"
  using assms(2) unfolding delete_fault_step_def
proof (elim disjE conjE exE)
  assume step: "delete_step local shared event local' shared'"
  from delete_step_fresh[OF step] show ?thesis
  proof
    assume "delete_store shared' = delete_store shared"
    then show ?thesis by simp
  next
    assume "\<exists>index shard uuid content.
      uuid \<notin> chosen_uuids shared
      \<and> uuid \<in> chosen_uuids shared'
      \<and> delete_store shared' = (delete_store shared)(Shard_generation_blob index shard uuid \<mapsto> content)
      \<and> content_fits (Shard_generation_blob index shard uuid) content"
    then obtain index shard uuid content where
      c: "uuid \<notin> chosen_uuids shared" "uuid \<in> chosen_uuids shared'"
      "delete_store shared' = (delete_store shared)(Shard_generation_blob index shard uuid \<mapsto> content)"
      "content_fits (Shard_generation_blob index shard uuid) content" by blast
    from assms(1) have used: "delete_uuid_blobs_used shared" by (simp add: delete_guarantee_def)
    have "delete_store shared (Shard_generation_blob index shard uuid) = None"
    proof (rule ccontr)
      assume "delete_store shared (Shard_generation_blob index shard uuid) \<noteq> None"
      moreover have "blob_uuid (Shard_generation_blob index shard uuid) = Some uuid" by simp
      ultimately have "uuid \<in> chosen_uuids shared" using used
        unfolding delete_uuid_blobs_used_def by blast
      with c(1) show False by blast
    qed
    with c show ?thesis by blast
  qed
next
  fix key
  assume "delete_write_shard_generation_failed key local shared local' shared'"
  then show ?thesis using delete_write_failed_fresh(1)[OF assms(1)] by blast
next
  assume "delete_receive_publish_failed local shared local' shared'"
  then show ?thesis by (auto simp: delete_receive_publish_failed_def)
qed

lemma delete_fault_step_store:
  assumes "delete_guarantee local shared" and "delete_fault_step local shared event local' shared'"
  shows "store_extends (delete_store shared) (delete_store shared')"
    and "\<And>blob_name. delete_store shared' blob_name \<noteq> delete_store shared blob_name
            \<Longrightarrow> \<exists>index shard uuid. blob_name = Shard_generation_blob index shard uuid"
  using delete_fault_step_fresh[OF assms]
  by (auto intro: store_extends_refl store_extends_write split: if_splits)

text \<open>
  The removal tails remove a set of blobs in a step (one blob, or the part of a failed bulk delete
  that took effect), blobs of a record that are not protected. Every other step of the tails leaves
  the store alone.
\<close>

lemma removal_step_store:
  assumes "system_removal.removal_guarantee local shared"
    and "system_removal.removal_step local shared event local' shared'"
  shows "removal_store shared' = removal_store shared
         \<or> (\<exists>removed. removal_store shared' = delete_blobs_effect removed (removal_store shared)
                      \<and> removed \<inter> system_protected shared = {})"
  using system_removal.removal_step_shared_cases[OF assms]
  by auto

end
