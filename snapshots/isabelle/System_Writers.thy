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
    \<and> (\<exists>event shared_after results.
         shard_snapshotter_step
             (system_shard sys)
             (shard_view (system_common sys))
             event
             (system_shard sys')
             shared_after
         \<and> system_common sys' = (shard_inject shared_after (system_common sys))\<lparr>system_results := results\<rparr>)"

definition root_writes :: "component set \<Rightarrow> system \<Rightarrow> system \<Rightarrow> bool"
  where "root_writes participants sys sys' \<longleftrightarrow>
    Root_component \<in> participants
    \<and> (\<exists>event shared_after.
         root_protocol_step
             (system_root sys)
             (root_view (system_common sys))
             event
             (system_root sys')
             shared_after
         \<and> system_common sys' = root_inject shared_after (system_common sys))"

definition finalize_writes :: "component set \<Rightarrow> system \<Rightarrow> system \<Rightarrow> bool"
  where "finalize_writes participants sys sys' \<longleftrightarrow>
    Finalize_component \<in> participants
    \<and> (\<exists>event shared_after.
         finalizer_step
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
         delete_step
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

definition marker_published :: "system \<Rightarrow> system \<Rightarrow> bool"
  where "marker_published sys sys' \<longleftrightarrow>
    (\<exists>entry index shard previous.
       entry \<in> set (entries (system_sip sys))
       \<and> shards entry (index, shard) = Some (Snapshots_In_Progress.Shard_init previous)
       \<and> system_common sys' = (system_common sys)\<lparr>system_markers :=
             insert (Init_marker (snapshot entry) index shard previous)
               (system_markers (system_common sys))\<rparr>)"

lemma system_step_writer:
  assumes "system_step participants sys sys'"
  shows "system_common sys' = system_common sys
         \<or> marker_published sys sys'
         \<or> shard_writes participants sys sys'
         \<or> root_writes participants sys sys'
         \<or> finalize_writes participants sys sys'
         \<or> delete_writes participants sys sys'
         \<or> removal_writes participants sys sys'
         \<or> restore_writes participants sys sys'"
  using assms
proof (cases rule: system_step.cases)
  case (sip_alone event sip_after)
  then show ?thesis by simp
next
  case (publish_markers marker_entry marker_index marker_shard marker_previous)
  then show ?thesis by (auto simp: marker_published_def)
next
  case (shard_alone shard_after shared_after)
  then have "shard_writes participants sys sys'"
    by (auto simp: shard_writes_def shard_inject_def intro!: exI[of _ None] exI[of _ shared_after]
        exI[of _ "system_results (system_common sys)"])
  then show ?thesis by simp
next
  case (root_alone root_after shared_after)
  then have "root_writes participants sys sys'"
    by (auto simp: root_writes_def intro!: exI[of _ None] exI[of _ shared_after])
  then show ?thesis by simp
next
  case (finalize_alone finalize_after shared_after)
  then have "finalize_writes participants sys sys'"
    by (auto simp: finalize_writes_def intro!: exI[of _ None] exI[of _ shared_after])
  then show ?thesis by simp
next
  case (delete_alone delete_after shared_after)
  then have "delete_writes participants sys sys'"
    by (auto simp: delete_writes_def intro!: exI[of _ None] exI[of _ shared_after])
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
    by (auto simp: shard_writes_def intro!: exI[of _ "Some result"] exI[of _ shared_after]
        exI[of _ "record_shard_result result (system_results (system_common sys))"])
  then show ?thesis by simp
next
  case (finalize_request request sip_after finalize_after)
  then show ?thesis by simp
next
  case (root_request_finalize request finalize_after root_after)
  then show ?thesis by simp
next
  case (root_publish_finalize result root_after shared_after finalize_after)
  then have "root_writes participants sys sys'"
    by (auto simp: root_writes_def intro!: exI[of _ "Some (Root_answered result)"] exI[of _ shared_after])
  then show ?thesis by simp
next
  case (finalize_report response finalize_after sip_after)
  then show ?thesis by simp
next
  case (delete_request request sip_after delete_after)
  then show ?thesis by simp
next
  case (root_request_delete request delete_after root_after)
  then show ?thesis by simp
next
  case (root_publish_delete result root_after shared_after delete_after)
  then have "root_writes participants sys sys'"
    by (auto simp: root_writes_def intro!: exI[of _ "Some (Root_answered result)"] exI[of _ shared_after])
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
  case (restore_marker marker restore_after sip_after)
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
    report_shard_result_def
  by auto

lemma finalizer_step_chosen:
  assumes "finalizer_step local shared event local' shared'"
  shows "chosen_uuids shared \<subseteq> chosen_uuids shared'"
  using assms
  unfolding finalizer_step_def finalize_read_existing_data_def finalize_write_metadata_blob_def
    finalize_start_def finalize_send_write_index_gen_def finalize_receive_published_def
    finalize_report_done_def finalize_emit_cleanup_list_def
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
    case (Upload_data snapshot index shard new files outstanding)
    with assms(3,4) have "uuid = new" by auto
    with chosen Upload_data show ?thesis by auto
  next
    case (Report_result snapshot index shard new)
    with assms(3,4) have "uuid = new" by auto
    with chosen Report_result show ?thesis by auto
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
        write_blob
            True
            (Index_generation_blob new)
            (Repository_data_blob repository_data)
            (root_store shared)"
    and shared': "shared' = shared\<lparr>root_store := repository_store'\<rparr>"
    by (auto simp: root_write_index_blob_def)
  show ?thesis
  proof (cases "root_store shared (Index_generation_blob new)")
    case None
    from write_blob_create_if_absent_missing[OF written None] shared' None
    show ?thesis by auto
  next
    case (Some existing)
    from write_blob_create_if_absent_exists[OF written Some] shared'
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
                   = (delete_store shared)(Shard_generation_blob index shard uuid \<mapsto> content))"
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
    and written: "(response, repository_store') \<in>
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
  show ?thesis by auto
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
  The removal tails remove at most one blob in a step, a blob of a record that is not protected.
  Every other step of the tails leaves the store alone.
\<close>

lemma removal_step_store:
  assumes "system_removal.removal_guarantee local shared"
    and "system_removal.removal_step local shared event local' shared'"
  shows "removal_store shared' = removal_store shared
         \<or> (\<exists>removed. removal_store shared' = (removal_store shared)(removed := None)
                      \<and> removed \<notin> system_protected shared)"
  using assms(2)
proof (cases rule: system_removal.removal_step_cases)
  case (create blobs containers)
  then show ?thesis by (auto simp: system_removal.removal_create_record_def)
next
  case (remove key removed)
  from remove(2) obtain entry
    where has_entry: "removal_records local key = Some entry"
    and member: "removed \<in> removal_blobs_left entry"
    and "shared' = shared\<lparr>removal_store := (removal_store shared)(removed := None)\<rparr>"
    by (rule system_removal.removal_remove_blob_effect)
  with assms(1) member have "removed \<notin> system_protected shared"
    by (auto simp: system_removal.removal_guarantee_def system_removal.removal_unprotected_def)
  with \<open>shared' = _\<close> show ?thesis by auto
next
  case (list_container key container)
  then show ?thesis
    by (auto simp: system_removal.removal_list_container_def dest: list_blobs_by_prefix_store)
next
  case (finish key)
  then show ?thesis by (auto simp: system_removal.removal_finish_record_def)
qed

subsection \<open>The store, the used UUIDs and the overwrite flag in a system step\<close>

text \<open>
  The facts about the shared part that the obligations are built from, for any step from a state in
  which every guarantee holds.

  \<^item> A blob present before is present with the same content after, or it was removed by the tails,
    and then it was not protected.
  \<^item> A blob that is new after the step was written by a writer that may write it: the shard
    snapshotter in a shard container, the finalizer a metadata blob, the root protocol a root blob,
    the delete a shard generation blob whose UUID it had not used.
  \<^item> The used UUIDs only grow, no step sets the overwrite flag, and a blob named by a UUID has a used
    UUID.
\<close>

definition new_blob_written :: "component set \<Rightarrow> system_shared \<Rightarrow> system_shared \<Rightarrow> blob_name \<Rightarrow> bool"
  where "new_blob_written participants shared shared' blob_name \<longleftrightarrow>
    (Shard_component \<in> participants \<and> blob_shard blob_name \<noteq> None)
    \<or> (Finalize_component \<in> participants \<and> is_metadata_blob blob_name)
    \<or> (Root_component \<in> participants
       \<and> (\<exists>root_generation. blob_name = Index_generation_blob root_generation))
    \<or> (Delete_component \<in> participants
       \<and> (\<exists>index shard uuid. blob_name = Shard_generation_blob index shard uuid
                             \<and> uuid \<notin> chosen_uuids shared
                             \<and> uuid \<in> chosen_uuids shared'))"

lemma uuids_used_after:
  assumes "\<And>blob_name uuid. store blob_name \<noteq> None \<Longrightarrow> blob_uuid blob_name = Some uuid
             \<Longrightarrow> uuid \<in> chosen"
    and "chosen \<subseteq> chosen'"
    and "\<And>blob_name. store blob_name \<noteq> None \<Longrightarrow> store' blob_name \<noteq> None
             \<Longrightarrow> store' blob_name = store blob_name"
    and "\<And>blob_name uuid. store blob_name = None \<Longrightarrow> store' blob_name \<noteq> None
             \<Longrightarrow> blob_uuid blob_name = Some uuid \<Longrightarrow> uuid \<in> chosen'"
  shows "\<And>blob_name uuid. store' blob_name \<noteq> None \<Longrightarrow> blob_uuid blob_name = Some uuid
           \<Longrightarrow> uuid \<in> chosen'"
proof -
  fix blob_name uuid
  assume present: "store' blob_name \<noteq> None" and named: "blob_uuid blob_name = Some uuid"
  show "uuid \<in> chosen'"
  proof (cases "store blob_name = None")
    case True
    from assms(4)[OF True present named] show ?thesis .
  next
    case False
    from assms(3)[OF False present] present have "store blob_name \<noteq> None" by simp
    from assms(1)[OF False named] assms(2) show ?thesis by blast
  qed
qed

lemma system_guarantee_uuids_used:
  assumes "system_guarantee sys"
  shows "\<And>blob_name uuid. system_store (system_common sys) blob_name \<noteq> None
           \<Longrightarrow> blob_uuid blob_name = Some uuid \<Longrightarrow> uuid \<in> chosen_uuids (system_common sys)"
  using assms
  by (auto simp: system_guarantee_def finalizer_guarantee_def finalize_uuid_blobs_used_def
      finalize_view_def)

lemma system_guarantee_no_overwrite: "system_guarantee sys \<Longrightarrow> \<not> overwrote_blob (system_common sys)"
  by (auto simp: system_guarantee_def delete_guarantee_def shard_guarantee_def shard_view_def)

lemma system_step_store:
  assumes "system_guarantee sys" and "system_step participants sys sys'"
  shows "\<forall>blob_name. system_store (system_common sys) blob_name \<noteq> None
           \<longrightarrow> system_store (system_common sys') blob_name = system_store (system_common sys) blob_name
             \<or> (system_store (system_common sys') blob_name = None
                \<and> Removal_component \<in> participants
                \<and> blob_name \<notin> system_protected (removal_shared_of sys))"
    and "\<forall>blob_name. system_store (system_common sys) blob_name = None
           \<longrightarrow> system_store (system_common sys') blob_name \<noteq> None
           \<longrightarrow> new_blob_written participants (system_common sys) (system_common sys') blob_name"
    and "chosen_uuids (system_common sys) \<subseteq> chosen_uuids (system_common sys')"
    and "\<not> overwrote_blob (system_common sys')"
    and "\<And>blob_name uuid. system_store (system_common sys') blob_name \<noteq> None
           \<Longrightarrow> blob_uuid blob_name = Some uuid \<Longrightarrow> uuid \<in> chosen_uuids (system_common sys')"
proof -
  note used_before = system_guarantee_uuids_used[OF assms(1)]
  note no_overwrite = system_guarantee_no_overwrite[OF assms(1)]
  from assms(1) have shard_g: "shard_guarantee (system_shard sys) (shard_view (system_common sys))"
    and finalize_g: "finalizer_guarantee (system_finalize sys) (finalize_view (system_common sys))"
    and delete_g: "delete_guarantee (system_delete sys) (delete_view (system_common sys))"
    and removal_g: "system_removal.removal_guarantee (system_removal sys) (removal_shared_of sys)"
    by (simp_all add: system_guarantee_def)
  have unchanged: "system_common sys' = system_common sys \<Longrightarrow>
    (\<forall>blob_name. system_store (system_common sys) blob_name \<noteq> None
           \<longrightarrow> system_store (system_common sys') blob_name = system_store (system_common sys) blob_name
             \<or> (system_store (system_common sys') blob_name = None
                \<and> Removal_component \<in> participants
                \<and> blob_name \<notin> system_protected (removal_shared_of sys)))
    \<and> (\<forall>blob_name. system_store (system_common sys) blob_name = None
           \<longrightarrow> system_store (system_common sys') blob_name \<noteq> None
           \<longrightarrow> new_blob_written participants (system_common sys) (system_common sys') blob_name)
    \<and> chosen_uuids (system_common sys) \<subseteq> chosen_uuids (system_common sys')
    \<and> \<not> overwrote_blob (system_common sys')
    \<and> (\<forall>blob_name uuid. system_store (system_common sys') blob_name \<noteq> None
           \<longrightarrow> blob_uuid blob_name = Some uuid \<longrightarrow> uuid \<in> chosen_uuids (system_common sys'))"
    using used_before no_overwrite by simp
  have result: "(\<forall>blob_name. system_store (system_common sys) blob_name \<noteq> None
           \<longrightarrow> system_store (system_common sys') blob_name = system_store (system_common sys) blob_name
             \<or> (system_store (system_common sys') blob_name = None
                \<and> Removal_component \<in> participants
                \<and> blob_name \<notin> system_protected (removal_shared_of sys)))
                \<and> (\<forall>blob_name. system_store (system_common sys) blob_name = None
                       \<longrightarrow> system_store (system_common sys') blob_name \<noteq> None
                       \<longrightarrow> new_blob_written
                             participants
                             (system_common sys)
                             (system_common sys')
                             blob_name)
                \<and> chosen_uuids (system_common sys) \<subseteq> chosen_uuids (system_common sys')
                \<and> \<not> overwrote_blob (system_common sys')
                \<and> (\<forall>blob_name uuid. system_store (system_common sys') blob_name \<noteq> None
                       \<longrightarrow> blob_uuid blob_name = Some uuid \<longrightarrow> uuid \<in> chosen_uuids (system_common sys'))"
    using system_step_writer[OF assms(2)]
  proof (elim disjE)
    assume "system_common sys' = system_common sys"
    then show ?thesis by (rule unchanged)
  next
    assume "marker_published sys sys'"
    then obtain markers where common: "system_common sys' = (system_common sys)\<lparr>system_markers := markers\<rparr>"
      by (auto simp: marker_published_def)
    have "system_store (system_common sys') = system_store (system_common sys)"
      "chosen_uuids (system_common sys') = chosen_uuids (system_common sys)"
      "overwrote_blob (system_common sys') = overwrote_blob (system_common sys)"
      using common by simp_all
    with used_before no_overwrite show ?thesis by simp
  next
    assume "shard_writes participants sys sys'"
    then obtain event shared_after results where in_participants: "Shard_component \<in> participants"
      and step: "shard_snapshotter_step
                     (system_shard sys)
                     (shard_view (system_common sys))
                     event
                     (system_shard sys')
                     shared_after"
      and common: "system_common sys' = (shard_inject shared_after (system_common sys))\<lparr>system_results := results\<rparr>"
      by (auto simp: shard_writes_def)
    have store': "system_store (system_common sys') = shard_store shared_after"
      and chosen': "chosen_uuids (system_common sys') = chosen_uuids shared_after"
      and over': "overwrote_blob (system_common sys') = overwrote_blob shared_after"
      using common by (simp_all add: shard_inject_def)
    have store: "system_store (system_common sys) = shard_store (shard_view (system_common sys))"
      and chosen: "chosen_uuids (system_common sys) = chosen_uuids (shard_view (system_common sys))"
      by (simp_all add: shard_view_def)
    note after = shard_step_guarantee[OF shard_g step]
    note extends = shard_step_store(1)[OF shard_g step]
    note kind = shard_step_store(2)[OF shard_g step]
    note mono = shard_step_chosen[OF step]
    have kept: "\<And>blob_name. system_store (system_common sys) blob_name \<noteq> None \<Longrightarrow>
        system_store (system_common sys') blob_name = system_store (system_common sys) blob_name"
      using extends by (auto simp: store_extends_def store store')
    have new: "\<And>blob_name. system_store (system_common sys) blob_name = None \<Longrightarrow>
        system_store (system_common sys') blob_name \<noteq> None \<Longrightarrow> blob_shard blob_name \<noteq> None"
      using kind by (auto simp: store store')
    from after have used_after: "shard_blobs_uuids_used shared_after"
      and over_after: "\<not> overwrote_blob shared_after" by (simp_all add: shard_guarantee_def)
    have "\<And>blob_name uuid. system_store (system_common sys) blob_name = None \<Longrightarrow>
        system_store (system_common sys') blob_name \<noteq> None \<Longrightarrow> blob_uuid blob_name = Some uuid
        \<Longrightarrow> uuid \<in> chosen_uuids (system_common sys')"
      using new used_after by (auto simp: shard_blobs_uuids_used_def store' chosen')
    from uuids_used_after[OF used_before _ kept this] mono chosen chosen'
    show ?thesis
      using kept new in_participants over_after over'
      by (auto simp: new_blob_written_def)
  next
    assume "root_writes participants sys sys'"
    then obtain event shared_after where in_participants: "Root_component \<in> participants"
      and step: "root_protocol_step
                     (system_root sys)
                     (root_view (system_common sys))
                     event
                     (system_root sys')
                     shared_after"
      and common: "system_common sys' = root_inject shared_after (system_common sys)"
      by (auto simp: root_writes_def)
    have store': "system_store (system_common sys') = root_store shared_after"
      and chosen': "chosen_uuids (system_common sys') = chosen_uuids (system_common sys)"
      and over': "overwrote_blob (system_common sys') = overwrote_blob (system_common sys)"
      using common by (simp_all add: root_inject_def)
    have store: "system_store (system_common sys) = root_store (root_view (system_common sys))"
      by (simp add: root_view_def)
    from root_step_store[OF step] store store'
    have shape: "system_store (system_common sys') = system_store (system_common sys)
                 \<or> (\<exists>root_generation content.
                       system_store (system_common sys) (Index_generation_blob root_generation) = None
                       \<and> system_store (system_common sys')
                           = (system_store (system_common sys))(Index_generation_blob root_generation \<mapsto> content))"
      by simp
    have kept: "\<And>blob_name. system_store (system_common sys) blob_name \<noteq> None \<Longrightarrow>
        system_store (system_common sys') blob_name = system_store (system_common sys) blob_name"
      using shape by auto
    have new: "\<And>blob_name. system_store (system_common sys) blob_name = None \<Longrightarrow>
        system_store (system_common sys') blob_name \<noteq> None \<Longrightarrow>
        \<exists>root_generation. blob_name = Index_generation_blob root_generation"
      using shape by (auto split: if_splits)
    have "\<And>blob_name uuid. system_store (system_common sys) blob_name = None \<Longrightarrow>
        system_store (system_common sys') blob_name \<noteq> None \<Longrightarrow> blob_uuid blob_name = Some uuid
        \<Longrightarrow> uuid \<in> chosen_uuids (system_common sys')"
    proof -
      fix blob_name uuid
      assume absent: "system_store (system_common sys) blob_name = None"
        and present: "system_store (system_common sys') blob_name \<noteq> None"
        and named: "blob_uuid blob_name = Some uuid"
      from new[OF absent present] named show "uuid \<in> chosen_uuids (system_common sys')" by auto
    qed
    from uuids_used_after[OF used_before _ kept this] chosen' over' no_overwrite
    show ?thesis
      using kept new in_participants by (auto simp: new_blob_written_def)
  next
    assume "finalize_writes participants sys sys'"
    then obtain event shared_after where in_participants: "Finalize_component \<in> participants"
      and step: "finalizer_step
                     (system_finalize sys)
                     (finalize_view (system_common sys))
                     event
                     (system_finalize sys')
                     shared_after"
      and common: "system_common sys' = finalize_inject shared_after (system_common sys)"
      by (auto simp: finalize_writes_def)
    have store': "system_store (system_common sys') = finalize_store shared_after"
      and chosen': "chosen_uuids (system_common sys') = chosen_uuids shared_after"
      and over': "overwrote_blob (system_common sys') = overwrote_blob shared_after"
      using common by (simp_all add: finalize_inject_def)
    have store: "system_store (system_common sys) = finalize_store (finalize_view (system_common sys))"
      and chosen: "chosen_uuids (system_common sys) = chosen_uuids (finalize_view (system_common sys))"
      by (simp_all add: finalize_view_def)
    note after = finalizer_step_guarantee[OF finalize_g step]
    note extends = finalizer_step_store(1)[OF finalize_g step]
    note kind = finalizer_step_store(2)[OF finalize_g step]
    note mono = finalizer_step_chosen[OF step]
    have kept: "\<And>blob_name. system_store (system_common sys) blob_name \<noteq> None \<Longrightarrow>
        system_store (system_common sys') blob_name = system_store (system_common sys) blob_name"
      using extends by (auto simp: store_extends_def store')
    have new: "\<And>blob_name. system_store (system_common sys) blob_name = None \<Longrightarrow>
        system_store (system_common sys') blob_name \<noteq> None \<Longrightarrow> is_metadata_blob blob_name"
    proof -
      fix blob_name
      assume absent: "system_store (system_common sys) blob_name = None"
        and present: "system_store (system_common sys') blob_name \<noteq> None"
      from absent present have "finalize_store shared_after blob_name
          \<noteq> finalize_store (finalize_view (system_common sys)) blob_name"
        by (simp add: store')
      then show "is_metadata_blob blob_name" by (rule kind)
    qed
    from after have used_after: "finalize_uuid_blobs_used shared_after"
      and over_after: "\<not> overwrote_blob shared_after" by (simp_all add: finalizer_guarantee_def)
    have "\<And>blob_name uuid. system_store (system_common sys) blob_name = None \<Longrightarrow>
        system_store (system_common sys') blob_name \<noteq> None \<Longrightarrow> blob_uuid blob_name = Some uuid
        \<Longrightarrow> uuid \<in> chosen_uuids (system_common sys')"
      using used_after by (auto simp: finalize_uuid_blobs_used_def store' chosen')
    from uuids_used_after[OF used_before _ kept this] mono chosen chosen'
    show ?thesis
      using kept new in_participants over_after over'
      by (auto simp: new_blob_written_def)
  next
    assume "delete_writes participants sys sys'"
    then obtain event shared_after where in_participants: "Delete_component \<in> participants"
      and step: "delete_step
                     (system_delete sys)
                     (delete_view (system_common sys))
                     event
                     (system_delete sys')
                     shared_after"
      and common: "system_common sys' = delete_inject shared_after (system_common sys)"
      by (auto simp: delete_writes_def)
    have store': "system_store (system_common sys') = delete_store shared_after"
      and chosen': "chosen_uuids (system_common sys') = chosen_uuids shared_after"
      and over': "overwrote_blob (system_common sys') = overwrote_blob shared_after"
      using common by (simp_all add: delete_inject_def)
    have store: "system_store (system_common sys) = delete_store (delete_view (system_common sys))"
      and chosen: "chosen_uuids (system_common sys) = chosen_uuids (delete_view (system_common sys))"
      by (simp_all add: delete_view_def)
    note after = delete_step_guarantee[OF delete_g step]
    note extends = delete_step_store(1)[OF delete_g step]
    note mono = delete_step_chosen[OF step]
    note fresh = delete_step_fresh[OF step]
    have kept: "\<And>blob_name. system_store (system_common sys) blob_name \<noteq> None \<Longrightarrow>
        system_store (system_common sys') blob_name = system_store (system_common sys) blob_name"
      using extends by (auto simp: store_extends_def store')
    have new: "\<And>blob_name. system_store (system_common sys) blob_name = None \<Longrightarrow>
        system_store (system_common sys') blob_name \<noteq> None \<Longrightarrow>
        \<exists>index shard uuid. blob_name = Shard_generation_blob index shard uuid
                           \<and> uuid \<notin> chosen_uuids (system_common sys)
                           \<and> uuid \<in> chosen_uuids (system_common sys')"
    proof -
      fix blob_name
      assume absent: "system_store (system_common sys) blob_name = None"
        and present: "system_store (system_common sys') blob_name \<noteq> None"
      from fresh show "\<exists>index shard uuid. blob_name = Shard_generation_blob index shard uuid
                                          \<and> uuid \<notin> chosen_uuids (system_common sys)
                                          \<and> uuid \<in> chosen_uuids (system_common sys')"
        using absent present store' chosen chosen' by (auto split: if_splits)
    qed
    from after have used_after: "delete_uuid_blobs_used shared_after"
      and over_after: "\<not> overwrote_blob shared_after" by (simp_all add: delete_guarantee_def)
    have "\<And>blob_name uuid. system_store (system_common sys) blob_name = None \<Longrightarrow>
        system_store (system_common sys') blob_name \<noteq> None \<Longrightarrow> blob_uuid blob_name = Some uuid
        \<Longrightarrow> uuid \<in> chosen_uuids (system_common sys')"
      using used_after by (auto simp: delete_uuid_blobs_used_def store' chosen')
    from uuids_used_after[OF used_before _ kept this] mono chosen chosen'
    show ?thesis
      using kept new in_participants over_after over'
      by (auto simp: new_blob_written_def)
  next
    assume "removal_writes participants sys sys'"
    then obtain event shared_after where in_participants: "Removal_component \<in> participants"
      and step: "system_removal.removal_step
                     (system_removal sys)
                     (removal_shared_of sys)
                     event
                     (system_removal sys')
                     shared_after"
      and common: "system_common sys' = removal_inject shared_after (system_common sys)"
      by (auto simp: removal_writes_def)
    have store': "system_store (system_common sys') = removal_store shared_after"
      and chosen': "chosen_uuids (system_common sys') = chosen_uuids (system_common sys)"
      and over': "overwrote_blob (system_common sys') = overwrote_blob (system_common sys)"
      using common by (simp_all add: removal_inject_def)
    have store: "system_store (system_common sys) = removal_store (removal_shared_of sys)"
      by (simp add: removal_shared_of_def)
    from removal_step_store[OF removal_g step] store store'
    have shape: "system_store (system_common sys') = system_store (system_common sys)
                 \<or> (\<exists>removed. system_store (system_common sys') = (system_store (system_common sys))(removed := None)
                              \<and> removed \<notin> system_protected (removal_shared_of sys))"
      by simp
    have "\<And>blob_name. system_store (system_common sys) blob_name \<noteq> None \<Longrightarrow>
        system_store (system_common sys') blob_name = system_store (system_common sys) blob_name
        \<or> (system_store (system_common sys') blob_name = None
           \<and> blob_name \<notin> system_protected (removal_shared_of sys))"
      using shape by (auto split: if_splits)
    moreover have "\<And>blob_name. system_store (system_common sys) blob_name = None \<Longrightarrow>
        system_store (system_common sys') blob_name = None"
      using shape by (auto split: if_splits)
    moreover have "\<And>blob_name uuid. system_store (system_common sys') blob_name \<noteq> None \<Longrightarrow>
        blob_uuid blob_name = Some uuid \<Longrightarrow> uuid \<in> chosen_uuids (system_common sys')"
    proof -
      fix blob_name uuid
      assume present: "system_store (system_common sys') blob_name \<noteq> None"
        and named: "blob_uuid blob_name = Some uuid"
      from present shape have "system_store (system_common sys) blob_name \<noteq> None"
        by (auto split: if_splits)
      from used_before[OF this named] chosen' show "uuid \<in> chosen_uuids (system_common sys')"
        by simp
    qed
    ultimately show ?thesis using chosen' over' no_overwrite in_participants by auto
  next
    assume "restore_writes participants sys sys'"
    then obtain event shared_after where step: "restore_step
                                                    (system_restore sys)
                                                    (restore_view (system_common sys))
                                                    event
                                                    (system_restore sys')
                                                    shared_after"
      and common: "system_common sys' = restore_inject shared_after (system_common sys)"
      by (auto simp: restore_writes_def)
    from restore_step_shared[OF step] common
    have "system_common sys' = system_common sys"
      by (simp add: restore_inject_def restore_view_def)
    then show ?thesis by (rule unchanged)
  qed
  show "\<forall>blob_name. system_store (system_common sys) blob_name \<noteq> None
           \<longrightarrow> system_store (system_common sys') blob_name = system_store (system_common sys) blob_name
             \<or> (system_store (system_common sys') blob_name = None
                \<and> Removal_component \<in> participants
                \<and> blob_name \<notin> system_protected (removal_shared_of sys))"
    by (rule result[THEN conjunct1])
  show "\<forall>blob_name. system_store (system_common sys) blob_name = None
           \<longrightarrow> system_store (system_common sys') blob_name \<noteq> None
           \<longrightarrow> new_blob_written participants (system_common sys) (system_common sys') blob_name"
    by (rule result[THEN conjunct2, THEN conjunct1])
  show "chosen_uuids (system_common sys) \<subseteq> chosen_uuids (system_common sys')"
    by (rule result[THEN conjunct2, THEN conjunct2, THEN conjunct1])
  show "\<not> overwrote_blob (system_common sys')"
    by (rule result[THEN conjunct2, THEN conjunct2, THEN conjunct2, THEN conjunct1])
  fix blob_name uuid
  assume "system_store (system_common sys') blob_name \<noteq> None" "blob_uuid blob_name = Some uuid"
  then show "uuid \<in> chosen_uuids (system_common sys')"
    using result[THEN conjunct2, THEN conjunct2, THEN conjunct2, THEN conjunct2] by blast
qed

end
