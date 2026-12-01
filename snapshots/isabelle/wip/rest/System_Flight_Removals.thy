theory System_Flight_Removals
  imports "System_Snapshot_Status_Records"
begin

text \<open>
  K3b: the generation of a shard snapshot in flight is not in the removal list of a delete that executes, so the pending blobs of the removals (link_held_pending_blobs) are disjoint from the blobs of every held generation; link_held_pending_split relates the combined clause to its two halves.
\<close>

section \<open>K3b: the generation of a shard snapshot in flight is not in the removal list\<close>

primrec record_generation :: "shard_snapshot \<Rightarrow> (index_id \<times> shard_id \<times> uuid) option"
  where "record_generation (Read_history snapshot_id index shard previous) = None"
  | "record_generation (Write_generation snapshot_id index shard history) = None"
  | "record_generation (Upload_data snapshot_id index shard new files outstanding history) = Some (index, shard, new)"
  | "record_generation (Report_result snapshot_id index shard new history) = Some (index, shard, new)"
  | "record_generation (Clone_write_snapshot snapshot_id index shard history files) = None"
  | "record_generation (Clone_write_generation snapshot_id index shard history files) = None"

definition link_flight_removals :: "system \<Rightarrow> bool"
  where "link_flight_removals sys =
    (\<forall>run rewrite_map new_data published removals key operation index shard new.
       system_delete sys = Some (Emit_removal_list run rewrite_map new_data published removals)
       \<longrightarrow> system_shard sys key = Some operation
       \<longrightarrow> record_generation operation = Some (index, shard, new)
       \<longrightarrow> fst removals \<inter> generation_blobs (system_store (system_common sys)) index shard new = {})"

lemma link_flight_removals_initial:
  assumes "system_initial sys"
  shows "link_flight_removals sys"
  using assms by (simp add: link_flight_removals_def system_initial_def shard_initial_def)

lemma record_generation_present:
  assumes "system_guarantee sys" and "system_shard sys key = Some operation"
    and "record_generation operation = Some (index, shard, new)"
  shows "system_store (system_common sys) (Shard_generation_blob index shard new) \<noteq> None"
proof -
  from assms(1) have "shard_guarantee (system_shard sys) (shard_view (system_common sys))"
    by (simp add: system_guarantee_def)
  then have "shard_record_sound key operation (shard_view (system_common sys))"
    using assms(2) by (cases key) (simp add: shard_guarantee_def)
  then have ok: "shard_position_ok (shard_view (system_common sys)) operation"
    by (simp add: shard_record_sound_def)
  from assms(3) ok show ?thesis
    by (cases operation)
       (auto simp: shard_generation_blob_ok_def shard_view_def)
qed

lemma system_step_shard_cases:
  assumes "system_step participants sys sys'"
  shows "system_shard sys' = system_shard sys
         \<or> (\<exists>event shard_after shared_after.
              shard_snapshotter_step
                  (system_shard sys)
                  (shard_view (system_common sys))
                  event
                  shard_after
                  shared_after
              \<and> system_shard sys' = shard_after
              \<and> system_store (system_common sys') = shard_store shared_after
              \<and> system_delete sys' = system_delete sys)"
  using assms by (cases rule: system_step.cases) (auto simp: shard_inject_def)

lemma system_step_delete_emit_origin:
  assumes "system_step participants sys sys'"
    and "system_delete sys' = Some (Emit_removal_list run rewrite_map new_data published removals)"
  shows "system_delete sys = Some (Emit_removal_list run rewrite_map new_data published removals)
         \<or> system_delete sys = Some (Report_deleted run rewrite_map new_data published removals)"
  using assms
proof (cases rule: system_step.cases)
  case (delete_write_failed key delete_after shared_after sip_after)
  from dc_g3_failed_delete_ends[OF delete_write_failed(2)] assms(2) delete_write_failed(4)
  show ?thesis by simp
qed (auto dest: delete_step_emit delete_fault_step_publish_failed)

lemma record_generation_start [simp]:
  "record_generation (shard_start_position snapshot_id index shard previous) = None"
  by (cases previous) simp_all

lemma clone_generation_flight:
  assumes step: "write_clone_generation_blob records shared records' shared'"
    and guarantee: "shard_guarantee records shared"
    and present: "records' key = Some operation'"
    and generation: "record_generation operation' = Some (index, shard, new)"
  shows "(\<exists>operation. records key = Some operation
                      \<and> record_generation operation = Some (index, shard, new))
         \<or> (\<exists>snapshot_id history files.
               records key = Some (Clone_write_generation snapshot_id index shard history files)
               \<and> files \<subseteq> listed_files history
               \<and> new \<notin> chosen_uuids shared
               \<and> shard_store shared' (Shard_generation_blob index shard new)
                   = Some (Shard_generation_content
                             (with_added_snapshot history (snapshot_name_of snapshot_id) files)))"
proof -
  from step obtain snapshot_id index_written shard_written history files new_written store_after where
    h1: "records (index_written, shard_written)
           = Some (Clone_write_generation snapshot_id index_written shard_written history files)"
    and h2: "new_written \<notin> chosen_uuids shared"
    and h3: "(Write_succeeded, store_after) \<in>
         write_blob
             False
             (Shard_generation_blob index_written shard_written new_written)
             (Shard_generation_content (with_added_snapshot
                                            history
                                            (snapshot_name_of snapshot_id)
                                            files))
             (shard_store shared)"
    and h4: "records' = records((index_written, shard_written)
                \<mapsto> Report_result snapshot_id index_written shard_written new_written history)"
    and h5: "shared' = shared\<lparr>
      shard_store    := store_after,
      chosen_uuids   := insert new_written (chosen_uuids shared),
      overwrote_blob := (overwrote_blob shared
                         \<or> shard_store shared (Shard_generation_blob
                                                   index_written
                                                   shard_written
                                                   new_written) \<noteq> None)
    \<rparr>"
    unfolding write_clone_generation_blob_def by blast
  from h5 have h5': "shard_store shared' = store_after" by simp
  from h3 have h3': "store_after = (shard_store shared)
      (Shard_generation_blob index_written shard_written new_written \<mapsto>
        Shard_generation_content (with_added_snapshot history (snapshot_name_of snapshot_id) files))"
    by (auto simp: write_blob_Write_succeeded write_blob_atomic_def write_blob_effect_def)
  show ?thesis
  proof (cases "key = (index_written, shard_written)")
    case True
    with present h4 have op: "operation' = Report_result
                                               snapshot_id
                                               index_written
                                               shard_written
                                               new_written
                                               history"
      by simp
    with generation have eqs: "index = index_written" "shard = shard_written" "new = new_written" by simp_all
    from shard_guarantee_sound[OF guarantee h1] have listed: "files \<subseteq> listed_files history"
      by (simp add: shard_record_sound_def)
    show ?thesis
      apply (rule disjI2)
      apply (rule exI[of _ snapshot_id])
      apply (rule exI[of _ history])
      apply (rule exI[of _ files])
      using True h1 h2 h3' h5' listed eqs by simp
  next
    case False
    with present h4 have "records key = Some operation'" by simp
    with generation show ?thesis by blast
  qed
qed

lemma start_shard_clone_flight:
  assumes "start_shard_clone records shared records' shared'"
    and "records' key = Some operation'" and "record_generation operation' = Some produced"
  shows "\<exists>operation. records key = Some operation \<and> record_generation operation = Some produced"
  using assms unfolding start_shard_clone_def by (auto split: if_splits)

lemma write_clone_snapshot_blob_flight:
  assumes "write_clone_snapshot_blob records shared records' shared'"
    and "records' key = Some operation'" and "record_generation operation' = Some produced"
  shows "\<exists>operation. records key = Some operation \<and> record_generation operation = Some produced"
  using assms unfolding write_clone_snapshot_blob_def by (auto split: if_splits)

lemma shard_step_flight_raw:
  assumes step: "shard_snapshotter_step records shared event records' shared'"
    and guarantee: "shard_guarantee records shared"
    and present: "records' key = Some operation'"
    and generation: "record_generation operation' = Some (index, shard, new)"
  shows "(\<exists>operation. records key = Some operation
                      \<and> record_generation operation = Some (index, shard, new))
         \<or> (\<exists>snapshot_id history reused new_files operation.
               records key = Some operation
               \<and> shard_position_target operation = (snapshot_id, index, shard)
               \<and> record_history operation = Some history
               \<and> reused \<subseteq> listed_files history
               \<and> new \<notin> chosen_uuids shared
               \<and> data_file_uuid ` new_files \<inter> chosen_uuids shared = {}
               \<and> shard_store shared' (Shard_generation_blob index shard new)
                   = Some (Shard_generation_content
                             (with_added_snapshot
                                  history
                                  (snapshot_name_of snapshot_id)
                                  (reused \<union> new_files))))
         \<or> (\<exists>snapshot_id history files.
               records key = Some (Clone_write_generation snapshot_id index shard history files)
               \<and> files \<subseteq> listed_files history
               \<and> new \<notin> chosen_uuids shared
               \<and> shard_store shared' (Shard_generation_blob index shard new)
                   = Some (Shard_generation_content
                             (with_added_snapshot history (snapshot_name_of snapshot_id) files)))"
proof (cases "write_clone_generation_blob records shared records' shared'")
  case True
  from clone_generation_flight[OF True guarantee present generation]
  show ?thesis by (rule disjE) (erule disjI1, erule disjI2[OF disjI2])
next
  case False note not_clone = this
  show ?thesis
  proof (cases "start_shard_clone records shared records' shared'")
    case True
    from start_shard_clone_flight[OF True present generation]
    show ?thesis by blast
  next
    case False note not_start = this
    show ?thesis
    proof (cases "write_clone_snapshot_blob records shared records' shared'")
      case True
      from write_clone_snapshot_blob_flight[OF True present generation]
      show ?thesis by blast
    next
      case False note not_snapshot = this
      from step present generation not_clone not_start not_snapshot
      show ?thesis
        unfolding shard_snapshotter_step_def
        apply (elim disjE exE conjE)
        subgoal
          unfolding start_shard_snapshot_def by (auto split: if_splits option.splits)
        subgoal
          unfolding read_shard_generation_blob_def by (auto split: if_splits option.splits)
        subgoal
          unfolding write_generation_blob_def write_blob_Write_succeeded write_blob_atomic_def
            write_blob_effect_def
          apply (auto split: if_splits option.splits)
          apply (rule_tac x=reused in exI)
          apply (rule conjI, assumption)
          apply (rule_tac x=new_files in exI)
          by simp
        subgoal
          unfolding upload_data_blob_def write_blob_Write_succeeded write_blob_atomic_def
            write_blob_effect_def by (auto split: if_splits option.splits)
        subgoal
          unfolding write_shard_level_snapshot_blob_def write_blob_Write_succeeded
            write_blob_atomic_def write_blob_effect_def by (auto split: if_splits option.splits)
        subgoal by contradiction
        subgoal by contradiction
        subgoal by contradiction
        subgoal
          unfolding report_shard_result_def by (auto split: if_splits option.splits)
        subgoal
          unfolding fail_shard_snapshot_def fail_read_history_def fail_write_generation_def
            fail_upload_data_def fail_write_shard_level_snapshot_blob_def
            fail_write_clone_snapshot_blob_def fail_write_clone_generation_blob_def
            abandon_shard_snapshot_def answer_shard_status_def
          by (auto split: if_splits option.splits)
        done
    qed
  qed
qed

lemma shard_step_flight:
  assumes step: "shard_snapshotter_step records shared event records' shared'"
    and guarantee: "shard_guarantee records shared"
    and present: "records' key = Some operation'"
    and generation: "record_generation operation' = Some (index, shard, new)"
  shows "(\<exists>operation. records key = Some operation
                      \<and> record_generation operation = Some (index, shard, new))
         \<or> (\<exists>snapshot_id history reused new_files operation.
               records key = Some operation
               \<and> shard_position_target operation = (snapshot_id, index, shard)
               \<and> record_history operation = Some history
               \<and> reused \<subseteq> listed_files history
               \<and> new \<notin> chosen_uuids shared
               \<and> data_file_uuid ` new_files \<inter> chosen_uuids shared = {}
               \<and> shard_store shared' (Shard_generation_blob index shard new)
                   = Some (Shard_generation_content
                             (with_added_snapshot
                                  history
                                  (snapshot_name_of snapshot_id)
                                  (reused \<union> new_files))))"
proof -
  have clone_case: "\<exists>snapshot_id history files.
                   records key = Some (Clone_write_generation snapshot_id index shard history files)
                   \<and> files \<subseteq> listed_files history
                   \<and> new \<notin> chosen_uuids shared
                   \<and> shard_store shared' (Shard_generation_blob index shard new)
                       = Some (Shard_generation_content
                                 (with_added_snapshot history (snapshot_name_of snapshot_id) files))
      \<Longrightarrow> ?thesis"
  proof -
    assume premise: "\<exists>snapshot_id history files.
               records key = Some (Clone_write_generation snapshot_id index shard history files)
               \<and> files \<subseteq> listed_files history
               \<and> new \<notin> chosen_uuids shared
               \<and> shard_store shared' (Shard_generation_blob index shard new)
                   = Some (Shard_generation_content
                             (with_added_snapshot history (snapshot_name_of snapshot_id) files))"
    from premise obtain snapshot_id history files where
      h1: "records key = Some (Clone_write_generation snapshot_id index shard history files)"
      and h2: "files \<subseteq> listed_files history" and h3: "new \<notin> chosen_uuids shared"
      and h4: "shard_store shared' (Shard_generation_blob index shard new)
        = Some (Shard_generation_content (with_added_snapshot
                                              history
                                              (snapshot_name_of snapshot_id)
                                              files))"
      by blast
    show ?thesis
      apply (rule disjI2)
      apply (rule exI[of _ snapshot_id])
      apply (rule exI[of _ history])
      apply (rule exI[of _ files])
      apply (rule exI[of _ "{}"])
      apply (rule exI[of _ "Clone_write_generation snapshot_id index shard history files"])
      using h1 h2 h3 h4 by auto
  qed
  note raw = shard_step_flight_raw[OF assms]
  show ?thesis
    apply (rule disjE[OF raw])
     apply (erule disjI1)
    apply (erule disjE)
     apply (erule disjI2)
    apply (erule clone_case)
    done
qed

definition link_held_pending_blobs :: "system \<Rightarrow> bool"
  where "link_held_pending_blobs sys =
    (\<forall>index shard uuid. held_generation sys index shard uuid
       \<longrightarrow> pending_blobs sys \<inter> generation_blobs (system_store (system_common sys)) index shard uuid = {})"

lemma generation_blobs_step_shrink:
  assumes "system_guarantee sys" and "system_step participants sys sys'"
    and "system_store (system_common sys) (Shard_generation_blob index shard uuid) \<noteq> None"
  shows "generation_blobs (system_store (system_common sys')) index shard uuid
         \<subseteq> generation_blobs (system_store (system_common sys)) index shard uuid"
  using system_step_store_removed[OF assms(1,2)]
proof
  assume "store_extends (system_store (system_common sys)) (system_store (system_common sys'))"
  from generation_blobs_extends[OF this assms(3)] show ?thesis by simp
next
  assume "\<exists>removed key entry. removal_records (system_removal sys) key = Some entry
                              \<and> removed \<subseteq> removal_blobs_left entry
                              \<and> removed \<inter> system_protected (removal_shared_of sys) = {}
                              \<and> system_store (system_common sys') = delete_blobs_effect removed (system_store (system_common sys))"
  then show ?thesis using generation_blobs_shrink by blast
qed

lemma delete_emit_position_ok:
  assumes "system_guarantee sys"
    and "system_delete sys = Some (Emit_removal_list run rewrite_map new_data published removals)"
  shows "delete_position_ok (delete_view (system_common sys))
           (Emit_removal_list run rewrite_map new_data published removals)"
proof -
  from assms(1) have dg: "delete_guarantee (system_delete sys) (delete_view (system_common sys))"
    by (simp add: system_guarantee_def)
  from dg assms(2) show ?thesis unfolding delete_guarantee_def by blast
qed

lemma link_flight_removals_step:
  assumes guarantee: "system_guarantee sys" and pending: "link_held_pending_blobs sys"
    and init: "link_records_init sys" and active: "link_records_active sys"
    and slot: "link_delete_slot sys" and flight: "link_flight_removals sys"
    and step: "system_step participants sys sys'"
  shows "link_flight_removals sys'"
  unfolding link_flight_removals_def
proof (intro allI impI)
  fix run rewrite_map new_data published removals key operation' index shard new
  assume dafter: "system_delete sys' = Some (Emit_removal_list
                                                 run
                                                 rewrite_map
                                                 new_data
                                                 published
                                                 removals)"
    and present': "system_shard sys' key = Some operation'"
    and generation': "record_generation operation' = Some (index, shard, new)"
  have carry: "\<And>operation. system_shard sys key = Some operation
      \<Longrightarrow> record_generation operation = Some (index, shard, new)
      \<Longrightarrow> system_delete sys = Some (Emit_removal_list run rewrite_map new_data published removals)
      \<Longrightarrow> fst removals \<inter> generation_blobs (system_store (system_common sys')) index shard new = {}"
  proof -
    fix operation
    assume old: "system_shard sys key = Some operation"
      and gen: "record_generation operation = Some (index, shard, new)"
      and dbefore: "system_delete sys = Some (Emit_removal_list
                                                  run
                                                  rewrite_map
                                                  new_data
                                                  published
                                                  removals)"
    from flight[unfolded link_flight_removals_def] dbefore old gen
    have "fst removals \<inter> generation_blobs (system_store (system_common sys)) index shard new = {}" by blast
    moreover from generation_blobs_step_shrink[OF guarantee step record_generation_present[OF guarantee old gen]]
    have "generation_blobs (system_store (system_common sys')) index shard new
          \<subseteq> generation_blobs (system_store (system_common sys)) index shard new" .
    ultimately show "fst removals \<inter> generation_blobs
                                        (system_store (system_common sys'))
                                        index
                                        shard
                                        new
                     =
                      {}"
      by blast
  qed
  from system_step_shard_cases[OF step] show "fst removals
      \<inter> generation_blobs (system_store (system_common sys')) index shard new = {}"
  proof
    assume same: "system_shard sys' = system_shard sys"
    with present' have old: "system_shard sys key = Some operation'" by simp
    from system_step_delete_emit_origin[OF step dafter]
    show ?thesis
    proof
      assume "system_delete sys = Some (Emit_removal_list
                                            run
                                            rewrite_map
                                            new_data
                                            published
                                            removals)"
      from carry[OF old generation' this] show ?thesis .
    next
      assume "system_delete sys = Some (Report_deleted run rewrite_map new_data published removals)"
      from delete_no_records[OF guarantee active slot this, of key] old
      show ?thesis by simp
    qed
  next
    assume "\<exists>event shard_after shared_after.
        shard_snapshotter_step
            (system_shard sys)
            (shard_view (system_common sys))
            event
            shard_after
            shared_after
        \<and> system_shard sys' = shard_after
        \<and> system_store (system_common sys') = shard_store shared_after
        \<and> system_delete sys' = system_delete sys"
    then obtain event shard_after shared_after where
      sstep: "shard_snapshotter_step
                  (system_shard sys)
                  (shard_view (system_common sys))
                  event
                  shard_after
                  shared_after"
      and after: "system_shard sys' = shard_after"
      and store': "system_store (system_common sys') = shard_store shared_after"
      and delete_same: "system_delete sys' = system_delete sys" by blast
    from dafter delete_same have dbefore: "system_delete sys = Some (Emit_removal_list
                                                                         run
                                                                         rewrite_map
                                                                         new_data
                                                                         published
                                                                         removals)"
      by simp
    from present' after have pa: "shard_after key = Some operation'" by simp
    from guarantee have sguarantee: "shard_guarantee (system_shard sys) (shard_view (system_common sys))"
      by (simp add: system_guarantee_def)
    from shard_step_flight[OF sstep sguarantee pa generation']
    show ?thesis
    proof
      assume "\<exists>operation. system_shard sys key = Some operation
                          \<and> record_generation operation = Some (index, shard, new)"
      then obtain operation where "system_shard sys key = Some operation"
        "record_generation operation = Some (index, shard, new)" by blast
      from carry[OF this dbefore] show ?thesis .
    next
      assume "\<exists>snapshot_id history reused new_files operation.
          system_shard sys key = Some operation
          \<and> shard_position_target operation = (snapshot_id, index, shard)
          \<and> record_history operation = Some history
          \<and> reused \<subseteq> listed_files history
          \<and> new \<notin> chosen_uuids (shard_view (system_common sys))
          \<and> data_file_uuid ` new_files \<inter> chosen_uuids (shard_view (system_common sys)) = {}
          \<and> shard_store shared_after (Shard_generation_blob index shard new)
              = Some (Shard_generation_content
                        (with_added_snapshot
                             history
                             (snapshot_name_of snapshot_id)
                             (reused \<union> new_files)))"
      then obtain snapshot_id history reused new_files operation where
        has_record: "system_shard sys key = Some operation"
        and target: "shard_position_target operation = (snapshot_id, index, shard)"
        and history_of: "record_history operation = Some history"
        and reused: "reused \<subseteq> listed_files history"
        and new_fresh: "new \<notin> chosen_uuids (system_common sys)"
        and files_fresh: "data_file_uuid ` new_files \<inter> chosen_uuids (system_common sys) = {}"
        and written: "shard_store shared_after (Shard_generation_blob index shard new)
              = Some (Shard_generation_content
                        (with_added_snapshot
                             history
                             (snapshot_name_of snapshot_id)
                             (reused \<union> new_files)))"
        by (auto simp: shard_view_def)
      from guarantee have "shard_guarantee (system_shard sys) (shard_view (system_common sys))"
        by (simp add: system_guarantee_def)
      then have "shard_record_sound key operation (shard_view (system_common sys))"
        using has_record by (cases key) (simp add: shard_guarantee_def)
      then have "key = (index, shard)"
        using shard_record_matches_key_key[of key operation snapshot_id index shard] target
        by (simp add: shard_record_sound_def)
      then have key: "key = (index, shard)" .
      from init[unfolded link_records_init_def, rule_format, OF has_record]
      obtain generation_before entry where
        entry_member: "entry \<in> set (entries (system_sip sys))"
        and init_status: "shards entry key = Some (Shard_Snapshot_Status.Shard_init generation_before)"
        and previous_ok: "record_previous_ok
                              (system_store (system_common sys))
                              key
                              operation
                              generation_before" by blast
      from previous_ok history_of have previous: "history_follows
                                                      (system_store (system_common sys))
                                                      key
                                                      history
                                                      generation_before"
        by (simp add: record_previous_ok_history)
      from delete_emit_position_ok[OF guarantee dbefore]
      have dok: "delete_position_ok (delete_view (system_common sys))
           (Emit_removal_list run rewrite_map new_data published removals)" .
      have in_removals: "\<And>blob_name uuid. blob_name \<in> fst removals \<Longrightarrow> blob_uuid blob_name = Some uuid
          \<Longrightarrow> uuid \<in> chosen_uuids (system_common sys)"
        using delete_removals_uuid_chosen[OF dok] .
      have contents: "listed_files (with_added_snapshot
                                        history
                                        (snapshot_name_of snapshot_id)
                                        (reused \<union> new_files))
                      \<subseteq> listed_files history \<union> new_files"
        using listed_files_with_added_snapshot_subset[of history "snapshot_name_of snapshot_id" "reused \<union> new_files"]
          reused by blast
      have children: "generation_blobs (system_store (system_common sys')) index shard new
          \<subseteq> {Shard_generation_blob index shard new} \<union> stored_data_blobs
                                                          index
                                                          shard
                                                          (listed_files history)
              \<union> stored_data_blobs index shard new_files"
        using written contents store'
        by (auto simp: generation_blobs_def blob_children_def stored_data_blobs_def)
      show ?thesis
      proof (rule Int_emptyI)
        fix blob_name
        assume listed: "blob_name \<in> fst removals"
          and member: "blob_name \<in> generation_blobs
                                       (system_store (system_common sys'))
                                       index
                                       shard
                                       new"
        from member children have "blob_name = Shard_generation_blob index shard new
                                   \<or> blob_name \<in> stored_data_blobs
                                                     index
                                                     shard
                                                     (listed_files history)
                                   \<or> blob_name \<in> stored_data_blobs index shard new_files" by blast
        then show False
        proof (elim disjE)
          assume "blob_name = Shard_generation_blob index shard new"
          with in_removals[OF listed, of new] new_fresh
          show False by simp
        next
          assume "blob_name \<in> stored_data_blobs index shard new_files"
          then obtain file_uuid where "blob_name = Data_blob index shard file_uuid" "Stored_file file_uuid \<in> new_files"
            by (auto simp: stored_data_blobs_def)
          with in_removals[OF listed] files_fresh show False
            by (auto simp: image_iff)
        next
          assume old_file: "blob_name \<in> stored_data_blobs index shard (listed_files history)"
          from previous key show False
          proof (simp add: history_follows_def, elim disjE conjE exE)
            assume "history = Map.empty"
            with old_file show False by (simp add: stored_data_blobs_def)
          next
            fix previous
            assume gen_before: "generation_before = Shard_generation previous"
              and content: "system_store (system_common sys) (Shard_generation_blob
                                                                  index
                                                                  shard
                                                                  previous)
                            =
                             Some (Shard_generation_content history)"
            from init_status gen_before key
            have init': "shards entry (index, shard) = Some (Shard_Snapshot_Status.Shard_init (Shard_generation previous))"
              by simp
            have held: "held_generation sys index shard previous"
              unfolding held_generation_def shard_held_def
              apply (rule disjI2)
              apply (rule bexI[of _ entry])
              apply (rule disjI1)
              apply (rule init')
              apply (rule entry_member)
              done
            from old_file content have in_previous:
              "blob_name \<in> generation_blobs (system_store (system_common sys)) index shard previous"
              by (auto simp: generation_blobs_def blob_children_def)
            from listed dbefore have "blob_name \<in> pending_blobs sys" by (simp add: pending_blobs_def)
            with pending[unfolded link_held_pending_blobs_def, rule_format, OF held] in_previous
            show False by blast
          qed
        qed
      qed
    qed
  qed
qed

lemma generation_blobs_kind:
  assumes "blob_name \<in> generation_blobs repository_store index shard uuid"
  shows "blob_name = Shard_generation_blob index shard uuid
         \<or> (\<exists>file_uuid. blob_name = Data_blob index shard file_uuid)"
  using assms
  by (auto simp: generation_blobs_def blob_children_def stored_data_blobs_def
      split: option.splits blob_content.splits)

lemma cleanup_pending_disjoint:
  assumes fg: "finalizer_guarantee (system_finalize sys) (finalize_view (system_common sys))"
    and cleanup: "link_held_cleanup sys"
    and position: "system_finalize sys = Some (Emit_cleanup_list
                                                   snapshot_id
                                                   expected
                                                   existing
                                                   new_data
                                                   published
                                                   cleanup_list)"
    and held: "held_generation sys index shard uuid"
  shows "cleanup_list \<inter> generation_blobs (system_store (system_common sys)) index shard uuid = {}"
proof (rule Int_emptyI)
  fix blob_name
  assume listed: "blob_name \<in> cleanup_list"
    and member: "blob_name \<in> generation_blobs (system_store (system_common sys)) index shard uuid"
  from fg position have "finalize_position_ok (finalize_view (system_common sys))
         (Emit_cleanup_list snapshot_id expected existing new_data published cleanup_list)"
    by (simp add: finalizer_guarantee_def)
  then have "cleanup_list = cleanup_old_metadata_blobs expected published existing new_data" by simp
  with listed have kind: "cleanup_blob blob_name" by (simp add: cleanup_old_metadata_blobs_kind)
  from generation_blobs_kind[OF member] show False
  proof
    assume "blob_name = Shard_generation_blob index shard uuid"
    with listed cleanup[unfolded link_held_cleanup_def, rule_format, OF position] held
    show False by simp
  next
    assume "\<exists>file_uuid. blob_name = Data_blob index shard file_uuid"
    with kind show False by (auto simp: cleanup_blob_def)
  qed
qed

lemma link_held_pending_blobs_step:
  assumes guarantee: "system_guarantee sys"
    and guarantee': "finalizer_guarantee (system_finalize sys') (finalize_view (system_common sys'))"
    and held_ok: "link_held_ok sys" and pending: "link_held_pending_blobs sys"
    and flight: "link_flight_removals sys" and cleanup': "link_held_cleanup sys'"
    and report_copy: "link_report_copy sys"
    and step: "system_step participants sys sys'"
  shows "link_held_pending_blobs sys'"
  unfolding link_held_pending_blobs_def
proof (intro allI impI)
  fix index shard uuid
  assume held': "held_generation sys' index shard uuid"
  have cleanup_part: "(case system_finalize sys' of
        Some (Emit_cleanup_list snapshot_id expected existing new_data published cleanup_list) \<Rightarrow> cleanup_list
      | _ \<Rightarrow> {}) \<inter> generation_blobs (system_store (system_common sys')) index shard uuid = {}"
  proof (cases "system_finalize sys'")
    case None
    then show ?thesis by simp
  next
    case (Some position)
    show ?thesis
    proof (cases position)
      case (Emit_cleanup_list snapshot_id expected existing new_data published cleanup_list)
      with Some have "system_finalize sys' = Some (Emit_cleanup_list
                                                       snapshot_id
                                                       expected
                                                       existing
                                                       new_data
                                                       published
                                                       cleanup_list)" by simp
      from cleanup_pending_disjoint[OF guarantee' cleanup' this held']
      show ?thesis using Some Emit_cleanup_list by simp
    qed (use Some in simp_all)
  qed
  have delete_part: "(case system_delete sys' of
        Some (Emit_removal_list run rewrite_map new_data published removals) \<Rightarrow> fst removals
      | _ \<Rightarrow> {}) \<inter> generation_blobs (system_store (system_common sys')) index shard uuid = {}"
  proof (cases "system_delete sys'")
    case None
    then show ?thesis by simp
  next
    case (Some position)
    show ?thesis
    proof (cases position)
      case (Emit_removal_list run rewrite_map new_data published removals)
      with Some have dafter: "system_delete sys' = Some (Emit_removal_list
                                                             run
                                                             rewrite_map
                                                             new_data
                                                             published
                                                             removals)"
        by simp
      have case_eq: "(case system_delete sys' of
            Some (Emit_removal_list run rewrite_map new_data published removals) \<Rightarrow> fst removals
          | _ \<Rightarrow> {}) = fst removals" by (simp add: dafter)
      from system_step_delete_emit_origin[OF step dafter]
      show ?thesis
      proof
        assume dbefore: "system_delete sys = Some (Emit_removal_list
                                                       run
                                                       rewrite_map
                                                       new_data
                                                       published
                                                       removals)"
        have sub: "fst removals \<subseteq> pending_blobs sys" by (simp add: pending_blobs_def dbefore)
        from held_step[OF step held'] show ?thesis
        proof (elim disjE exE conjE)
          assume held: "held_generation sys index shard uuid"
          from held_ok[unfolded link_held_ok_def, rule_format, OF held]
          have present: "system_store (system_common sys) (Shard_generation_blob index shard uuid) \<noteq> None"
            by (auto simp: shard_generation_blob_ok_def)
          from generation_blobs_step_shrink[OF guarantee step present]
            pending[unfolded link_held_pending_blobs_def, rule_format, OF held] sub
          show ?thesis unfolding case_eq by blast
        next
          fix snapshot_id history
          assume rec: "system_shard sys (index, shard) = Some (Report_result
                                                                   snapshot_id
                                                                   index
                                                                   shard
                                                                   uuid
                                                                   history)"
          have gen: "record_generation (Report_result snapshot_id index shard uuid history) = Some (index, shard, uuid)" by simp
          from flight[unfolded link_flight_removals_def] dbefore rec gen
          have "fst removals \<inter> generation_blobs (system_store (system_common sys)) index shard uuid = {}" by blast
          with generation_blobs_step_shrink[OF guarantee step record_generation_present[OF guarantee rec gen]]
          show ?thesis unfolding case_eq by blast
        next
          fix run' rewrite_map' new_data'
          assume "system_delete sys = Some (Delete_Snapshots_Contract.Await_publication
                                                run'
                                                rewrite_map'
                                                new_data')"
            and "\<not> root_failing_operation (root_operation (system_root sys))"
          with dbefore show ?thesis by simp
        qed
      next
        assume before: "system_delete sys = Some (Report_deleted
                                                      run
                                                      rewrite_map
                                                      new_data
                                                      published
                                                      removals)"
        from link_held_pending_delete_report[OF guarantee report_copy step before dafter held']
        show ?thesis unfolding case_eq by simp
      qed
    qed (use Some in simp_all)
  qed
  show "pending_blobs sys' \<inter> generation_blobs (system_store (system_common sys')) index shard uuid = {}"
    using cleanup_part delete_part unfolding pending_blobs_def by blast
qed

lemma link_held_pending_blobs_initial:
  assumes "system_initial sys"
  shows "link_held_pending_blobs sys"
  using assms
  by (simp add: link_held_pending_blobs_def pending_blobs_def system_initial_def finalizer_initial_def
      delete_initial_def)

lemma link_held_pending_split:
  "link_held_pending sys \<longleftrightarrow> link_held_pending_blobs sys \<and> link_held_pending_containers sys"
  unfolding link_held_pending_def link_held_pending_blobs_def link_held_pending_containers_def by blast

section \<open>The live set with the held generations\<close>

text \<open>
  The live set is the clauses of the live set before the held generations (live_set_base) and the
  clauses about the held generations and the copies: the copy of a finalize and of a delete, the
  fresh rewrites, the exact statuses and records, and the held generations with their pending lists.
  The clauses are appended in the order that the proof of their steps needs.
\<close>

definition live_set_held :: "system \<Rightarrow> bool"
  where "live_set_held sys =
    (live_set_base sys
     \<and> link_finalize_copy sys
     \<and> link_delete_copy sys
     \<and> link_rewrites_fresh sys
     \<and> link_snapshot_statuses_exact sys
     \<and> link_records_init sys
     \<and> link_held_ok sys
     \<and> link_held_unlisted sys
     \<and> link_held_containers sys
     \<and> link_held_cleanup sys
     \<and> link_held_pending_blobs sys
     \<and> link_held_pending_containers sys
     \<and> link_flight_removals sys
     \<and> link_report_copy sys
     \<and> link_cleanup_unused sys)"

lemma live_set_held_initial:
  assumes "system_initial sys"
  shows "live_set_held sys"
  using assms
  by (simp add: live_set_held_def live_set_base_initial link_finalize_copy_initial link_delete_copy_initial
      link_rewrites_fresh_initial link_snapshot_statuses_exact_initial link_records_init_initial
      link_held_ok_initial link_held_unlisted_initial link_held_containers_initial
      link_held_cleanup_initial link_held_pending_blobs_initial link_held_pending_containers_initial
      link_flight_removals_initial link_report_copy_initial link_cleanup_unused_initial)

end
