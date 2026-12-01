theory System_Delete_Listed
  imports "System_Store_Links"
begin

section \<open>The blobs a delete has listed\<close>

text \<open>
  The blobs a delete has listed are named after minted snapshots that have no entry (live_delete_listed), and a shard that is active stays active until its result.
\<close>

text \<open>
  The blobs that the delete in flight has listed, from the root listing and the shard listings, and
  that its removal list may take. Each is the blob of a snapshot that has an entry no longer, so it
  stays dead (A3): no create mints an id equal to it.
\<close>

primrec shard_progress_blobs :: "shard_progress \<Rightarrow> blob_name set"
  where "shard_progress_blobs Shard_to_list = {}"
  | "shard_progress_blobs (Shard_listed names) = names"
  | "shard_progress_blobs (Shard_read names history) = names"
  | "shard_progress_blobs (Shard_rewritten update retained blobs) = blobs"

definition rewrite_progress_blobs :: "shard_rewrites \<Rightarrow> blob_name set"
  where "rewrite_progress_blobs rewrite_map =
    (\<Union>key. case rewrite_map key of None \<Rightarrow> {} | Some progress \<Rightarrow> shard_progress_blobs progress)"

lemma rewrite_progress_blobs_member:
  "rewrite_map key = Some progress \<Longrightarrow> blob_name \<in> shard_progress_blobs progress
    \<Longrightarrow> blob_name \<in> rewrite_progress_blobs rewrite_map"
proof -
  assume "rewrite_map key = Some progress" and "blob_name \<in> shard_progress_blobs progress"
  then have "blob_name \<in> (case rewrite_map key of None \<Rightarrow> {} | Some progress \<Rightarrow> shard_progress_blobs progress)"
    by simp
  then show ?thesis unfolding rewrite_progress_blobs_def by (rule UN_I[OF UNIV_I])
qed

lemma rewrite_progress_blobs_initial: "rewrite_progress_blobs (initial_rewrites old targets) = {}"
  unfolding rewrite_progress_blobs_def initial_rewrites_def
  by (auto split: if_splits)

lemma rewrite_progress_blobs_update:
  "blob_name \<in> rewrite_progress_blobs (rewrite_map(key \<mapsto> progress))
    \<Longrightarrow> blob_name \<in> rewrite_progress_blobs rewrite_map \<or> blob_name \<in> shard_progress_blobs progress"
  unfolding rewrite_progress_blobs_def by (auto split: if_splits)

primrec delete_position_listed :: "delete_position \<Rightarrow> blob_name set"
  where "delete_position_listed (List_root_blobs targets expected) = {}"
  | "delete_position_listed (Read_old_data targets expected root_blobs) = root_blobs"
  | "delete_position_listed (List_index_containers targets expected root_blobs old) = root_blobs"
  | "delete_position_listed (Rewrite_shards run rewrite_map) =
      run_root_blobs run \<union> rewrite_progress_blobs rewrite_map"
  | "delete_position_listed (Delete_Snapshots_Contract.Await_publication run rewrite_map new_data) =
      run_root_blobs run \<union> rewrite_removal_blobs rewrite_map"
  | "delete_position_listed (Report_deleted run rewrite_map new_data published removals) =
      run_root_blobs run \<union> rewrite_removal_blobs rewrite_map"
  | "delete_position_listed (Emit_removal_list run rewrite_map new_data published removals) =
      run_root_blobs run \<union> rewrite_removal_blobs rewrite_map"

lemma rewrite_removal_blobs_progress: "rewrite_removal_blobs rewrite_map \<subseteq> rewrite_progress_blobs rewrite_map"
  unfolding rewrite_removal_blobs_def rewrite_progress_blobs_def
  by (auto split: option.splits shard_progress.splits)

lemma delete_step_listed:
  assumes "delete_step local shared event local' shared'" and "local = Some position"
    and "local' = Some position'" and "blob_name \<in> delete_position_listed position'"
  shows "blob_name \<in> delete_position_listed position
         \<or> (delete_store shared blob_name \<noteq> None \<and> \<not> delete_position_emitting position)"
  using assms(1) unfolding delete_step_def
proof (elim disjE conjE exE)
  assume "delete_list_root_blobs local shared local' shared'"
  with assms(2,3,4) show ?thesis
    by (auto simp: delete_list_root_blobs_def list_blobs_by_prefix_def)
next
  assume "delete_read_old_data local shared local' shared'"
  with assms(2,3,4) show ?thesis
    by (auto simp: delete_read_old_data_def split: if_splits option.splits)
next
  assume "delete_list_index_containers local shared local' shared'"
  with assms(2,3,4) show ?thesis by (auto simp: delete_list_index_containers_def rewrite_progress_blobs_initial)
next
  fix key
  assume "delete_list_shard key local shared local' shared'"
  then obtain run rewrite_map names repository_store' where
    position: "local = Some (Rewrite_shards run rewrite_map)"
    and listed: "(names, repository_store') \<in> list_blobs_by_prefix
                                                  (\<lambda>blob_name key'. blob_shard blob_name = Some key')
                                                  key
                                                  (delete_store shared)"
    and new: "local' = Some (Rewrite_shards run (rewrite_map(key \<mapsto> Shard_listed names)))"
    by (auto simp: delete_list_shard_def)
  from assms(2) position have p0: "position = Rewrite_shards run rewrite_map" by simp
  from assms(3) new have p': "position' = Rewrite_shards run (rewrite_map(key \<mapsto> Shard_listed names))" by simp
  from assms(4) have "blob_name \<in> run_root_blobs run
                      \<or> blob_name \<in> rewrite_progress_blobs (rewrite_map(key \<mapsto> Shard_listed names))"
    unfolding p' by simp
  then show ?thesis
  proof
    assume "blob_name \<in> run_root_blobs run"
    with p0 show ?thesis by simp
  next
    assume "blob_name \<in> rewrite_progress_blobs (rewrite_map(key \<mapsto> Shard_listed names))"
    from rewrite_progress_blobs_update[OF this] show ?thesis
    proof
      assume "blob_name \<in> rewrite_progress_blobs rewrite_map"
      with p0 show ?thesis by simp
    next
      assume "blob_name \<in> shard_progress_blobs (Shard_listed names)"
      with listed p0 show ?thesis by (auto simp: list_blobs_by_prefix_def)
    qed
  qed
next
  fix key
  assume "delete_read_shard_generation key local shared local' shared'"
  then obtain run rewrite_map names entries where
    position: "local = Some (Rewrite_shards run rewrite_map)"
    and listed: "rewrite_map key = Some (Shard_listed names)"
    and new: "local' = Some (Rewrite_shards run
        (rewrite_map(key \<mapsto>
           (let retained = retain_entries (surviving_names (run_old run) (run_targets run) (fst key)) entries
            in if entries_empty retained then Shard_rewritten
                                                  Deleted_shard_generation
                                                  retained
                                                  names
               else Shard_read names entries))))"
    by (auto simp: delete_read_shard_generation_def)
  define progress where "progress = (let retained = retain_entries
        (surviving_names (run_old run) (run_targets run) (fst key)) entries
                                     in if entries_empty retained then Shard_rewritten
                                                                           Deleted_shard_generation
                                                                           retained
                                                                           names
                                        else Shard_read names entries)"
  from new have new': "local' = Some (Rewrite_shards run (rewrite_map(key \<mapsto> progress)))"
    by (simp add: progress_def)
  have progress_blobs: "shard_progress_blobs progress \<subseteq> names"
    by (auto simp: progress_def Let_def split: if_splits)
  from assms(2) position have p0: "position = Rewrite_shards run rewrite_map" by simp
  from assms(3) new' have p': "position' = Rewrite_shards run (rewrite_map(key \<mapsto> progress))" by simp
  from assms(4) have "blob_name \<in> run_root_blobs run
                      \<or> blob_name \<in> rewrite_progress_blobs (rewrite_map(key \<mapsto> progress))"
    unfolding p' by simp
  then show ?thesis
  proof
    assume "blob_name \<in> run_root_blobs run"
    with p0 show ?thesis by simp
  next
    assume "blob_name \<in> rewrite_progress_blobs (rewrite_map(key \<mapsto> progress))"
    from rewrite_progress_blobs_update[OF this] show ?thesis
    proof
      assume "blob_name \<in> rewrite_progress_blobs rewrite_map"
      with p0 show ?thesis by simp
    next
      assume "blob_name \<in> shard_progress_blobs progress"
      with progress_blobs rewrite_progress_blobs_member[where rewrite_map=rewrite_map and key=key and progress="Shard_listed names", OF listed] p0 show ?thesis by auto
    qed
  qed
next
  fix key
  assume "delete_write_shard_generation key local shared local' shared'"
  then obtain run rewrite_map names history new_uuid where
    position: "local = Some (Rewrite_shards run rewrite_map)"
    and read: "rewrite_map key = Some (Shard_read names history)"
    and new: "local' = Some (Rewrite_shards run
        (rewrite_map(key \<mapsto>
           Shard_rewritten
               (Updated_shard_generation new_uuid)
               (retain_entries (surviving_names (run_old run) (run_targets run) (fst key)) history)
               (shard_removal_blobs
                    (index_snapshots (run_old run) (fst key) - run_targets run)
                    (retain_entries (surviving_names (run_old run) (run_targets run) (fst key)) history)
                    names))))"
    by (auto simp: delete_write_shard_generation_def)
  define progress where "progress = Shard_rewritten
                                        (Updated_shard_generation new_uuid)
                                        (retain_entries (surviving_names
                                                             (run_old run)
                                                             (run_targets run)
                                                             (fst key)) history)
                                        (shard_removal_blobs
                                             (index_snapshots (run_old run) (fst key) - run_targets run)
                                             (retain_entries (surviving_names
                                                                  (run_old run)
                                                                  (run_targets run)
                                                                  (fst key)) history)
                                             names)"
  from new have new': "local' = Some (Rewrite_shards run (rewrite_map(key \<mapsto> progress)))"
    by (simp add: progress_def)
  have progress_blobs: "shard_progress_blobs progress \<subseteq> names"
    by (auto simp: progress_def shard_removal_blobs_def split: if_splits)
  from assms(2) position have p0: "position = Rewrite_shards run rewrite_map" by simp
  from assms(3) new' have p': "position' = Rewrite_shards run (rewrite_map(key \<mapsto> progress))" by simp
  from assms(4) have "blob_name \<in> run_root_blobs run
                      \<or> blob_name \<in> rewrite_progress_blobs (rewrite_map(key \<mapsto> progress))"
    unfolding p' by simp
  then show ?thesis
  proof
    assume "blob_name \<in> run_root_blobs run"
    with p0 show ?thesis by simp
  next
    assume "blob_name \<in> rewrite_progress_blobs (rewrite_map(key \<mapsto> progress))"
    from rewrite_progress_blobs_update[OF this] show ?thesis
    proof
      assume "blob_name \<in> rewrite_progress_blobs rewrite_map"
      with p0 show ?thesis by simp
    next
      assume "blob_name \<in> shard_progress_blobs progress"
      with progress_blobs rewrite_progress_blobs_member[where rewrite_map=rewrite_map and key=key and progress="Shard_read names history", OF read] p0 show ?thesis by auto
    qed
  qed
next
  fix targets expected
  assume "delete_start targets expected local shared local' shared'"
  with assms(3,4) show ?thesis by (auto simp: delete_start_def)
next
  fix new_data expected
  assume "delete_send_write_index_gen new_data expected local shared local' shared'"
  with assms(2,3,4) show ?thesis
    by (auto simp: delete_send_write_index_gen_def dest: rewrite_removal_blobs_progress[THEN subsetD])
next
  fix new_generation preserved
  assume "delete_receive_published new_generation preserved local shared local' shared'"
  with assms(2,3,4) show ?thesis by (auto simp: delete_receive_published_def)
next
  fix new_generation shard_gens
  assume "delete_report_done new_generation shard_gens local shared local' shared'"
  with assms(2,3,4) show ?thesis by (auto simp: delete_report_done_def)
next
  fix blobs containers
  assume "delete_emit_removal_list blobs containers local shared local' shared'"
  with assms(3,4) show ?thesis by (auto simp: delete_emit_removal_list_def)
qed

lemma delete_step_listed_start:
  assumes "delete_step None shared event (Some position') shared'"
  shows "delete_position_listed position' = {}"
  using assms
  by (auto simp: delete_step_def delete_list_root_blobs_def delete_read_old_data_def
      delete_list_index_containers_def delete_list_shard_def delete_read_shard_generation_def
      delete_write_shard_generation_def delete_start_def delete_send_write_index_gen_def
      delete_receive_published_def delete_report_done_def delete_emit_removal_list_def)

lemma metadata_held_not_deleting:
  assumes "system_guarantee sys" and "link_finalize_slot sys"
    and "write_task (system_sip sys) = Write_deleting expected"
    and "metadata_held sys snapshot_id" and "snapshot_id \<in> entry_snapshots (system_sip sys)"
  shows False
proof -
  from assms(1) have exclusion: "exclusion (system_sip sys)"
    by (simp add: system_guarantee_def sip_guarantee_def)
  from assms(4) show False unfolding metadata_held_def
  proof (elim disjE exE conjE)
    fix position
    assume position: "system_finalize sys = Some position"
      and snap: "finalize_position_snapshot position = snapshot_id"
    from assms(2) position have slot: "if finalize_position_emitting position
        then finalize_position_snapshot position \<notin> entry_snapshots (system_sip sys)
        else \<exists>expected. write_task (system_sip sys)
                      = Write_finalizing (finalize_position_snapshot position) expected"
      by (simp add: link_finalize_slot_def)
    show False
    proof (cases "finalize_position_emitting position")
      case True
      with slot snap assms(5) show False by simp
    next
      case False
      with slot assms(3) show False by auto
    qed
  next
    assume "orphans_held sys snapshot_id"
    then have "\<not> executing_deletion (deletions (system_sip sys))"
      by (simp add: orphans_held_def pending_entry_def)
    moreover from exclusion assms(3) have "executing_deletion (deletions (system_sip sys))"
      by (simp add: exclusion_def write_slot_exclusion_def)
    ultimately show False by blast
  qed
qed

text \<open>
  While a delete holds the write slot, a blob named after a snapshot that is present is the blob of
  a snapshot that has no entry: nothing finalizes (the slot is the delete's), and no shard snapshot of
  an entry has started (they are queued behind the delete).
\<close>

lemma present_blob_dead:
  assumes "system_guarantee sys" and "snapshot_links sys"
    and "write_task (system_sip sys) = Write_deleting expected"
    and "system_store (system_common sys) blob_name \<noteq> None"
    and "blob_derived_snapshot blob_name = Some snapshot_id"
  shows "snapshot_id \<in> system_created sys \<and> snapshot_id \<notin> entry_snapshots (system_sip sys)"
proof -
  from assms(2) have store: "link_store sys" and finalize_slot: "link_finalize_slot sys"
    by (simp_all add: snapshot_links_def)
  from assms(1) have queued: "executing_queued (system_sip sys)" and
    exclusion: "exclusion (system_sip sys)"
    by (simp_all add: system_guarantee_def sip_guarantee_def)
  from exclusion assms(3) have executing: "executing_deletion (deletions (system_sip sys))"
    by (simp add: exclusion_def write_slot_exclusion_def)
  show ?thesis
  proof (cases blob_name)
    case (Snapshot_info_blob other)
    with assms(5) have named: "other = snapshot_id" by simp
    from store assms(4) Snapshot_info_blob named have link: "snapshot_id \<in> system_created sys
                                                             \<and> (snapshot_id \<in> entry_snapshots (system_sip sys)
                                                                 \<longrightarrow> metadata_held sys snapshot_id)"
      unfolding link_store_def by blast
    show ?thesis
    proof (intro conjI notI)
      from link show "snapshot_id \<in> system_created sys" by simp
    next
      assume member: "snapshot_id \<in> entry_snapshots (system_sip sys)"
      with link have "metadata_held sys snapshot_id" by blast
      from metadata_held_not_deleting[OF assms(1) finalize_slot assms(3) this member]
      show False .
    qed
  next
    case (Global_metadata_blob other)
    with assms(5) have named: "other = snapshot_id" by simp
    from store assms(4) Global_metadata_blob named
    have link: "snapshot_id \<in> system_created sys
                \<and> (snapshot_id \<in> entry_snapshots (system_sip sys) \<longrightarrow> metadata_held sys snapshot_id)"
      unfolding link_store_def by blast
    show ?thesis
    proof (intro conjI notI)
      from link show "snapshot_id \<in> system_created sys" by simp
    next
      assume member: "snapshot_id \<in> entry_snapshots (system_sip sys)"
      with link have "metadata_held sys snapshot_id" by blast
      from metadata_held_not_deleting[OF assms(1) finalize_slot assms(3) this member]
      show False .
    qed
  next
    case (Shard_snapshot_blob index shard other)
    with assms(5) have named: "other = snapshot_id" by simp
    from store assms(4) Shard_snapshot_blob named have link: "snapshot_id \<in> system_created sys
                                                              \<and> (\<forall>entry \<in> set (entries (system_sip sys)). snapshot entry = snapshot_id
                                                                   \<longrightarrow> nonqueued entry (index, shard))"
      unfolding link_store_def by blast
    show ?thesis
    proof (intro conjI notI)
      from link show "snapshot_id \<in> system_created sys" by simp
    next
      assume "snapshot_id \<in> entry_snapshots (system_sip sys)"
      then obtain entry where "entry \<in> set (entries (system_sip sys))" "snapshot entry = snapshot_id"
        by (auto simp: entry_snapshots_def)
      with link have "nonqueued entry (index, shard)" by blast
      then obtain status where "shards entry (index, shard) = Some status" "status \<noteq> Shard_Snapshot_Status.Shard_queued"
        by (auto simp: nonqueued_def)
      with queued executing \<open>entry \<in> _\<close> show False by (auto simp: executing_queued_def)
    qed
  qed (use assms(5) in auto)
qed

definition live_delete_listed :: "system \<Rightarrow> bool"
  where "live_delete_listed sys =
    (\<forall>position. system_delete sys = Some position
       \<longrightarrow> (\<forall>blob_name \<in> delete_position_listed position. \<forall>snapshot_id.
              blob_derived_snapshot blob_name = Some snapshot_id
              \<longrightarrow> snapshot_id \<in> system_created sys \<and> snapshot_id \<notin> entry_snapshots (system_sip sys)))"

lemma live_delete_listed_initial:
  assumes "system_initial sys"
  shows "live_delete_listed sys"
  using assms by (simp add: live_delete_listed_def system_initial_def delete_initial_def)

lemma live_delete_listed_delete_step:
  assumes "system_guarantee sys" and "snapshot_links sys" and "live_delete_listed sys"
    and "delete_step
             (system_delete sys)
             (delete_view (system_common sys))
             event
             delete_after
             shared1"
    and "delete_after = Some position'"
  shows "\<forall>blob_name \<in> delete_position_listed position'. \<forall>snapshot_id.
           blob_derived_snapshot blob_name = Some snapshot_id
           \<longrightarrow> snapshot_id \<in> system_created sys \<and> snapshot_id \<notin> entry_snapshots (system_sip sys)"
proof (cases "system_delete sys")
  case None
  from assms(4,5) None delete_step_listed_start show ?thesis by auto
next
  case (Some position)
  show ?thesis
  proof (intro ballI allI impI)
    fix blob_name snapshot_id
    assume member: "blob_name \<in> delete_position_listed position'"
      and derived: "blob_derived_snapshot blob_name = Some snapshot_id"
    from delete_step_listed[OF assms(4)[unfolded Some] refl assms(5) member]
    show
      "snapshot_id \<in> system_created sys \<and> snapshot_id \<notin> entry_snapshots (system_sip sys)"
    proof
      assume "blob_name \<in> delete_position_listed position"
      with assms(3) Some derived show ?thesis by (auto simp: live_delete_listed_def)
    next
      assume "delete_store (delete_view (system_common sys)) blob_name \<noteq> None
              \<and> \<not> delete_position_emitting position"
      then have present: "system_store (system_common sys) blob_name \<noteq> None"
        and not_emitting: "\<not> delete_position_emitting position" by (auto simp: delete_view_def)
      from assms(2) have slot: "link_delete_slot sys" by (simp add: snapshot_links_def)
      from slot Some not_emitting obtain expected where
        "write_task (system_sip sys) = Write_deleting expected" by (auto simp: link_delete_slot_def)
      from present_blob_dead[OF assms(1,2) this present derived]
      show ?thesis .
    qed
  qed
qed

lemma live_delete_listed_step:
  assumes "system_guarantee sys" and "snapshot_links sys" and "live_delete_listed sys"
    and "system_step participants sys sys'"
  shows "live_delete_listed sys'"
proof -
  have inherit: "\<And>snapshot_id. snapshot_id \<in> system_created sys
                               \<and> snapshot_id \<notin> entry_snapshots (system_sip sys)
      \<Longrightarrow> snapshot_id \<in> system_created sys' \<and> snapshot_id \<notin> entry_snapshots (system_sip sys')"
  proof -
    fix snapshot_id
    assume "snapshot_id \<in> system_created sys \<and> snapshot_id \<notin> entry_snapshots (system_sip sys)"
    moreover from system_step_sip_events[OF assms(4)] have "system_created sys \<subseteq> system_created sys'"
      by auto
    ultimately show "snapshot_id \<in> system_created sys'
                     \<and> snapshot_id \<notin> entry_snapshots (system_sip sys')"
      using step_entry_snapshots[OF _ _ assms(4), of snapshot_id] by blast
  qed
  show ?thesis
    unfolding live_delete_listed_def
  proof (intro allI impI ballI)
    fix position' blob_name snapshot_id
    assume new: "system_delete sys' = Some position'"
      and member: "blob_name \<in> delete_position_listed position'"
      and derived: "blob_derived_snapshot blob_name = Some snapshot_id"
    have before: "snapshot_id \<in> system_created sys \<and> snapshot_id \<notin> entry_snapshots (system_sip sys)"
    proof (cases "Delete_component \<in> participants")
      case False
      with assms(4) new have "system_delete sys = Some position'" using system_step_frame_locals by auto
      with assms(3) member derived show ?thesis by (auto simp: live_delete_listed_def)
    next
      case True
      from assms(4) True new show ?thesis
      proof (cases rule: system_step.cases)
        case (delete_alone delete_after shared_after)
        with new have "delete_after = Some position'" by simp
        from live_delete_listed_delete_step[OF assms(1,2,3) _ this] delete_alone member derived
        show ?thesis
          by blast
      next
        case (root_request_delete request delete_after root_after)
        with new have "delete_after = Some position'" by simp
        from live_delete_listed_delete_step[OF assms(1,2,3) _ this] root_request_delete member derived
        show ?thesis by blast
      next
        case (root_publish_delete publish_generation root_after shared_after publish_run publish_rewrite publish_data delete_after publish_sip)
        with new have "delete_after = Some position'" by simp
        from live_delete_listed_delete_step[OF assms(1,2,3) _ this] root_publish_delete member derived
        show ?thesis by blast
      next
        case (delete_request request sip_after delete_after)
        with new have "delete_after = Some position'" by simp
        from live_delete_listed_delete_step[OF assms(1,2,3) _ this] delete_request member derived
        show ?thesis by blast
      next
        case (delete_report reported_generation reported_shards delete_after sip_after)
        with new have "delete_after = Some position'" by simp
        from live_delete_listed_delete_step[OF assms(1,2,3) _ this] delete_report member derived
        show ?thesis by blast
      next
        case (delete_list request delete_after removal_after)
        with new show ?thesis by (auto simp: delete_step_def delete_emit_removal_list_def)
      next
        case (delete_write_failed key delete_after shared_after sip_after)
        with new have "delete_after = Some position'" by simp
        with dc_g3_failed_delete_ends[OF delete_write_failed(2)]
        show ?thesis by simp
      next
        case (root_fail_answer_delete root_after run rewrite_map new_data delete_after sip_after)
        with new have "delete_after = Some position'" by simp
        with delete_fault_step_publish_failed[OF root_fail_answer_delete(4)]
        show ?thesis by simp
      qed auto
    qed
    from inherit[OF before] show "snapshot_id \<in> system_created sys'
                                  \<and> snapshot_id \<notin> entry_snapshots (system_sip sys')" .
  qed
qed


subsection \<open>A shard that is active stays active until its result\<close>

text \<open>
  An entry whose shard is active (@{text Shard_init}) keeps it, and its snapshot stays an entry,
  until the master takes the result of that shard.
\<close>

definition has_active :: "snapshot_entry \<Rightarrow> shard_key \<Rightarrow> bool"
  where "has_active entry key = (\<exists>generation. shards entry key = Some (Shard_Snapshot_Status.Shard_init generation))"

lemma hand_over_shard_active:
  "entry \<in> set entries_list \<Longrightarrow> has_active entry key
    \<Longrightarrow> \<exists>entry' \<in> set (hand_over_shard other shard_generation entries_list).
          snapshot entry' = snapshot entry \<and> has_active entry' key"
proof (induct entries_list)
  case Nil
  then show ?case by simp
next
  case (Cons first rest)
  show ?case
  proof (cases "shards first other = Some Shard_Snapshot_Status.Shard_queued")
    case True
    show ?thesis
    proof (cases "entry = first")
      case True': True
      with Cons.prems show ?thesis by (auto simp: has_active_def split: if_splits intro!: bexI[of _ entry])
    next
      case False
      with Cons.prems have "entry \<in> set rest" by auto
      with True Cons.prems show ?thesis by (auto simp: has_active_def)
    qed
  next
    case False
    with Cons show ?thesis by (auto simp: has_active_def)
  qed
qed

lemma start_queued_shards_active:
  "entry \<in> set entries_list \<Longrightarrow> has_active entry key
    \<Longrightarrow> \<exists>entry' \<in> set (start_queued_shards start_generation started entries_list).
          snapshot entry' = snapshot entry \<and> has_active entry' key"
proof (induct entries_list arbitrary: started)
  case Nil
  then show ?case by simp
next
  case (Cons first rest)
  show ?case
  proof (cases "entry = first")
    case True
    with Cons.prems show ?thesis
      by (auto simp: has_active_def Let_def intro!: bexI[of _ "first\<lparr>shards := \<lambda>key. if shards first key = Some Shard_Snapshot_Status.Shard_queued
                                                                                        \<and> key \<notin> started then Some (Shard_Snapshot_Status.Shard_init (start_generation key)) else shards first key\<rparr>"])
  next
    case False
    with Cons.prems have "entry \<in> set rest" by auto
    from Cons.hyps[OF this Cons.prems(2)] show ?thesis by (auto simp: Let_def)
  qed
qed

lemma rebase_entries_active:
  "entry \<in> set entries_list \<Longrightarrow> has_active entry key
    \<Longrightarrow> \<exists>entry' \<in> set (rebase_entries old_gen new_gen entries_list).
          snapshot entry' = snapshot entry \<and> has_active entry' key"
  by (auto simp: rebase_entries_def has_active_def split: if_splits intro!: bexI[of _ "if repository_state_id entry = old_gen then entry\<lparr>repository_state_id := new_gen\<rparr> else entry"])

lemma sip_step_active_stays:
  assumes "sip_step state event state'" and "entry \<in> set (entries state)" and "has_active entry key"
  shows "(\<exists>entry' \<in> set (entries state'). snapshot entry' = snapshot entry \<and> has_active entry' key)
         \<or> (\<exists>outcome. event = Some (Receive_shard_result (Shard_snapshot_result
                                                              (snapshot entry)
                                                              (fst key)
                                                              (snd key)
                                                              outcome)))"
  using assms(1)
proof (cases rule: sip_step.cases)
  case (update_shard_snapshot_status snapshot_id index shard generation before entry0 after previous)
  from assms(2) update_shard_snapshot_status have "entry \<in> set before
                                                   \<or> entry = entry0
                                                   \<or> entry \<in> set after"
    by auto
  then show ?thesis
  proof (elim disjE)
    assume "entry \<in> set before"
    with update_shard_snapshot_status show ?thesis
      using assms(3) by (auto intro!: bexI[of _ entry])
  next
    assume "entry = entry0"
    show ?thesis
    proof (cases "key = (index, shard)")
      case True
      with update_shard_snapshot_status \<open>entry = entry0\<close>
      show ?thesis by auto
    next
      case False
      with update_shard_snapshot_status \<open>entry = entry0\<close> assms(3)
      show ?thesis
        by (auto simp: has_active_def intro!: bexI[of _ "entry\<lparr>shards := (shards entry)((index, shard) \<mapsto> Shard_Snapshot_Status.Shard_success generation)\<rparr>"])
    qed
  next
    assume "entry \<in> set after"
    from hand_over_shard_active[OF this assms(3), of "(index, shard)" generation] update_shard_snapshot_status
    show ?thesis by auto
  qed
next
  case (update_shard_snapshot_failed snapshot_id index shard before entry0 after previous)
  from assms(2) update_shard_snapshot_failed have "entry \<in> set before
                                                   \<or> entry = entry0
                                                   \<or> entry \<in> set after"
    by auto
  then show ?thesis
  proof (elim disjE)
    assume "entry \<in> set before"
    with update_shard_snapshot_failed show ?thesis
      using assms(3) by (auto intro!: bexI[of _ entry])
  next
    assume "entry = entry0"
    show ?thesis
    proof (cases "key = (index, shard)")
      case True
      with update_shard_snapshot_failed \<open>entry = entry0\<close>
      show ?thesis by auto
    next
      case False
      with update_shard_snapshot_failed \<open>entry = entry0\<close> assms(3)
      show ?thesis
        by (auto simp: has_active_def intro!: bexI[of _ "entry\<lparr>shards := (shards entry)((index, shard) \<mapsto> Shard_failed)\<rparr>"])
    qed
  next
    assume "entry \<in> set after"
    from hand_over_shard_active[OF this assms(3), of "(index, shard)" previous] update_shard_snapshot_failed
    show ?thesis by auto
  qed
next
  case (mark_shard_missing before entry0 after index shard)
  from assms(2) mark_shard_missing have "entry \<in> set before
                                         \<or> entry = entry0
                                         \<or> entry \<in> set after"
    by auto
  then show ?thesis
  proof (elim disjE)
    assume "entry \<in> set before"
    with mark_shard_missing show ?thesis
      using assms(3) by (auto intro!: bexI[of _ entry])
  next
    assume "entry = entry0"
    show ?thesis
    proof (cases "key = (index, shard)")
      case True
      with mark_shard_missing \<open>entry = entry0\<close> assms(3)
      show ?thesis by (auto simp: has_active_def)
    next
      case False
      with mark_shard_missing \<open>entry = entry0\<close> assms(3)
      show ?thesis
        by (auto simp: has_active_def intro!: bexI[of _ "entry\<lparr>shards := (shards entry)((index, shard) \<mapsto> Shard_missing)\<rparr>"])
    qed
  next
    assume "entry \<in> set after"
    with mark_shard_missing assms(3) show ?thesis by (auto intro!: bexI[of _ entry])
  qed
next
  case (finalize_snapshot_done snapshot_id generation before entry0 after)
  from assms(2) finalize_snapshot_done have member: "entry \<in> set before
                                                     \<or> entry = entry0
                                                     \<or> entry \<in> set after"
    by auto
  have "entry \<noteq> entry0"
  proof
    assume "entry = entry0"
    from finalize_snapshot_done have comp: "completed entry0" by blast
    with \<open>entry = entry0\<close> assms(3) show False unfolding has_active_def using completed_not_init[OF comp] by blast
  qed
  with member have "entry \<in> set before \<or> entry \<in> set after" by blast
  then have mid: "\<exists>mid \<in> set (map (rewrite_generations entry0) before @ after).
        snapshot mid = snapshot entry \<and> has_active mid key"
  proof
    assume "entry \<in> set before"
    then have mem: "rewrite_generations entry0 entry \<in> set (map (rewrite_generations entry0) before @ after)"
      by auto
    have act: "has_active (rewrite_generations entry0 entry) key"
      using assms(3) rewrite_generations_active(2)[of entry0 entry key] by (auto simp: has_active_def)
    show ?thesis by (rule bexI[OF _ mem]) (simp add: rewrite_generations_snapshot act)
  next
    assume "entry \<in> set after"
    with assms(3) show ?thesis by (auto intro!: bexI[of _ entry])
  qed
  then obtain mid where m: "mid \<in> set (map (rewrite_generations entry0) before @ after)"
    "snapshot mid = snapshot entry" "has_active mid key" by blast
  from rebase_entries_active[OF m(1) m(3), of "safe_generation state" generation] obtain entry' where
    e': "entry' \<in> set (rebase_entries
                           (safe_generation state)
                           generation
                           (map (rewrite_generations entry0) before @ after))"
    "snapshot entry' = snapshot mid" "has_active entry' key" by blast
  have ent: "entries state' = rebase_entries
                                  (safe_generation state)
                                  generation
                                  (map (rewrite_generations entry0) before @ after)"
    by (simp add: finalize_snapshot_done finalize_snapshot_state_def Let_def)
  show ?thesis
    using e' m(2) ent by (auto intro!: disjI1 bexI[of _ entry'])
  next
  case (finalize_snapshot_failed snapshot_id expected before entry0 after)
  from assms(2) finalize_snapshot_failed have member: "entry \<in> set before
                                                       \<or> entry = entry0
                                                       \<or> entry \<in> set after"
    by auto
  have "entry \<noteq> entry0"
  proof
    assume "entry = entry0"
    from finalize_snapshot_failed have comp: "completed entry0" by blast
    with \<open>entry = entry0\<close> assms(3) show False unfolding has_active_def using completed_not_init[OF comp] by blast
  qed
  with member have "entry \<in> set before \<or> entry \<in> set after" by blast
  then have mid: "\<exists>mid \<in> set (map (rewrite_generations entry0) before @ after).
        snapshot mid = snapshot entry \<and> has_active mid key"
  proof
    assume "entry \<in> set before"
    then have mem: "rewrite_generations entry0 entry \<in> set (map (rewrite_generations entry0) before @ after)"
      by auto
    have act: "has_active (rewrite_generations entry0 entry) key"
      using assms(3) rewrite_generations_active(2)[of entry0 entry key] by (auto simp: has_active_def)
    show ?thesis by (rule bexI[OF _ mem]) (simp add: rewrite_generations_snapshot act)
  next
    assume "entry \<in> set after"
    with assms(3) show ?thesis by (auto intro!: bexI[of _ entry])
  qed
  then obtain mid where m: "mid \<in> set (map (rewrite_generations entry0) before @ after)"
    "snapshot mid = snapshot entry" "has_active mid key" by blast
  from rebase_entries_active[OF m(1) m(3), of "safe_generation state" "safe_generation state"] obtain entry' where
    e': "entry' \<in> set (rebase_entries
                           (safe_generation state)
                           (safe_generation state)
                           (map (rewrite_generations entry0) before @ after))"
    "snapshot entry' = snapshot mid" "has_active entry' key" by blast
  have ent: "entries state' = rebase_entries
                                  (safe_generation state)
                                  (safe_generation state)
                                  (map (rewrite_generations entry0) before @ after)"
    by (simp add: finalize_snapshot_failed finalize_snapshot_state_def Let_def)
  show ?thesis
    using e' m(2) ent by (auto intro!: disjI1 bexI[of _ entry'])
next
  case (publish_delete_snapshots generation new_shard_generations)
  from rebase_entries_active[OF assms(2,3), of "safe_generation state" generation] publish_delete_snapshots
  show ?thesis
    by (auto simp: publish_delete_state_def Let_def)
next
  case (finish_delete_snapshots generation before deletion after)
  from start_queued_shards_active[OF assms(2,3), of "inflight_generation (repository_shard_generations state) (entries state)" "{}"]
    finish_delete_snapshots
  show ?thesis
    by (auto simp: finish_delete_state_def fail_delete_state_def Let_def)
  next
  case (finish_delete_failed expected before deletion after)
  from start_queued_shards_active[OF assms(2,3), of "inflight_generation (repository_shard_generations state) (entries state)" "{}"]
    finish_delete_failed
  show ?thesis
    by (auto simp: fail_delete_state_def Let_def)
next
  case (resolve_safe_generation generation)
  from rebase_entries_active[OF assms(2,3), of "safe_generation state" generation] resolve_safe_generation
  show ?thesis
    by auto
next
  case (delete_snapshots_add_to_waiting targets before deletion after)
  from assms(3) obtain generation where "shards entry key = Some (Shard_Snapshot_Status.Shard_init generation)"
    by (auto simp: has_active_def)
  from abort_entries_init[OF assms(2) this, of targets] delete_snapshots_add_to_waiting
  show ?thesis
    by (auto simp: has_active_def)
next
  case (delete_snapshots_new_entry targets)
  from assms(3) obtain generation where "shards entry key = Some (Shard_Snapshot_Status.Shard_init generation)"
    by (auto simp: has_active_def)
  from abort_entries_init[OF assms(2) this, of targets] delete_snapshots_new_entry
  show ?thesis
    by (auto simp: has_active_def)
next
  case (delete_snapshots_aborted_only targets)
  from assms(3) obtain generation where "shards entry key = Some (Shard_Snapshot_Status.Shard_init generation)"
    by (auto simp: has_active_def)
  from abort_entries_init[OF assms(2) this, of targets] delete_snapshots_aborted_only
  show ?thesis
    by (auto simp: has_active_def)
qed (use assms(2,3) in \<open>auto intro!: bexI[of _ entry]\<close>)

lemma system_snapshot_statuses_new:
  assumes "system_step participants sys sys'"
    and "status \<in> system_snapshot_statuses (system_common sys')" and "status \<notin> system_snapshot_statuses (system_common sys)"
    and "\<forall>snapshot_id source_id index shard. status \<noteq> Clone_shard_status
                                                          snapshot_id
                                                          source_id
                                                          index
                                                          shard"
  shows "\<exists>entry index shard previous. entry \<in> set (entries (system_sip sys))
                                      \<and> shards entry (index, shard) = Some (Shard_Snapshot_Status.Shard_init previous)
                                      \<and> status = Init_shard_snapshot_status
                                                     (snapshot entry)
                                                     index
                                                     shard
                                                     previous
                                      \<and> system_sip sys' = system_sip sys"
  using assms(1)
proof (cases rule: system_step.cases)
  case (publish_snapshot_statuses snapshot_status_entry snapshot_status_index snapshot_status_shard snapshot_status_previous)
  with assms(2,3,4) show ?thesis by (auto simp: publish_statuses_def split: option.splits)
next
  case (shard_alone shard_after shared_after)
  from shard_alone have step: "shard_snapshotter_step
                                   (system_shard sys)
                                   (shard_view (system_common sys))
                                   None
                                   shard_after
                                   shared_after"
    and eq: "sys' = sys\<lparr>
      system_shard  := shard_after,
      system_common := shard_inject shared_after (system_common sys)
    \<rparr>"
    by blast+
  from step_frame[OF step] assms(2,3) eq show ?thesis by (auto simp: shard_inject_def shard_view_def)
next
  case (shard_result result shard_after shared_after sip_after)
  from shard_result have step: "shard_snapshotter_step
                                    (system_shard sys)
                                    (shard_view (system_common sys))
                                    (Some result)
                                    shard_after
                                    shared_after"
    and eq: "sys' = sys\<lparr>
      system_sip    := sip_after,
      system_shard  := shard_after,
      system_common := shard_inject shared_after (system_common sys)
    \<rparr>"
    by blast+
  from step_frame[OF step] assms(2,3) eq show ?thesis by (auto simp: shard_inject_def shard_view_def)
qed (use assms(2,3) in \<open>auto simp: root_inject_def finalize_inject_def delete_inject_def
       removal_inject_def restore_inject_def\<close>)

lemma shard_result_removes_snapshot_statuses:
  assumes "shard_snapshotter_step
               records
               shared
               (Some (Shard_snapshot_result snapshot_id index shard outcome))
               records'
               shared'"
  shows "\<And>previous. Init_shard_snapshot_status snapshot_id index shard previous \<notin> shard_snapshot_statuses shared'"
  using assms
  by (auto simp: shard_snapshotter_step_def report_shard_result_def fail_shard_snapshot_def fail_read_history_def fail_write_generation_def fail_upload_data_def fail_write_shard_level_snapshot_blob_def abandon_shard_snapshot_def answer_shard_status_def
      start_shard_clone_def write_clone_snapshot_blob_def write_clone_generation_blob_def
      fail_write_clone_snapshot_blob_def fail_write_clone_generation_blob_def)

end
