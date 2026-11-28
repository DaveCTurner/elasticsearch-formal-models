theory System_Snapshot_Links
  imports System_Discharge
begin

section \<open>The links from the master's entries to the store\<close>

text \<open>
  The clauses of the live set that name a snapshot need to know which snapshots exist and where
  their blobs come from. They are links between the master's entries, the markers it publishes, the
  shard snapshots in flight, the finalize and the store, each preserved by every step of the system.
\<close>

text \<open>The snapshot id that a blob name is derived from, for the names that are not UUID names.\<close>

primrec blob_derived_snapshot :: "blob_name \<Rightarrow> snapshot_id option"
  where "blob_derived_snapshot (Index_generation_blob blob_generation) = None"
  | "blob_derived_snapshot (Snapshot_info_blob snapshot_id) = Some snapshot_id"
  | "blob_derived_snapshot (Global_metadata_blob snapshot_id) = Some snapshot_id"
  | "blob_derived_snapshot (Index_metadata_blob index uuid) = None"
  | "blob_derived_snapshot (Shard_generation_blob index shard uuid) = None"
  | "blob_derived_snapshot (Shard_snapshot_blob index shard snapshot_id) = Some snapshot_id"
  | "blob_derived_snapshot (Data_blob index shard uuid) = None"

text \<open>The snapshot ids of the entries of the master.\<close>

definition entry_snapshots :: "sip_state \<Rightarrow> snapshot_id set"
  where "entry_snapshots state = snapshot ` set (entries state)"

subsection \<open>The entries of the master name only snapshots that a create has used\<close>

text \<open>
  A step of the master adds a snapshot id to its entries only for a create, and the create takes an id
  that is outside @{text system_created} and adds it (the rule @{text sip_alone}). So the ids of the
  entries are always among the created ones.
\<close>

lemma start_queued_shards_snapshots:
  "map snapshot (start_queued_shards start_generation started entries_list) = map snapshot entries_list"
  by (induct entries_list arbitrary: started) (simp_all add: Let_def)

lemma hand_over_shard_snapshots:
  "map snapshot (hand_over_shard key shard_generation entries_list) = map snapshot entries_list"
  by (induct entries_list) simp_all

lemma entry_snapshots_map: "entry_snapshots state = set (map snapshot (entries state))"
  by (simp add: entry_snapshots_def)

lemma rebase_entries_snapshots: "map snapshot (rebase_entries old_gen new_gen entries_list) = map snapshot entries_list"
  by (simp add: rebase_entries_def comp_def)

lemma rewrite_generations_snapshot: "snapshot (rewrite_generations finished entry) = snapshot entry"
  by (simp add: rewrite_generations_def)

lemma sip_step_entry_snapshots:
  assumes "sip_step state event state'"
  shows "entry_snapshots state' \<subseteq> entry_snapshots state
         \<union> (case event of Some (Create_snapshot snapshot_id keys) \<Rightarrow> {snapshot_id} | _ \<Rightarrow> {})"
  using assms
proof (cases rule: sip_step.cases)
  case (create_snapshot snapshot_id keys)
  then show ?thesis by (auto simp: entry_snapshots_map)
next
  case (update_shard_snapshot_status snapshot_id index shard generation before entry after previous)
  then show ?thesis
    by (auto simp: entry_snapshots_map hand_over_shard_snapshots[of _ _ after]
        hand_over_shard_snapshots[of _ _ "[]"])
next
  case (finalize_snapshot_done snapshot_id generation before entry after)
  then show ?thesis
    by (auto simp: entry_snapshots_map finalize_snapshot_state_def Let_def rebase_entries_snapshots
        rewrite_generations_snapshot comp_def)
next
  case (finish_delete_snapshots generation new_shard_generations before deletion after)
  then show ?thesis
    by (auto simp: entry_snapshots_map finish_delete_state_def Let_def rebase_entries_snapshots
        start_queued_shards_snapshots)
qed (auto simp: entry_snapshots_map)

definition live_entries_created :: "system \<Rightarrow> bool"
  where "live_entries_created sys = (entry_snapshots (system_sip sys) \<subseteq> system_created sys)"

lemma live_entries_created_initial:
  assumes "system_initial sys"
  shows "live_entries_created sys"
  using assms
  by (simp add: live_entries_created_def entry_snapshots_def system_initial_def sip_initial_def
      initial_sip_state_def)

lemma system_step_sip_created:
  assumes "system_step participants sys sys'"
  shows "(system_sip sys' = system_sip sys \<and> system_created sys' = system_created sys)
         \<or> (\<exists>event. sip_step (system_sip sys) event (system_sip sys')
                    \<and> system_created sys' = system_created sys \<union> event_snapshots event)"
  using assms by (cases rule: system_step.cases) (auto simp: event_snapshots_def)

lemma live_entries_created_step:
  assumes "live_entries_created sys" and "system_step participants sys sys'"
  shows "live_entries_created sys'"
  using system_step_sip_created[OF assms(2)]
proof
  assume "system_sip sys' = system_sip sys \<and> system_created sys' = system_created sys"
  with assms(1) show ?thesis by (simp add: live_entries_created_def)
next
  assume "\<exists>event. sip_step (system_sip sys) event (system_sip sys')
                  \<and> system_created sys' = system_created sys \<union> event_snapshots event"
  then obtain event where step: "sip_step (system_sip sys) event (system_sip sys')"
    and created: "system_created sys' = system_created sys \<union> event_snapshots event" by blast
  from sip_step_entry_snapshots[OF step] assms(1) created
  show ?thesis
    by (auto simp: live_entries_created_def event_snapshots_def split: option.splits sip_event.splits)
qed

subsection \<open>A shard that has started stays started\<close>

text \<open>
  A shard of an entry is started or done (not queued) from the moment it leaves the queue, and the
  entries of a step are the entries before with the same ids, apart from the entry of a create.
\<close>

definition nonqueued :: "snapshot_entry \<Rightarrow> shard_key \<Rightarrow> bool"
  where "nonqueued entry key = (\<exists>status. shards entry key = Some status
                                         \<and> status \<noteq> Snapshots_In_Progress.Shard_queued)"

definition entry_grows :: "snapshot_entry \<Rightarrow> snapshot_entry \<Rightarrow> bool"
  where "entry_grows entry entry' =
    (snapshot entry' = snapshot entry
     \<and> (\<forall>key. nonqueued entry key \<longrightarrow> nonqueued entry' key)
     \<and> (\<forall>key. shards entry' key \<noteq> None \<longrightarrow> shards entry key \<noteq> None))"

lemma entry_grows_refl: "entry_grows entry entry"
  by (simp add: entry_grows_def)

lemma entry_grows_in: "entry \<in> set entries_list \<Longrightarrow> \<exists>other \<in> set entries_list. entry_grows other entry"
  by (auto intro: bexI[of _ entry] simp: entry_grows_refl)

lemma hand_over_shard_grows:
  "entry' \<in> set (hand_over_shard key shard_generation entries_list)
    \<Longrightarrow> \<exists>entry \<in> set entries_list. entry_grows entry entry'"
proof (induct entries_list)
  case Nil
  then show ?case by simp
next
  case (Cons first rest)
  show ?case
  proof (cases "shards first key = Some Snapshots_In_Progress.Shard_queued")
    case True
    with Cons.prems show ?thesis
      by (auto simp: entry_grows_def nonqueued_def split: if_splits)
  next
    case False
    with Cons.prems have "entry' = first \<or> entry' \<in> set (hand_over_shard key shard_generation rest)"
      by simp
    then show ?thesis
    proof
      assume "entry' = first"
      then show ?thesis by (auto intro: bexI[of _ first] simp: entry_grows_refl)
    next
      assume "entry' \<in> set (hand_over_shard key shard_generation rest)"
      from Cons.hyps[OF this] show ?thesis by auto
    qed
  qed
qed

lemma start_queued_shards_grows:
  "entry' \<in> set (start_queued_shards start_generation started entries_list)
    \<Longrightarrow> \<exists>entry \<in> set entries_list. entry_grows entry entry'"
proof (induct entries_list arbitrary: started)
  case Nil
  then show ?case by simp
next
  case (Cons first rest)
  from Cons.prems have "entry' = first\<lparr>shards := \<lambda>key. if shards first key = Some Snapshots_In_Progress.Shard_queued
                                                          \<and> key \<notin> started
                                  then Some (Snapshots_In_Progress.Shard_init (start_generation key)) else shards first key\<rparr>
                        \<or> entry' \<in> set (start_queued_shards
                                            start_generation
                                            (started \<union> {key. shards first key = Some Snapshots_In_Progress.Shard_queued
                                                        \<and> key \<notin> started})
                                            rest)"
    by (auto simp: Let_def)
  then show ?case
  proof
    assume "entry' = first\<lparr>shards := \<lambda>key. if shards first key = Some Snapshots_In_Progress.Shard_queued
                                              \<and> key \<notin> started
                                  then Some (Snapshots_In_Progress.Shard_init (start_generation key)) else shards first key\<rparr>"
    then show ?thesis by (auto simp: entry_grows_def nonqueued_def intro!: bexI[of _ first])
  next
    assume "entry' \<in> set (start_queued_shards
                              start_generation
                              (started \<union> {key. shards first key = Some Snapshots_In_Progress.Shard_queued
                                          \<and> key \<notin> started})
                              rest)"
    from Cons.hyps[OF this] show ?thesis by auto
  qed
qed

lemma rebase_entries_grows:
  "entry' \<in> set (rebase_entries old_gen new_gen entries_list)
    \<Longrightarrow> \<exists>entry \<in> set entries_list. entry_grows entry entry'"
  by (auto simp: rebase_entries_def entry_grows_def nonqueued_def split: if_splits)

lemma rewrite_generations_grows: "entry_grows entry (rewrite_generations finished entry)"
proof -
  have nonq: "\<And>key. nonqueued entry key \<Longrightarrow> nonqueued (rewrite_generations finished entry) key"
    by (auto simp: nonqueued_def rewrite_generations_def split: option.splits shard_status.splits)
  have dom: "\<And>key. shards (rewrite_generations finished entry) key \<noteq> None \<Longrightarrow> shards entry key \<noteq> None"
  proof -
    fix key
    assume "shards (rewrite_generations finished entry) key \<noteq> None"
    then show "shards entry key \<noteq> None"
      by (cases "shards entry key") (auto simp: rewrite_generations_def split: option.splits shard_status.splits)
  qed
  from nonq dom show ?thesis by (simp add: entry_grows_def rewrite_generations_def)
qed

lemma sip_step_entries_grow:
  assumes "sip_step state event state'" and "entry' \<in> set (entries state')"
  shows "(\<exists>entry \<in> set (entries state). entry_grows entry entry')
         \<or> (\<exists>snapshot_id keys. event = Some (Create_snapshot snapshot_id keys)
                               \<and> snapshot entry' = snapshot_id
                               \<and> (\<forall>key. shards entry' key \<noteq> None \<longrightarrow> key \<in> keys))"
  using assms(1)
proof (cases rule: sip_step.cases)
  case (create_snapshot snapshot_id keys)
  with assms(2) show ?thesis by (auto dest: entry_grows_in split: if_splits)
next
  case (update_shard_snapshot_status snapshot_id index shard generation before entry after previous)
  with assms(2) have "entry' \<in> set before
                      \<or> entry' \<in> set (hand_over_shard (index, shard) generation after)
                      \<or> entry' = entry\<lparr>shards := (shards entry)((index, shard) \<mapsto> Snapshots_In_Progress.Shard_success generation)\<rparr>"
    by auto
  then show ?thesis
  proof (elim disjE)
    assume "entry' \<in> set before"
    with update_shard_snapshot_status show ?thesis by (auto dest: entry_grows_in)
  next
    assume "entry' \<in> set (hand_over_shard (index, shard) generation after)"
    from hand_over_shard_grows[OF this] update_shard_snapshot_status
    show ?thesis by auto
  next
    assume "entry' = entry\<lparr>shards := (shards entry)((index, shard) \<mapsto> Snapshots_In_Progress.Shard_success generation)\<rparr>"
    with update_shard_snapshot_status show ?thesis
      by (auto simp: entry_grows_def nonqueued_def intro!: bexI[of _ entry])
  qed
next
  case (finalize_snapshot_done snapshot_id generation before entry after)
  with assms(2) have rebased: "entry' \<in> set (rebase_entries
                                                 (safe_generation state)
                                                 generation
                                                 (map (rewrite_generations entry) before @ after))"
    by (auto simp: finalize_snapshot_state_def Let_def)
  from rebase_entries_grows[OF rebased] obtain mid where
    mid: "mid \<in> set (map (rewrite_generations entry) before @ after)" "entry_grows mid entry'" by blast
  from mid(1) have "(\<exists>old \<in> set before. mid = rewrite_generations entry old) \<or> mid \<in> set after" by auto
  then show ?thesis
  proof
    assume "\<exists>old \<in> set before. mid = rewrite_generations entry old"
    then obtain old where "old \<in> set before" "mid = rewrite_generations entry old" by blast
    with mid(2) finalize_snapshot_done rewrite_generations_grows[of old entry]
    show ?thesis
      by (auto simp: entry_grows_def)
  next
    assume "mid \<in> set after"
    with mid(2) finalize_snapshot_done show ?thesis by auto
  qed
next
  case (finish_delete_snapshots generation new_shard_generations before deletion after)
  with assms(2) have "entry' \<in> set (rebase_entries
                                        (safe_generation state)
                                        generation
                                        (start_queued_shards
                                             (inflight_generation new_shard_generations (entries state))
                                             {}
                                             (entries state)))"
    by (auto simp: finish_delete_state_def Let_def)
  from rebase_entries_grows[OF this] obtain mid where
    "mid \<in> set (start_queued_shards
                    (inflight_generation new_shard_generations (entries state))
                    {}
                    (entries state))"
    "entry_grows mid entry'" by blast
  from start_queued_shards_grows[OF this(1)] this(2)
  show ?thesis
    by (auto simp: entry_grows_def)
qed (use assms(2) in \<open>auto intro: bexI[of _ entry'] simp: entry_grows_refl\<close>)

subsection \<open>The blobs a shard snapshot writes after the snapshot id\<close>

text \<open>
  A shard snapshotter step writes a blob named after a snapshot only for a shard snapshot in flight,
  and only the shard-level @{text "snap-"} blob of that snapshot.
\<close>

lemma shard_step_new_snapshot_blob:
  assumes "shard_snapshotter_step records shared event records' shared'"
    and "shard_store shared' blob_name \<noteq> shard_store shared blob_name"
    and "blob_derived_snapshot blob_name = Some snapshot_id"
  shows "\<exists>index shard new files.
           records (index, shard) = Some (Upload_data snapshot_id index shard new files {})
           \<and> blob_name = Shard_snapshot_blob index shard snapshot_id"
  using assms unfolding shard_snapshotter_step_def
proof (elim disjE conjE exE)
  assume "start_shard_snapshot records shared records' shared'"
  with assms(2) show ?thesis unfolding start_shard_snapshot_def by auto
next
  assume "read_shard_generation_blob records shared records' shared'"
  then obtain repository_store' response index shard previous where
    "(response, repository_store') \<in> read_blob (Shard_generation_blob index shard previous) (shard_store shared)"
    "shared' = shared\<lparr>shard_store := repository_store'\<rparr>"
    unfolding read_shard_generation_blob_def by blast
  with assms(2) show ?thesis by (auto dest: read_blob_store)
next
  assume "write_generation_blob records shared records' shared'"
  then obtain index shard new_generation content response repository_store' where
    written: "(response, repository_store') \<in> write_blob
                                                  False
                                                  (Shard_generation_blob index shard new_generation)
                                                  content
                                                  (shard_store shared)"
    and "shard_store shared' = repository_store'"
    unfolding write_generation_blob_def by auto
  from write_blob_overwrite[OF written] \<open>shard_store shared' = repository_store'\<close> assms(2,3)
  show ?thesis by (auto split: if_splits)
next
  assume "upload_data_blob records shared records' shared'"
  then obtain index shard uuid response repository_store' where
    written: "(response, repository_store') \<in> write_blob
                                                  False
                                                  (Data_blob index shard uuid)
                                                  Data_content
                                                  (shard_store shared)"
    and "shard_store shared' = repository_store'"
    unfolding upload_data_blob_def by auto
  from write_blob_overwrite[OF written] \<open>shard_store shared' = repository_store'\<close> assms(2,3)
  show ?thesis by (auto split: if_splits)
next
  assume "write_shard_level_snapshot_blob records shared records' shared'"
  then obtain snapshot index shard new files response repository_store' where
    current: "records (index, shard) = Some (Upload_data snapshot index shard new files {})"
    and written: "(response, repository_store') \<in> write_blob
                                                      False
                                                      (Shard_snapshot_blob index shard snapshot)
                                                      (Shard_snapshot_content files)
                                                      (shard_store shared)"
    and "shard_store shared' = repository_store'"
    unfolding write_shard_level_snapshot_blob_def by auto
  from write_blob_overwrite[OF written] \<open>shard_store shared' = repository_store'\<close> assms(2,3) current
  show ?thesis by (auto split: if_splits)
next
  fix snapshot index shard new
  assume "report_shard_result snapshot index shard new records shared records' shared'"
  with assms(2) show ?thesis unfolding report_shard_result_def by auto
qed

subsection \<open>The cleanup lists leave the finalize and the delete at the report\<close>

text \<open>
  The finalize and the delete reach the position that emits their list only by reporting to the
  master, with the generation they published.
\<close>

lemma finalizer_step_emit:
  assumes "finalizer_step local shared event local' shared'"
    and "local' = Some (Emit_cleanup_list
                            snapshot_id
                            expected
                            existing
                            new_data
                            published
                            cleanup_list)"
  shows "local = Some (Report_finalized
                           snapshot_id
                           expected
                           existing
                           new_data
                           published
                           cleanup_list)
         \<and> event = Some (Finalize_reported (Finalize_done snapshot_id published))"
  using assms
  by (auto simp: finalizer_step_def finalize_report_done_def finalize_read_existing_data_def
      finalize_write_metadata_blob_def finalize_start_def finalize_send_write_index_gen_def
      finalize_receive_published_def finalize_emit_cleanup_list_def)

lemma finalizer_step_cleanup_emitted:
  assumes "finalizer_step local shared (Some (Cleanup_emitted (Cleanup_list blobs))) local' shared'"
  shows "\<exists>snapshot_id expected existing new_data published.
           local = Some (Emit_cleanup_list snapshot_id expected existing new_data published blobs)"
  using assms
  by (auto simp: finalizer_step_def finalize_emit_cleanup_list_def)

lemma delete_step_emit:
  assumes "delete_step local shared event local' shared'"
    and "local' = Some (Emit_removal_list run rewrite_map new_data published removals)"
  shows "local = Some (Report_deleted run rewrite_map new_data published removals)
         \<and> (\<exists>shard_generations. event = Some (Delete_reported (Delete_done published shard_generations)))"
  using assms
  by (auto simp: delete_step_def delete_report_done_def delete_list_root_blobs_def
      delete_read_old_data_def delete_list_index_containers_def delete_list_shard_def
      delete_read_shard_generation_def delete_write_shard_generation_def delete_start_def
      delete_send_write_index_gen_def delete_receive_published_def delete_emit_removal_list_def)

lemma delete_step_removal_emitted:
  assumes "delete_step
               local
               shared
               (Some (Removal_emitted (Delete_cleanup_list blobs containers)))
               local'
               shared'"
  shows "\<exists>run rewrite_map new_data published.
           local = Some (Emit_removal_list run rewrite_map new_data published (blobs, containers))"
  using assms
  by (auto simp: delete_step_def delete_emit_removal_list_def)

subsection \<open>The write slot, the finalize and the delete\<close>

text \<open>
  The snapshot a finalize is for, and whether it has been reported to the master (the position that
  emits the list).
\<close>

primrec finalize_position_snapshot :: "finalize_position \<Rightarrow> snapshot_id"
  where "finalize_position_snapshot (Read_existing_data snapshot_id results expected) = snapshot_id"
  | "finalize_position_snapshot (Write_snapshot_metadata
                                     snapshot_id
                                     results
                                     expected
                                     existing
                                     metas
                                     outstanding)
     =
      snapshot_id"
  | "finalize_position_snapshot (Finalizer_Contract.Await_publication
                                     snapshot_id
                                     expected
                                     existing
                                     new_data)
     =
      snapshot_id"
  | "finalize_position_snapshot (Report_finalized
                                     snapshot_id
                                     expected
                                     existing
                                     new_data
                                     published
                                     cleanup_list)
     =
      snapshot_id"
  | "finalize_position_snapshot (Emit_cleanup_list
                                     snapshot_id
                                     expected
                                     existing
                                     new_data
                                     published
                                     cleanup_list)
     =
      snapshot_id"

primrec finalize_position_emitting :: "finalize_position \<Rightarrow> bool"
  where "finalize_position_emitting (Read_existing_data snapshot_id results expected) = False"
  | "finalize_position_emitting (Write_snapshot_metadata
                                     snapshot_id
                                     results
                                     expected
                                     existing
                                     metas
                                     outstanding)
     =
      False"
  | "finalize_position_emitting (Finalizer_Contract.Await_publication
                                     snapshot_id
                                     expected
                                     existing
                                     new_data)
     =
      False"
  | "finalize_position_emitting (Report_finalized
                                     snapshot_id
                                     expected
                                     existing
                                     new_data
                                     published
                                     cleanup_list)
     =
      False"
  | "finalize_position_emitting (Emit_cleanup_list
                                     snapshot_id
                                     expected
                                     existing
                                     new_data
                                     published
                                     cleanup_list)
     =
      True"

primrec delete_position_emitting :: "delete_position \<Rightarrow> bool"
  where "delete_position_emitting (List_root_blobs targets expected) = False"
  | "delete_position_emitting (Read_old_data targets expected root_blobs) = False"
  | "delete_position_emitting (List_index_containers targets expected root_blobs old) = False"
  | "delete_position_emitting (Rewrite_shards run rewrite_map) = False"
  | "delete_position_emitting (Delete_Snapshots_Contract.Await_publication run rewrite_map new_data) = False"
  | "delete_position_emitting (Report_deleted run rewrite_map new_data published removals) = False"
  | "delete_position_emitting (Emit_removal_list run rewrite_map new_data published removals) = True"

lemma finalizer_step_position:
  assumes "finalizer_step local shared event local' shared'" and "local' = Some position'"
  shows "(\<exists>position. local = Some position
                     \<and> finalize_position_snapshot position = finalize_position_snapshot position'
                     \<and> (\<not> finalize_position_emitting position' \<longrightarrow> \<not> finalize_position_emitting position)
                     \<and> (\<forall>request. event \<noteq> Some (Finalize_requested request)))
         \<or> (\<exists>expected. event = Some (Finalize_requested (Finalize_start
                                                          (finalize_position_snapshot position') expected))
                       \<and> \<not> finalize_position_emitting position')"
  using assms
  by (auto simp: finalizer_step_def finalize_read_existing_data_def finalize_write_metadata_blob_def
      finalize_start_def finalize_send_write_index_gen_def finalize_receive_published_def
      finalize_report_done_def finalize_emit_cleanup_list_def)

lemma delete_step_position:
  assumes "delete_step local shared event local' shared'" and "local' = Some position'"
    and "\<not> delete_position_emitting position'"
  shows "(\<exists>position. local = Some position \<and> \<not> delete_position_emitting position)
         \<or> (\<exists>targets expected. event = Some (Delete_requested (Delete_start targets expected)))"
  using assms
  by (auto simp: delete_step_def delete_list_root_blobs_def delete_read_old_data_def
      delete_list_index_containers_def delete_list_shard_def delete_read_shard_generation_def
      delete_write_shard_generation_def delete_start_def delete_send_write_index_gen_def
      delete_receive_published_def delete_report_done_def delete_emit_removal_list_def)

lemma sip_step_write_task:
  assumes "sip_step state event state'"
  shows "write_task state' = write_task state
         \<or> (\<exists>snapshot_id expected. event = Some (Send_finalize_request (Finalize_start snapshot_id expected))
                                   \<and> write_task state' = Write_finalizing snapshot_id expected)
         \<or> (\<exists>targets expected. event = Some (Send_delete_request (Delete_start targets expected))
                               \<and> write_task state' = Write_deleting expected)
         \<or> (event = None \<and> write_task state = Write_choosing \<and> write_task state' = Write_idle)
         \<or> (\<exists>snapshot_id published expected. event = Some (Receive_finalize_response (Finalize_done snapshot_id published))
                                             \<and> write_task state = Write_finalizing snapshot_id expected
                                             \<and> write_task state' = Write_choosing)
         \<or> (\<exists>published reported_shards expected. event = Some (Receive_delete_done published reported_shards)
                                                 \<and> write_task state = Write_deleting expected
                                                 \<and> write_task state' = Write_choosing)"
  using assms
  by (cases rule: sip_step.cases)
     (auto simp: finalize_snapshot_state_def finish_delete_state_def Let_def)

lemma sip_step_finalize_request_entry:
  assumes "sip_step
               state
               (Some (Send_finalize_request (Finalize_start snapshot_id expected)))
               state'"
  shows "snapshot_id \<in> entry_snapshots state"
  using assms by (cases rule: sip_step.cases) (auto simp: entry_snapshots_def)

lemma sip_step_finalize_done_removes:
  assumes "distinct_snapshots state"
    and "sip_step
             state
             (Some (Receive_finalize_response (Finalize_done snapshot_id published)))
             state'"
  shows "snapshot_id \<notin> entry_snapshots state'"
  using assms(2)
proof (cases rule: sip_step.cases)
  case (finalize_snapshot_done before entry after)
  with assms(1) show ?thesis
    by (auto simp: distinct_snapshots_def entry_snapshots_map finalize_snapshot_state_def Let_def
        rebase_entries_snapshots comp_def rewrite_generations_snapshot)
qed

subsection \<open>The finalize in flight is for a created snapshot\<close>

definition link_finalize_created :: "system \<Rightarrow> bool"
  where "link_finalize_created sys =
    (\<forall>position. system_finalize sys = Some position
       \<longrightarrow> finalize_position_snapshot position \<in> system_created sys)"

lemma link_finalize_created_initial:
  assumes "system_initial sys"
  shows "link_finalize_created sys"
  using assms by (simp add: link_finalize_created_def system_initial_def finalizer_initial_def)

lemma link_finalize_created_step:
  assumes "live_entries_created sys" and "link_finalize_created sys"
    and "system_step participants sys sys'"
  shows "link_finalize_created sys'"
proof -
  from system_step_sip_created[OF assms(3)] have grows: "system_created sys \<subseteq> system_created sys'"
    by auto
  show ?thesis
    unfolding link_finalize_created_def
  proof (intro allI impI)
    fix position'
    assume new: "system_finalize sys' = Some position'"
    show "finalize_position_snapshot position' \<in> system_created sys'"
    proof (cases "Finalize_component \<in> participants")
      case False
      with assms(3) new have "system_finalize sys = Some position'"
        using system_step_frame_locals by auto
      with assms(2) grows show ?thesis by (auto simp: link_finalize_created_def)
    next
      case True
      from assms(3) True new show ?thesis
      proof (cases rule: system_step.cases)
        case (finalize_request request sip_after finalize_after)
        from finalize_request have sstep: "sip_step
                                               (system_sip sys)
                                               (Some (Send_finalize_request request))
                                               sip_after"
          and fstep: "finalizer_step
                          (system_finalize sys)
                          (finalize_view (system_common sys))
                          (Some (Finalize_requested request))
                          finalize_after
                          (finalize_view (system_common sys))"
          and eq: "sys' = sys\<lparr>system_sip := sip_after, system_finalize := finalize_after\<rparr>"
          by blast+
        from new eq have after: "finalize_after = Some position'" by simp
        from fstep after have origin: "(\<exists>position. system_finalize sys = Some position
                                                   \<and> finalize_position_snapshot position = finalize_position_snapshot position')
                                       \<or> (\<exists>expected. Some (Finalize_requested request) = Some (Finalize_requested
                                             (Finalize_start (finalize_position_snapshot position') expected)))"
          using finalizer_step_position by blast
        show ?thesis
        proof (cases request)
          case (Finalize_start snapshot_id expected)
          from sip_step_finalize_request_entry[OF sstep[unfolded Finalize_start]] assms(1)
          have created: "snapshot_id \<in> system_created sys" by (auto simp: live_entries_created_def)
          from origin Finalize_start assms(2) created grows
          show ?thesis
            by (auto simp: link_finalize_created_def)
        qed
      qed (use assms(2) grows new in \<open>auto dest: finalizer_step_position simp: link_finalize_created_def\<close>)
    qed
  qed
qed

lemma sip_step_finalizing_stays:
  assumes "sip_step state event state'" and "write_task state = Write_finalizing snapshot_id expected"
  shows "write_task state' = write_task state
         \<or> (\<exists>published. event = Some (Receive_finalize_response (Finalize_done snapshot_id published)))"
  using assms
  by (cases rule: sip_step.cases) (auto simp: finalize_snapshot_state_def finish_delete_state_def Let_def)

lemma sip_step_deleting_stays:
  assumes "sip_step state event state'" and "write_task state = Write_deleting expected"
  shows "write_task state' = write_task state
         \<or> (\<exists>published reported_shards. event = Some (Receive_delete_done published reported_shards))"
  using assms
  by (cases rule: sip_step.cases) (auto simp: finalize_snapshot_state_def finish_delete_state_def Let_def)

lemma sip_step_finalize_request_slot:
  assumes "sip_step
               state
               (Some (Send_finalize_request (Finalize_start snapshot_id expected)))
               state'"
  shows "write_task state' = Write_finalizing snapshot_id expected"
  using assms by (cases rule: sip_step.cases) auto

lemma sip_step_delete_request_slot:
  assumes "sip_step state (Some (Send_delete_request (Delete_start targets expected))) state'"
  shows "write_task state' = Write_deleting expected"
  using assms by (cases rule: sip_step.cases) auto

subsection \<open>The write slot holds the finalize or the delete in flight\<close>

text \<open>
  A finalize that has not reported to the master holds the write slot for its snapshot, and a
  finalize that has reported is for a snapshot that has left the entries. A delete that has not
  reported holds the slot.
\<close>

definition link_finalize_slot :: "system \<Rightarrow> bool"
  where "link_finalize_slot sys =
    (\<forall>position. system_finalize sys = Some position
       \<longrightarrow> (if finalize_position_emitting position
            then finalize_position_snapshot position \<notin> entry_snapshots (system_sip sys)
            else \<exists>expected. write_task (system_sip sys)
                          = Write_finalizing (finalize_position_snapshot position) expected))"

definition link_delete_slot :: "system \<Rightarrow> bool"
  where "link_delete_slot sys =
    (\<forall>position. system_delete sys = Some position \<longrightarrow> \<not> delete_position_emitting position
       \<longrightarrow> (\<exists>expected. write_task (system_sip sys) = Write_deleting expected))"

lemma link_slots_initial:
  assumes "system_initial sys"
  shows "link_finalize_slot sys" and "link_delete_slot sys"
  using assms
  by (simp_all add: link_finalize_slot_def link_delete_slot_def system_initial_def finalizer_initial_def
      delete_initial_def)

lemma system_step_sip_events:
  assumes "system_step participants sys sys'"
  shows "(system_sip sys' = system_sip sys \<and> system_created sys' = system_created sys)
         \<or> (\<exists>event. sip_step (system_sip sys) event (system_sip sys')
                    \<and> system_created sys' = system_created sys \<union> event_snapshots event
                    \<and> event_snapshots event \<inter> system_created sys = {}
                    \<and> (\<forall>snapshot_id expected. event = Some (Send_finalize_request (Finalize_start snapshot_id expected))
                         \<longrightarrow> Finalize_component \<in> participants)
                    \<and> (\<forall>snapshot_id published. event = Some (Receive_finalize_response
                                                          (Finalize_done snapshot_id published))
                         \<longrightarrow> Finalize_component \<in> participants)
                    \<and> (\<forall>targets expected. event = Some (Send_delete_request (Delete_start targets expected))
                         \<longrightarrow> Delete_component \<in> participants)
                    \<and> (\<forall>published reported_shards. event = Some (Receive_delete_done published reported_shards)
                         \<longrightarrow> Delete_component \<in> participants))"
  using assms
  by (cases rule: system_step.cases) (auto simp: event_snapshots_def sip_local_event_def)

lemma finalizer_step_emitting:
  assumes "finalizer_step local shared event local' shared'" and "local' = Some position'"
    and "finalize_position_emitting position'"
  shows "\<exists>published. event = Some (Finalize_reported (Finalize_done (finalize_position_snapshot position')
                                                                    published))"
proof (cases position')
  case (Emit_cleanup_list snapshot_id expected existing new_data published cleanup_list)
  with finalizer_step_emit[OF assms(1)] assms(2) show ?thesis by auto
qed (use assms(3) in auto)

lemma link_finalize_slot_step:
  assumes "system_guarantee sys" and "link_finalize_created sys" and "link_finalize_slot sys"
    and "system_step participants sys sys'"
  shows "link_finalize_slot sys'"
proof (cases "Finalize_component \<in> participants")
  case False
  from assms(4) False have same_finalize: "system_finalize sys' = system_finalize sys"
    using system_step_frame_locals by auto
  show ?thesis
    unfolding link_finalize_slot_def
  proof (intro allI impI)
    fix position
    assume position: "system_finalize sys' = Some position"
    with same_finalize have old: "system_finalize sys = Some position" by simp
    from assms(3) old have slot: "if finalize_position_emitting position
          then finalize_position_snapshot position \<notin> entry_snapshots (system_sip sys)
          else \<exists>expected. write_task (system_sip sys)
                        = Write_finalizing (finalize_position_snapshot position) expected"
      by (simp add: link_finalize_slot_def)
    from assms(2) old have created: "finalize_position_snapshot position \<in> system_created sys"
      by (simp add: link_finalize_created_def)
    from system_step_sip_events[OF assms(4)] show
      "if finalize_position_emitting position
       then finalize_position_snapshot position \<notin> entry_snapshots (system_sip sys')
       else \<exists>expected. write_task (system_sip sys')
                      = Write_finalizing (finalize_position_snapshot position) expected"
    proof
      assume "system_sip sys' = system_sip sys \<and> system_created sys' = system_created sys"
      with slot show ?thesis by simp
    next
      assume "\<exists>event. sip_step (system_sip sys) event (system_sip sys')
                      \<and> system_created sys' = system_created sys \<union> event_snapshots event
                      \<and> event_snapshots event \<inter> system_created sys = {}
                      \<and> (\<forall>snapshot_id expected. event = Some (Send_finalize_request (Finalize_start snapshot_id expected))
                           \<longrightarrow> Finalize_component \<in> participants)
                      \<and> (\<forall>snapshot_id published. event = Some (Receive_finalize_response
                                                            (Finalize_done snapshot_id published))
                           \<longrightarrow> Finalize_component \<in> participants)
                      \<and> (\<forall>targets expected. event = Some (Send_delete_request (Delete_start targets expected))
                           \<longrightarrow> Delete_component \<in> participants)
                      \<and> (\<forall>published reported_shards. event = Some (Receive_delete_done published reported_shards)
                           \<longrightarrow> Delete_component \<in> participants)"
      then obtain event where step: "sip_step (system_sip sys) event (system_sip sys')"
        and fresh: "event_snapshots event \<inter> system_created sys = {}"
        and no_finalize: "\<And>published. event \<noteq> Some (Receive_finalize_response
                                            (Finalize_done (finalize_position_snapshot position) published))"
        using False by blast
      show ?thesis
      proof (cases "finalize_position_emitting position")
        case True
        from slot True have absent: "finalize_position_snapshot position \<notin> entry_snapshots (system_sip sys)"
          by simp
        from sip_step_entry_snapshots[OF step] fresh created absent
        show ?thesis
          using True by (auto split: option.splits sip_event.splits simp: event_snapshots_def)
      next
        case not_emitting: False
        from slot not_emitting obtain expected where
          wt: "write_task (system_sip sys) = Write_finalizing (finalize_position_snapshot position) expected"
          by auto
        from sip_step_finalizing_stays[OF step wt] no_finalize not_emitting wt
        show ?thesis by auto
      qed
    qed
  qed
next
  case True
  from assms(1) have distinct: "distinct_snapshots (system_sip sys)"
    by (simp add: system_guarantee_def sip_guarantee_def)
  show ?thesis
    unfolding link_finalize_slot_def
  proof (intro allI impI)
    fix position'
    assume new: "system_finalize sys' = Some position'"
    have internal: "\<And>shared1 event shared2 finalize_after.
        finalizer_step (system_finalize sys) shared1 event finalize_after shared2
        \<Longrightarrow> finalize_after = Some position'
        \<Longrightarrow> (\<forall>request. event \<noteq> Some (Finalize_requested request))
        \<Longrightarrow> (\<forall>reported. event \<noteq> Some (Finalize_reported reported))
        \<Longrightarrow> \<not> finalize_position_emitting position'
          \<and> (\<exists>expected. write_task (system_sip sys)
                        = Write_finalizing (finalize_position_snapshot position') expected)"
    proof -
      fix shared1 event shared2 finalize_after
      assume step: "finalizer_step (system_finalize sys) shared1 event finalize_after shared2"
        and after: "finalize_after = Some position'"
        and no_request: "\<forall>request. event \<noteq> Some (Finalize_requested request)"
        and no_report: "\<forall>reported. event \<noteq> Some (Finalize_reported reported)"
      from finalizer_step_position[OF step after] no_request
      obtain position where
        old: "system_finalize sys = Some position"
        and snap: "finalize_position_snapshot position = finalize_position_snapshot position'"
        and keep: "\<not> finalize_position_emitting position' \<longrightarrow> \<not> finalize_position_emitting position"
        by blast
      have not_emitting: "\<not> finalize_position_emitting position'"
      proof
        assume "finalize_position_emitting position'"
        from finalizer_step_emitting[OF step after this] no_report
        show False by auto
      qed
      with keep have "\<not> finalize_position_emitting position" by simp
      with assms(3) old snap show "\<not> finalize_position_emitting position'
                                   \<and> (\<exists>expected. write_task (system_sip sys)
                                                 = Write_finalizing (finalize_position_snapshot position') expected)"
        using not_emitting by (auto simp: link_finalize_slot_def)
    qed
    from assms(4) True new show "if finalize_position_emitting position'
        then finalize_position_snapshot position' \<notin> entry_snapshots (system_sip sys')
        else \<exists>expected. write_task (system_sip sys')
                       = Write_finalizing (finalize_position_snapshot position') expected"
    proof (cases rule: system_step.cases)
      case (finalize_alone finalize_after shared_after)
      with internal new show ?thesis by auto
    next
      case (root_request_finalize request finalize_after root_after)
      with internal new show ?thesis by auto
    next
      case (root_publish_finalize result root_after shared_after finalize_after)
      with internal new show ?thesis by auto
    next
      case (finalize_request request sip_after finalize_after)
      from finalize_request have sstep: "sip_step
                                             (system_sip sys)
                                             (Some (Send_finalize_request request))
                                             sip_after"
        and fstep: "finalizer_step
                        (system_finalize sys)
                        (finalize_view (system_common sys))
                        (Some (Finalize_requested request))
                        finalize_after
                        (finalize_view (system_common sys))"
        and eq: "sys' = sys\<lparr>system_sip := sip_after, system_finalize := finalize_after\<rparr>"
        by blast+
      from new eq have after: "finalize_after = Some position'" by simp
      from finalizer_step_position[OF fstep after]
      obtain expected where
        req: "request = Finalize_start (finalize_position_snapshot position') expected"
        and not_emitting: "\<not> finalize_position_emitting position'"
        by auto
      from sip_step_finalize_request_slot[OF sstep[unfolded req]] eq not_emitting
      show ?thesis by simp
    next
      case (finalize_report response finalize_after sip_after)
      from finalize_report have sstep: "sip_step
                                            (system_sip sys)
                                            (Some (Receive_finalize_response response))
                                            sip_after"
        and fstep: "finalizer_step
                        (system_finalize sys)
                        (finalize_view (system_common sys))
                        (Some (Finalize_reported response))
                        finalize_after
                        (finalize_view (system_common sys))"
        and eq: "sys' = sys\<lparr>system_sip := sip_after, system_finalize := finalize_after\<rparr>"
        by blast+
      from new eq have after: "finalize_after = Some position'" by simp
      obtain snapshot_id published where response: "response = Finalize_done snapshot_id published"
        by (cases response) (use fstep in \<open>auto simp: finalizer_step_def\<close>)
      with fstep after have emitting: "finalize_position_emitting position'
                                       \<and> finalize_position_snapshot position' = snapshot_id"
        by (auto simp: finalizer_step_def finalize_report_done_def)
      from sip_step_finalize_done_removes[OF distinct sstep[unfolded response]] emitting eq
      show ?thesis
        by simp
    next
      case (finalize_list request finalize_after removal_after)
      from finalize_list have fstep: "finalizer_step
                                          (system_finalize sys)
                                          (finalize_view (system_common sys))
                                          (Some (Cleanup_emitted request))
                                          finalize_after
                                          (finalize_view (system_common sys))"
        and eq: "sys' = sys\<lparr>system_finalize := finalize_after, system_removal := removal_after\<rparr>"
        by blast+
      from new eq have "finalize_after = Some position'" by simp
      with fstep show ?thesis
        by (cases request) (auto simp: finalizer_step_def finalize_emit_cleanup_list_def)
    qed auto
  qed
qed

lemma link_delete_slot_step:
  assumes "link_delete_slot sys" and "system_step participants sys sys'"
  shows "link_delete_slot sys'"
proof (cases "Delete_component \<in> participants")
  case False
  from assms(2) False have same_delete: "system_delete sys' = system_delete sys"
    using system_step_frame_locals by auto
  show ?thesis
    unfolding link_delete_slot_def
  proof (intro allI impI)
    fix position
    assume position: "system_delete sys' = Some position" and not_emitting: "\<not> delete_position_emitting position"
    with same_delete have old: "system_delete sys = Some position" by simp
    from assms(1) old not_emitting obtain expected where wt: "write_task (system_sip sys) = Write_deleting expected"
      by (auto simp: link_delete_slot_def)
    from system_step_sip_events[OF assms(2)] show "\<exists>expected. write_task (system_sip sys') = Write_deleting expected"
    proof
      assume "system_sip sys' = system_sip sys \<and> system_created sys' = system_created sys"
      with wt show ?thesis by simp
    next
      assume "\<exists>event. sip_step (system_sip sys) event (system_sip sys')
                      \<and> system_created sys' = system_created sys \<union> event_snapshots event
                      \<and> event_snapshots event \<inter> system_created sys = {}
                      \<and> (\<forall>snapshot_id expected. event = Some (Send_finalize_request (Finalize_start snapshot_id expected))
                           \<longrightarrow> Finalize_component \<in> participants)
                      \<and> (\<forall>snapshot_id published. event = Some (Receive_finalize_response
                                                            (Finalize_done snapshot_id published))
                           \<longrightarrow> Finalize_component \<in> participants)
                      \<and> (\<forall>targets expected. event = Some (Send_delete_request (Delete_start targets expected))
                           \<longrightarrow> Delete_component \<in> participants)
                      \<and> (\<forall>published reported_shards. event = Some (Receive_delete_done published reported_shards)
                           \<longrightarrow> Delete_component \<in> participants)"
      then obtain event where step: "sip_step (system_sip sys) event (system_sip sys')"
        and no_done: "\<And>published reported_shards. event \<noteq> Some (Receive_delete_done published reported_shards)"
        using False by blast
      from sip_step_deleting_stays[OF step wt] no_done wt
      show ?thesis by auto
    qed
  qed
next
  case True
  show ?thesis
    unfolding link_delete_slot_def
  proof (intro allI impI)
    fix position'
    assume new: "system_delete sys' = Some position'" and not_emitting: "\<not> delete_position_emitting position'"
    have internal: "\<And>shared1 event shared2 delete_after.
        delete_step (system_delete sys) shared1 event delete_after shared2
        \<Longrightarrow> delete_after = Some position'
        \<Longrightarrow> (\<forall>targets expected. event \<noteq> Some (Delete_requested (Delete_start targets expected)))
        \<Longrightarrow> \<exists>expected. write_task (system_sip sys) = Write_deleting expected"
    proof -
      fix shared1 event shared2 delete_after
      assume step: "delete_step (system_delete sys) shared1 event delete_after shared2"
        and after: "delete_after = Some position'"
        and no_request: "\<forall>targets expected. event \<noteq> Some (Delete_requested (Delete_start targets expected))"
      from delete_step_position[OF step after not_emitting] no_request
      obtain position where
        "system_delete sys = Some position" "\<not> delete_position_emitting position" by blast
      with assms(1) show "\<exists>expected. write_task (system_sip sys) = Write_deleting expected"
        by (auto simp: link_delete_slot_def)
    qed
    from assms(2) True new show "\<exists>expected. write_task (system_sip sys') = Write_deleting expected"
    proof (cases rule: system_step.cases)
      case (delete_alone delete_after shared_after)
      with internal new show ?thesis by auto
    next
      case (root_request_delete request delete_after root_after)
      with internal new show ?thesis by auto
    next
      case (root_publish_delete result root_after delete_after)
      with internal new show ?thesis by auto
    next
      case (delete_request request sip_after delete_after)
      from delete_request have sstep: "sip_step
                                           (system_sip sys)
                                           (Some (Send_delete_request request))
                                           sip_after"
        and dstep: "delete_step
                        (system_delete sys)
                        (delete_view (system_common sys))
                        (Some (Delete_requested request))
                        delete_after
                        (delete_view (system_common sys))"
        and eq: "sys' = sys\<lparr>system_sip := sip_after, system_delete := delete_after\<rparr>"
        by blast+
      from new eq have after: "delete_after = Some position'" by simp
      obtain targets expected where request: "request = Delete_start targets expected"
        by (cases request) auto
      from sip_step_delete_request_slot[OF sstep[unfolded request]] eq
      show ?thesis by simp
    next
      case (delete_report reported_generation reported_shards delete_after sip_after)
      from delete_report have dstep: "delete_step
                                          (system_delete sys)
                                          (delete_view (system_common sys))
                                          (Some (Delete_reported (Delete_done reported_generation reported_shards)))
                                          delete_after
                                          (delete_view (system_common sys))"
        and eq: "sys' = sys\<lparr>system_sip := sip_after, system_delete := delete_after\<rparr>"
        by blast+
      from new eq have "delete_after = Some position'" by simp
      with dstep not_emitting show ?thesis
        by (auto simp: delete_step_def delete_report_done_def delete_list_root_blobs_def
            delete_read_old_data_def delete_list_index_containers_def delete_list_shard_def
            delete_read_shard_generation_def delete_write_shard_generation_def delete_start_def
            delete_send_write_index_gen_def delete_receive_published_def delete_emit_removal_list_def)
    next
      case (delete_list request delete_after removal_after)
      from delete_list have dstep: "delete_step
                                        (system_delete sys)
                                        (delete_view (system_common sys))
                                        (Some (Removal_emitted request))
                                        delete_after
                                        (delete_view (system_common sys))"
        and eq: "sys' = sys\<lparr>system_delete := delete_after, system_removal := removal_after\<rparr>"
        by blast+
      from new eq have "delete_after = Some position'" by simp
      with dstep show ?thesis
        by (cases request) (auto simp: delete_step_def delete_emit_removal_list_def)
    qed auto
  qed
qed

subsection \<open>The markers name entries whose shards have started\<close>

text \<open>
  A marker is published for a shard of an entry that has started it (@{text publish_markers}), so
  the marker names a created snapshot, and the entry of that snapshot has the shard started or done
  for as long as the marker stands (an entry's shard never goes back to the queue).
\<close>

definition link_markers :: "system \<Rightarrow> bool"
  where "link_markers sys =
    (\<forall>snapshot_id index shard previous.
       Init_marker snapshot_id index shard previous \<in> system_markers (system_common sys)
       \<longrightarrow> snapshot_id \<in> system_created sys
         \<and> (\<forall>entry \<in> set (entries (system_sip sys)). snapshot entry = snapshot_id
              \<longrightarrow> nonqueued entry (index, shard)))"

lemma link_markers_initial:
  assumes "system_initial sys"
  shows "link_markers sys"
proof -
  from assms have "system_markers (system_common sys) = {}"
    by (simp add: system_initial_def shard_initial_def shard_view_def)
  then show ?thesis by (simp add: link_markers_def)
qed

lemma system_markers_step:
  assumes "system_step participants sys sys'"
    and "marker \<in> system_markers (system_common sys')"
  shows "marker \<in> system_markers (system_common sys)
         \<or> (\<exists>entry index shard previous.
              entry \<in> set (entries (system_sip sys))
              \<and> shards entry (index, shard) = Some (Snapshots_In_Progress.Shard_init previous)
              \<and> marker = Init_marker (snapshot entry) index shard previous)"
proof (cases "Shard_component \<in> participants")
  case False
  from system_step_markers[OF assms(1) False] assms(2)
  show ?thesis
    by (auto simp: marker_published_def)
next
  case True
  from assms(1) True show ?thesis
  proof (cases rule: system_step.cases)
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
    from step_frame[OF step] have "shard_markers shared_after \<subseteq> shard_markers (shard_view (system_common sys))"
      by blast
    with assms(2) eq show ?thesis by (auto simp: shard_inject_def shard_view_def)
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
        system_common := (shard_inject shared_after (system_common sys))\<lparr>
          system_results := record_shard_result result (system_results (system_common sys))\<rparr>
      \<rparr>"
      by blast+
    from step_frame[OF step] have "shard_markers shared_after \<subseteq> shard_markers (shard_view (system_common sys))"
      by blast
    with assms(2) eq show ?thesis by (auto simp: shard_inject_def shard_view_def)
  qed auto
qed

lemma link_markers_step:
  assumes "system_guarantee sys" and "live_entries_created sys" and "link_markers sys"
    and "system_step participants sys sys'"
  shows "link_markers sys'"
proof -
  from assms(1) have distinct: "distinct_snapshots (system_sip sys)"
    by (simp add: system_guarantee_def sip_guarantee_def)
  show ?thesis
    unfolding link_markers_def
  proof (intro allI impI)
    fix snapshot_id index shard previous
    assume marker: "Init_marker snapshot_id index shard previous \<in> system_markers (system_common sys')"
    have facts: "snapshot_id \<in> system_created sys
                 \<and> (\<forall>entry \<in> set (entries (system_sip sys)). snapshot entry = snapshot_id
                      \<longrightarrow> nonqueued entry (index, shard))"
      using system_markers_step[OF assms(4) marker]
    proof
      assume "Init_marker snapshot_id index shard previous \<in> system_markers (system_common sys)"
      with assms(3) show ?thesis by (auto simp: link_markers_def)
    next
      assume "\<exists>entry index' shard' previous'. entry \<in> set (entries (system_sip sys))
                                              \<and> shards entry (index', shard') = Some (Snapshots_In_Progress.Shard_init previous')
                                              \<and> Init_marker snapshot_id index shard previous = Init_marker
                                                                                                   (snapshot entry)
                                                                                                   index'
                                                                                                   shard'
                                                                                                   previous'"
      then obtain entry where member: "entry \<in> set (entries (system_sip sys))"
        and init: "shards entry (index, shard) = Some (Snapshots_In_Progress.Shard_init previous)"
        and named: "snapshot_id = snapshot entry" by auto
      from assms(2) member named have "snapshot_id \<in> system_created sys"
        by (auto simp: live_entries_created_def entry_snapshots_def)
      moreover have "\<forall>other \<in> set (entries (system_sip sys)). snapshot other = snapshot_id
                       \<longrightarrow> nonqueued other (index, shard)"
      proof (intro ballI impI)
        fix other
        assume "other \<in> set (entries (system_sip sys))" and "snapshot other = snapshot_id"
        with named member distinct have "other = entry"
          by (auto simp: distinct_snapshots_def distinct_map inj_on_def)
        with init show "nonqueued other (index, shard)" by (auto simp: nonqueued_def)
      qed
      ultimately show ?thesis by blast
    qed
    from facts have created: "snapshot_id \<in> system_created sys"
      and started: "\<forall>entry \<in> set (entries (system_sip sys)). snapshot entry = snapshot_id
                       \<longrightarrow> nonqueued entry (index, shard)" by blast+
    from system_step_sip_events[OF assms(4)] show
      "snapshot_id \<in> system_created sys'
       \<and> (\<forall>entry \<in> set (entries (system_sip sys')). snapshot entry = snapshot_id
            \<longrightarrow> nonqueued entry (index, shard))"
    proof
      assume "system_sip sys' = system_sip sys \<and> system_created sys' = system_created sys"
      with created started show ?thesis by simp
    next
      assume "\<exists>event. sip_step (system_sip sys) event (system_sip sys')
                      \<and> system_created sys' = system_created sys \<union> event_snapshots event
                      \<and> event_snapshots event \<inter> system_created sys = {}
                      \<and> (\<forall>snapshot_id expected. event = Some (Send_finalize_request (Finalize_start snapshot_id expected))
                           \<longrightarrow> Finalize_component \<in> participants)
                      \<and> (\<forall>snapshot_id published. event = Some (Receive_finalize_response
                                                            (Finalize_done snapshot_id published))
                           \<longrightarrow> Finalize_component \<in> participants)
                      \<and> (\<forall>targets expected. event = Some (Send_delete_request (Delete_start targets expected))
                           \<longrightarrow> Delete_component \<in> participants)
                      \<and> (\<forall>published reported_shards. event = Some (Receive_delete_done published reported_shards)
                           \<longrightarrow> Delete_component \<in> participants)"
      then obtain event where step: "sip_step (system_sip sys) event (system_sip sys')"
        and created': "system_created sys' = system_created sys \<union> event_snapshots event"
        and fresh: "event_snapshots event \<inter> system_created sys = {}" by blast
      show ?thesis
      proof (intro conjI ballI impI)
        from created created' show "snapshot_id \<in> system_created sys'" by auto
      next
        fix entry'
        assume member: "entry' \<in> set (entries (system_sip sys'))" and named: "snapshot entry' = snapshot_id"
        from sip_step_entries_grow[OF step member]
        show "nonqueued entry' (index, shard)"
        proof
          assume "\<exists>entry \<in> set (entries (system_sip sys)). entry_grows entry entry'"
          then obtain entry where "entry \<in> set (entries (system_sip sys))" "entry_grows entry entry'" by blast
          with started named show ?thesis by (auto simp: entry_grows_def)
        next
          assume "\<exists>new_snapshot keys. event = Some (Create_snapshot new_snapshot keys)
                                      \<and> snapshot entry' = new_snapshot
                                      \<and> (\<forall>key. shards entry' key \<noteq> None \<longrightarrow> key \<in> keys)"
          with fresh named created show ?thesis by (auto simp: event_snapshots_def)
        qed
      qed
    qed
  qed
qed

subsection \<open>The blobs named after a snapshot\<close>

text \<open>
  A finalize that is in flight keeps its snapshot until it ends, and it ends only from the position
  that emits its list.
\<close>

lemma system_step_finalize_position:
  assumes "system_step participants sys sys'" and "system_finalize sys = Some position"
  shows "(\<exists>position'. system_finalize sys' = Some position'
                      \<and> finalize_position_snapshot position' = finalize_position_snapshot position)
         \<or> (system_finalize sys' = None \<and> finalize_position_emitting position)"
proof (cases "Finalize_component \<in> participants")
  case False
  with assms show ?thesis using system_step_frame_locals by auto
next
  case True
  have internal: "\<And>shared1 event shared2 finalize_after.
      finalizer_step (system_finalize sys) shared1 event finalize_after shared2
      \<Longrightarrow> (\<forall>request. event \<noteq> Some (Finalize_requested request))
      \<Longrightarrow> (\<forall>request. event \<noteq> Some (Cleanup_emitted request))
      \<Longrightarrow> \<exists>position'. finalize_after = Some position'
                    \<and> finalize_position_snapshot position' = finalize_position_snapshot position"
  proof -
    fix shared1 event shared2 finalize_after
    assume step: "finalizer_step (system_finalize sys) shared1 event finalize_after shared2"
      and no_request: "\<forall>request. event \<noteq> Some (Finalize_requested request)"
      and no_emit: "\<forall>request. event \<noteq> Some (Cleanup_emitted request)"
    from step assms(2) no_request no_emit show "\<exists>position'. finalize_after = Some position'
                                                            \<and> finalize_position_snapshot position' = finalize_position_snapshot position"
      by (auto simp: finalizer_step_def finalize_read_existing_data_def finalize_write_metadata_blob_def
          finalize_start_def finalize_send_write_index_gen_def finalize_receive_published_def
          finalize_report_done_def finalize_emit_cleanup_list_def split: finalize_position.splits)
  qed
  from assms(1) True show ?thesis
  proof (cases rule: system_step.cases)
    case (finalize_alone finalize_after shared_after)
    with internal show ?thesis by auto
  next
    case (root_request_finalize request finalize_after root_after)
    with internal show ?thesis by auto
  next
    case (root_publish_finalize result root_after shared_after finalize_after)
    with internal show ?thesis by auto
  next
    case (finalize_request request sip_after finalize_after)
    from finalize_request have fstep: "finalizer_step
                                           (system_finalize sys)
                                           (finalize_view (system_common sys))
                                           (Some (Finalize_requested request))
                                           finalize_after
                                           (finalize_view (system_common sys))"
      by blast
    with assms(2) show ?thesis by (auto simp: finalizer_step_def finalize_start_def)
  next
    case (finalize_report response finalize_after sip_after)
    from finalize_report have fstep: "finalizer_step
                                          (system_finalize sys)
                                          (finalize_view (system_common sys))
                                          (Some (Finalize_reported response))
                                          finalize_after
                                          (finalize_view (system_common sys))"
      and eq: "sys' = sys\<lparr>system_sip := sip_after, system_finalize := finalize_after\<rparr>"
      by blast+
    from internal[OF fstep] eq show ?thesis by auto
  next
    case (finalize_list request finalize_after removal_after)
    from finalize_list have fstep: "finalizer_step
                                        (system_finalize sys)
                                        (finalize_view (system_common sys))
                                        (Some (Cleanup_emitted request))
                                        finalize_after
                                        (finalize_view (system_common sys))"
      and eq: "sys' = sys\<lparr>system_finalize := finalize_after, system_removal := removal_after\<rparr>"
      by blast+
    from fstep assms(2) eq show ?thesis
      by (cases request)
         (auto simp: finalizer_step_def finalize_emit_cleanup_list_def split: finalize_position.splits)
  qed auto
qed

text \<open>
  The entries of a step: an id that was minted before is held by an entry after the step only if it
  was held before, and a shard that had started has still started.
\<close>

lemma step_entries_started:
  assumes "snapshot_id \<in> system_created sys"
    and "\<forall>entry \<in> set (entries (system_sip sys)). snapshot entry = snapshot_id \<longrightarrow> nonqueued entry key"
    and "system_step participants sys sys'"
  shows "snapshot_id \<in> system_created sys'"
    and "\<forall>entry \<in> set (entries (system_sip sys')). snapshot entry = snapshot_id \<longrightarrow> nonqueued entry key"
proof -
  from system_step_sip_events[OF assms(3)] have
    "snapshot_id \<in> system_created sys'
     \<and> (\<forall>entry \<in> set (entries (system_sip sys')). snapshot entry = snapshot_id \<longrightarrow> nonqueued entry key)"
  proof
    assume "system_sip sys' = system_sip sys \<and> system_created sys' = system_created sys"
    with assms(1,2) show ?thesis by simp
  next
    assume "\<exists>event. sip_step (system_sip sys) event (system_sip sys')
                    \<and> system_created sys' = system_created sys \<union> event_snapshots event
                    \<and> event_snapshots event \<inter> system_created sys = {}
                    \<and> (\<forall>snapshot_id expected. event = Some (Send_finalize_request (Finalize_start snapshot_id expected))
                         \<longrightarrow> Finalize_component \<in> participants)
                    \<and> (\<forall>snapshot_id published. event = Some (Receive_finalize_response
                                                          (Finalize_done snapshot_id published))
                         \<longrightarrow> Finalize_component \<in> participants)
                    \<and> (\<forall>targets expected. event = Some (Send_delete_request (Delete_start targets expected))
                         \<longrightarrow> Delete_component \<in> participants)
                    \<and> (\<forall>published reported_shards. event = Some (Receive_delete_done published reported_shards)
                         \<longrightarrow> Delete_component \<in> participants)"
    then obtain event where step: "sip_step (system_sip sys) event (system_sip sys')"
      and created': "system_created sys' = system_created sys \<union> event_snapshots event"
      and fresh: "event_snapshots event \<inter> system_created sys = {}" by blast
    show ?thesis
    proof (intro conjI ballI impI)
      from assms(1) created' show "snapshot_id \<in> system_created sys'" by auto
    next
      fix entry'
      assume member: "entry' \<in> set (entries (system_sip sys'))" and named: "snapshot entry' = snapshot_id"
      from sip_step_entries_grow[OF step member] show "nonqueued entry' key"
      proof
        assume "\<exists>entry \<in> set (entries (system_sip sys)). entry_grows entry entry'"
        then obtain entry where member_old: "entry \<in> set (entries (system_sip sys))"
          and grows: "entry_grows entry entry'" by blast
        from grows have same_name: "snapshot entry = snapshot entry'" and
          carry: "\<forall>k. nonqueued entry k \<longrightarrow> nonqueued entry' k" by (simp_all add: entry_grows_def)
        from assms(2) member_old same_name named have "nonqueued entry key" by simp
        with carry show ?thesis by blast
      next
        assume "\<exists>new_snapshot keys. event = Some (Create_snapshot new_snapshot keys)
                                    \<and> snapshot entry' = new_snapshot
                                    \<and> (\<forall>key. shards entry' key \<noteq> None \<longrightarrow> key \<in> keys)"
        with fresh named assms(1) show ?thesis by (auto simp: event_snapshots_def)
      qed
    qed
  qed
  then show "snapshot_id \<in> system_created sys'"
    and "\<forall>entry \<in> set (entries (system_sip sys')). snapshot entry = snapshot_id \<longrightarrow> nonqueued entry key"
    by blast+
qed

text \<open>
  An id that was minted and is held by an entry after a step was held before it, or the step is not a
  create of it.
\<close>

lemma step_entry_snapshots:
  assumes "snapshot_id \<in> system_created sys" and "snapshot_id \<in> entry_snapshots (system_sip sys')"
    and "system_step participants sys sys'"
  shows "snapshot_id \<in> entry_snapshots (system_sip sys)"
  using system_step_sip_events[OF assms(3)]
proof
  assume "system_sip sys' = system_sip sys \<and> system_created sys' = system_created sys"
  with assms(2) show ?thesis by simp
next
  assume "\<exists>event. sip_step (system_sip sys) event (system_sip sys')
                  \<and> system_created sys' = system_created sys \<union> event_snapshots event
                  \<and> event_snapshots event \<inter> system_created sys = {}
                  \<and> (\<forall>snapshot_id expected. event = Some (Send_finalize_request (Finalize_start snapshot_id expected))
                       \<longrightarrow> Finalize_component \<in> participants)
                  \<and> (\<forall>snapshot_id published. event = Some (Receive_finalize_response
                                                        (Finalize_done snapshot_id published))
                       \<longrightarrow> Finalize_component \<in> participants)
                  \<and> (\<forall>targets expected. event = Some (Send_delete_request (Delete_start targets expected))
                       \<longrightarrow> Delete_component \<in> participants)
                  \<and> (\<forall>published reported_shards. event = Some (Receive_delete_done published reported_shards)
                       \<longrightarrow> Delete_component \<in> participants)"
  then obtain event where step: "sip_step (system_sip sys) event (system_sip sys')"
    and fresh: "event_snapshots event \<inter> system_created sys = {}" by blast
  from sip_step_entry_snapshots[OF step] assms(1,2) fresh
  show ?thesis
    by (auto split: option.splits sip_event.splits simp: event_snapshots_def)
qed

text \<open>
  A finalize that holds a snapshot keeps holding it while an entry has the snapshot, because its
  list is emitted only once the snapshot has left the entries.
\<close>

lemma finalize_holds_after:
  assumes "system_guarantee sys" and "link_finalize_slot sys"
    and "system_finalize sys = Some position"
    and "finalize_position_snapshot position \<in> system_created sys"
    and "system_step participants sys sys'"
    and "finalize_position_snapshot position \<in> entry_snapshots (system_sip sys')"
  shows "\<exists>position'. system_finalize sys' = Some position'
                     \<and> finalize_position_snapshot position' = finalize_position_snapshot position"
proof -
  from system_step_finalize_position[OF assms(5,3)]
  show ?thesis
  proof
    assume "\<exists>position'. system_finalize sys' = Some position'
                        \<and> finalize_position_snapshot position' = finalize_position_snapshot position"
    then show ?thesis .
  next
    assume "system_finalize sys' = None \<and> finalize_position_emitting position"
    with assms(2,3) have "finalize_position_snapshot position \<notin> entry_snapshots (system_sip sys)"
      by (auto simp: link_finalize_slot_def)
    with step_entry_snapshots[OF assms(4,6,5)] show ?thesis by blast
  qed
qed

lemma finalizer_step_new_snapshot_blob:
  assumes "finalizer_guarantee local shared" and "finalizer_step local shared event local' shared'"
    and "finalize_store shared' blob_name \<noteq> finalize_store shared blob_name"
    and "blob_derived_snapshot blob_name = Some snapshot_id"
  shows "\<exists>position. local = Some position
                    \<and> finalize_position_snapshot position = snapshot_id
                    \<and> (blob_name = Snapshot_info_blob snapshot_id
                       \<or> blob_name = Global_metadata_blob snapshot_id)"
  using assms(2) unfolding finalizer_step_def
proof (elim disjE conjE exE)
  assume "finalize_read_existing_data local shared local' shared'"
  with assms(3) show ?thesis
    by (auto simp: finalize_read_existing_data_def dest!: read_blob_store split: if_splits option.splits)
next
  assume write_step: "finalize_write_metadata_blob local shared local' shared'"
  from write_step obtain snapshot results expected existing metas outstanding written response repository_store' where
    position: "local = Some (Write_snapshot_metadata
                                 snapshot
                                 results
                                 expected
                                 existing
                                 metas
                                 outstanding)"
    and member: "written \<in> outstanding"
    and written: "(response, repository_store') \<in> write_blob
                                                      False
                                                      written
                                                      (metadata_blob_content written)
                                                      (finalize_store shared)"
    and "finalize_store shared' = repository_store'"
    unfolding finalize_write_metadata_blob_def by auto
  from assms(1) position have "outstanding \<subseteq> snapshot_metadata_blobs snapshot metas"
    by (auto simp: finalizer_guarantee_def)
  with member have in_metadata: "written \<in> snapshot_metadata_blobs snapshot metas" by blast
  from write_blob_overwrite[OF written] \<open>finalize_store shared' = repository_store'\<close> assms(3)
  have "blob_name = written" by (auto split: if_splits)
  with in_metadata assms(4) position show ?thesis
    by (auto simp: snapshot_metadata_blobs_def)
next
  fix snapshot expected
  assume "finalize_start snapshot expected local shared local' shared'"
  with assms(3) show ?thesis by (auto simp: finalize_start_def)
next
  fix new_data expected
  assume "finalize_send_write_index_gen new_data expected local shared local' shared'"
  with assms(3) show ?thesis by (auto simp: finalize_send_write_index_gen_def)
next
  fix new_generation
  assume "finalize_receive_published new_generation local shared local' shared'"
  with assms(3) show ?thesis by (auto simp: finalize_receive_published_def)
next
  fix snapshot new_generation
  assume "finalize_report_done snapshot new_generation local shared local' shared'"
  with assms(3) show ?thesis by (auto simp: finalize_report_done_def)
next
  fix cleanup_list
  assume "finalize_emit_cleanup_list cleanup_list local shared local' shared'"
  with assms(3) show ?thesis by (auto simp: finalize_emit_cleanup_list_def)
qed

lemma store_new_blob:
  assumes "system_guarantee sys" and "system_step participants sys sys'"
    and "system_store (system_common sys) blob_name = None"
    and "system_store (system_common sys') blob_name \<noteq> None"
    and "blob_derived_snapshot blob_name = Some snapshot_id"
  shows "(\<exists>index shard operation. system_shard sys (index, shard) = Some operation
                                  \<and> shard_position_target operation = (snapshot_id, index, shard)
                                  \<and> blob_name = Shard_snapshot_blob index shard snapshot_id)
         \<or> (\<exists>position. system_finalize sys = Some position
                       \<and> finalize_position_snapshot position = snapshot_id
                       \<and> (blob_name = Snapshot_info_blob snapshot_id
                          \<or> blob_name = Global_metadata_blob snapshot_id))"
proof -
  from system_step_store(2)[OF assms(1,2)] assms(3,4)
  have
    "new_blob_written participants (system_common sys) (system_common sys') blob_name" by blast
  with assms(5) have kind: "(Shard_component \<in> participants \<and> blob_shard blob_name \<noteq> None)
                            \<or> (Finalize_component \<in> participants \<and> is_metadata_blob blob_name)"
    by (cases blob_name) (auto simp: new_blob_written_def)
  from assms(1) have shard_g: "shard_guarantee (system_shard sys) (shard_view (system_common sys))"
    and finalize_g: "finalizer_guarantee (system_finalize sys) (finalize_view (system_common sys))"
    by (simp_all add: system_guarantee_def)
  from kind show ?thesis
  proof
    assume "Shard_component \<in> participants \<and> blob_shard blob_name \<noteq> None"
    then have shard_in: "Shard_component \<in> participants" by simp
    from assms(2) shard_in show ?thesis
    proof (cases rule: system_step.cases)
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
      from assms(3,4) eq have "shard_store shared_after blob_name \<noteq> shard_store (shard_view (system_common sys)) blob_name"
        by (auto simp: shard_inject_def shard_view_def)
      from shard_step_new_snapshot_blob[OF step this assms(5)]
      show ?thesis by auto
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
          system_common := (shard_inject shared_after (system_common sys))\<lparr>
            system_results := record_shard_result result (system_results (system_common sys))\<rparr>
        \<rparr>"
        by blast+
      from assms(3,4) eq have "shard_store shared_after blob_name \<noteq> shard_store (shard_view (system_common sys)) blob_name"
        by (auto simp: shard_inject_def shard_view_def)
      from shard_step_new_snapshot_blob[OF step this assms(5)]
      show ?thesis by auto
    qed auto
  next
    assume "Finalize_component \<in> participants \<and> is_metadata_blob blob_name"
    then have fin_in: "Finalize_component \<in> participants" by simp
    from assms(2) fin_in show ?thesis
    proof (cases rule: system_step.cases)
      case (finalize_alone finalize_after shared_after)
      from finalize_alone have step: "finalizer_step
                                          (system_finalize sys)
                                          (finalize_view (system_common sys))
                                          None
                                          finalize_after
                                          shared_after"
        and eq: "sys' = sys\<lparr>
          system_finalize := finalize_after,
          system_common   := finalize_inject shared_after (system_common sys)
        \<rparr>"
        by blast+
      from assms(3,4) eq have "finalize_store shared_after blob_name
            \<noteq> finalize_store (finalize_view (system_common sys)) blob_name"
        by (auto simp: finalize_inject_def finalize_view_def)
      from finalizer_step_new_snapshot_blob[OF finalize_g step this assms(5)]
      show ?thesis by auto
    next
      case (root_publish_finalize result root_after shared_after finalize_after)
      from root_publish_finalize have step: "root_protocol_step
                                                 (system_root sys)
                                                 (root_view (system_common sys))
                                                 (Some (Root_answered result))
                                                 root_after
                                                 shared_after"
        and eq: "sys' = sys\<lparr>
          system_root     := root_after,
          system_finalize := finalize_after,
          system_common   := root_inject shared_after (system_common sys)
        \<rparr>"
        by blast+
      from root_step_store[OF step] assms(3,4,5) eq
      show ?thesis
        by (cases blob_name) (auto simp: root_inject_def root_view_def split: if_splits)
    qed (use assms(3,4) in auto)
  qed
qed

lemma shard_record_marker:
  assumes "shard_guarantee records shared" and "records key = Some operation"
    and "shard_position_target operation = (snapshot_id, index, shard)"
  shows "\<exists>previous. Init_marker snapshot_id index shard previous \<in> shard_markers shared"
proof -
  from shard_guarantee_sound[OF assms(1,2)] have "shard_position_ok shared operation"
    by (simp add: shard_record_sound_def)
  with assms(3) show ?thesis
    by (cases operation) (auto simp: shard_assigned_def)
qed

subsection \<open>The blobs named after a snapshot belong to a minted snapshot\<close>

text \<open>
  A shard-level snapshot blob belongs to a snapshot whose entry has the shard started, and the
  metadata blobs to a snapshot whose entry the finalize holds for as long as an entry has it.
\<close>

definition link_store :: "system \<Rightarrow> bool"
  where "link_store sys =
    ((\<forall>snapshot_id.
        (system_store (system_common sys) (Snapshot_info_blob snapshot_id) \<noteq> None
         \<or> system_store (system_common sys) (Global_metadata_blob snapshot_id) \<noteq> None)
        \<longrightarrow> snapshot_id \<in> system_created sys
          \<and> (snapshot_id \<in> entry_snapshots (system_sip sys)
              \<longrightarrow> (\<exists>position. system_finalize sys = Some position
                            \<and> finalize_position_snapshot position = snapshot_id)))
     \<and> (\<forall>index shard snapshot_id.
          system_store (system_common sys) (Shard_snapshot_blob index shard snapshot_id) \<noteq> None
          \<longrightarrow> snapshot_id \<in> system_created sys
            \<and> (\<forall>entry \<in> set (entries (system_sip sys)). snapshot entry = snapshot_id
                 \<longrightarrow> nonqueued entry (index, shard))))"

lemma link_store_initial:
  assumes "system_initial sys"
  shows "link_store sys"
proof -
  from assms have "system_store (system_common sys) = Map.empty"
    by (simp add: system_initial_def shard_initial_def shard_view_def)
  then show ?thesis by (simp add: link_store_def)
qed

lemma link_store_step:
  assumes "system_guarantee sys" and "live_entries_created sys" and "link_finalize_created sys"
    and "link_finalize_slot sys" and "link_markers sys" and "link_store sys"
    and "system_step participants sys sys'"
  shows "link_store sys'"
proof -
  from system_step_sip_events[OF assms(7)] have grows: "system_created sys \<subseteq> system_created sys'"
    by auto
  have metadata: "\<And>snapshot_id blob_name. blob_name = Snapshot_info_blob snapshot_id
                                          \<or> blob_name = Global_metadata_blob snapshot_id \<Longrightarrow>
      system_store (system_common sys') blob_name \<noteq> None \<Longrightarrow>
      snapshot_id \<in> system_created sys'
      \<and> (snapshot_id \<in> entry_snapshots (system_sip sys')
          \<longrightarrow> (\<exists>position. system_finalize sys' = Some position
                        \<and> finalize_position_snapshot position = snapshot_id))"
  proof -
    fix snapshot_id blob_name
    assume named: "blob_name = Snapshot_info_blob snapshot_id
                   \<or> blob_name = Global_metadata_blob snapshot_id"
      and present: "system_store (system_common sys') blob_name \<noteq> None"
    have derived: "blob_derived_snapshot blob_name = Some snapshot_id" using named by auto
    show "snapshot_id \<in> system_created sys'
          \<and> (snapshot_id \<in> entry_snapshots (system_sip sys')
              \<longrightarrow> (\<exists>position. system_finalize sys' = Some position
                            \<and> finalize_position_snapshot position = snapshot_id))"
    proof (cases "system_store (system_common sys) blob_name = None")
      case True
      from store_new_blob[OF assms(1,7) True present derived] named
      obtain position where
        position: "system_finalize sys = Some position"
        and snap: "finalize_position_snapshot position = snapshot_id"
        by auto
      from assms(3) position snap have created: "snapshot_id \<in> system_created sys"
        by (auto simp: link_finalize_created_def)
      from finalize_holds_after[OF assms(1,4) position _ assms(7)] created snap grows
      show ?thesis
        by auto
    next
      case False
      from assms(6) False named have old: "snapshot_id \<in> system_created sys
                                           \<and> (snapshot_id \<in> entry_snapshots (system_sip sys)
                                               \<longrightarrow> (\<exists>position. system_finalize sys = Some position
                                                             \<and> finalize_position_snapshot position = snapshot_id))"
        unfolding link_store_def by auto
      then have created: "snapshot_id \<in> system_created sys" by simp
      show ?thesis
      proof (intro conjI impI)
        from created grows show "snapshot_id \<in> system_created sys'" by blast
      next
        assume "snapshot_id \<in> entry_snapshots (system_sip sys')"
        from step_entry_snapshots[OF created this assms(7)] old
        obtain position where
          position: "system_finalize sys = Some position"
          and snap: "finalize_position_snapshot position = snapshot_id" by blast
        from finalize_holds_after[OF assms(1,4) position _ assms(7)] created snap
          \<open>snapshot_id \<in> entry_snapshots (system_sip sys')\<close> show
          "\<exists>position. system_finalize sys' = Some position
                      \<and> finalize_position_snapshot position = snapshot_id"
          by auto
      qed
    qed
  qed
  show ?thesis
    unfolding link_store_def
  proof (rule conjI)
    show "\<forall>snapshot_id.
        (system_store (system_common sys') (Snapshot_info_blob snapshot_id) \<noteq> None
         \<or> system_store (system_common sys') (Global_metadata_blob snapshot_id) \<noteq> None)
        \<longrightarrow> snapshot_id \<in> system_created sys'
          \<and> (snapshot_id \<in> entry_snapshots (system_sip sys')
              \<longrightarrow> (\<exists>position. system_finalize sys' = Some position
                            \<and> finalize_position_snapshot position = snapshot_id))"
    proof (intro allI impI)
    fix snapshot_id
    assume "system_store (system_common sys') (Snapshot_info_blob snapshot_id) \<noteq> None
            \<or> system_store (system_common sys') (Global_metadata_blob snapshot_id) \<noteq> None"
    then show "snapshot_id \<in> system_created sys'
               \<and> (snapshot_id \<in> entry_snapshots (system_sip sys')
                   \<longrightarrow> (\<exists>position. system_finalize sys' = Some position
                                 \<and> finalize_position_snapshot position = snapshot_id))"
    proof (elim disjE)
      assume "system_store (system_common sys') (Snapshot_info_blob snapshot_id) \<noteq> None"
      from metadata[where snapshot_id=snapshot_id and blob_name="Snapshot_info_blob snapshot_id"] this show ?thesis by simp
    next
      assume "system_store (system_common sys') (Global_metadata_blob snapshot_id) \<noteq> None"
      from metadata[where snapshot_id=snapshot_id and blob_name="Global_metadata_blob snapshot_id"] this show ?thesis by simp
    qed
    qed
  next
    show "\<forall>index shard snapshot_id.
          system_store (system_common sys') (Shard_snapshot_blob index shard snapshot_id) \<noteq> None
          \<longrightarrow> snapshot_id \<in> system_created sys'
            \<and> (\<forall>entry \<in> set (entries (system_sip sys')). snapshot entry = snapshot_id
                 \<longrightarrow> nonqueued entry (index, shard))"
    proof (intro allI impI)
    fix index shard snapshot_id
    assume present: "system_store (system_common sys') (Shard_snapshot_blob index shard snapshot_id) \<noteq> None"
    have derived: "blob_derived_snapshot (Shard_snapshot_blob index shard snapshot_id) = Some snapshot_id"
      by simp
    have facts: "snapshot_id \<in> system_created sys
                 \<and> (\<forall>entry \<in> set (entries (system_sip sys)). snapshot entry = snapshot_id
                      \<longrightarrow> nonqueued entry (index, shard))"
    proof (cases "system_store (system_common sys) (Shard_snapshot_blob index shard snapshot_id) = None")
      case True
      from store_new_blob[OF assms(1,7) True present derived]
      obtain index' shard' operation where
        in_flight: "system_shard sys (index', shard') = Some operation"
        and target: "shard_position_target operation = (snapshot_id, index', shard')"
        and "Shard_snapshot_blob index shard snapshot_id
             = Shard_snapshot_blob index' shard' snapshot_id"
        by auto
      then have same_key: "index' = index" "shard' = shard" by simp_all
      from assms(1) have "shard_guarantee (system_shard sys) (shard_view (system_common sys))"
        by (simp add: system_guarantee_def)
      from shard_record_marker[OF this in_flight target] same_key
      obtain previous where
        "Init_marker snapshot_id index shard previous \<in> system_markers (system_common sys)"
        by (auto simp: shard_view_def)
      with assms(5) show ?thesis by (auto simp: link_markers_def)
    next
      case False
      with assms(6) show ?thesis unfolding link_store_def by blast
    qed
    from facts have created: "snapshot_id \<in> system_created sys"
      and started: "\<forall>entry \<in> set (entries (system_sip sys)). snapshot entry = snapshot_id
                       \<longrightarrow> nonqueued entry (index, shard)" by blast+
    from step_entries_started[OF created started assms(7)]
    show
      "snapshot_id \<in> system_created sys'
       \<and> (\<forall>entry \<in> set (entries (system_sip sys')). snapshot entry = snapshot_id
            \<longrightarrow> nonqueued entry (index, shard))"
      by blast
  qed
  qed
qed

lemma sip_step_entry_indices:
  assumes "sip_step state event state'"
  shows "entry_indices state' \<subseteq> entry_indices state \<union> event_indices event"
proof
  fix index
  assume "index \<in> entry_indices state'"
  then obtain entry' shard where member: "entry' \<in> set (entries state')"
    and named: "shards entry' (index, shard) \<noteq> None" by (auto simp: entry_indices_def)
  from sip_step_entries_grow[OF assms member] show "index \<in> entry_indices state \<union> event_indices event"
  proof
    assume "\<exists>entry \<in> set (entries state). entry_grows entry entry'"
    then obtain entry where old_member: "entry \<in> set (entries state)" and grows: "entry_grows entry entry'"
      by blast
    from grows have dom: "\<forall>key. shards entry' key \<noteq> None \<longrightarrow> shards entry key \<noteq> None"
      by (simp add: entry_grows_def)
    from dom named have "shards entry (index, shard) \<noteq> None" by blast
    with old_member show ?thesis unfolding entry_indices_def by blast
  next
    assume "\<exists>snapshot_id keys. event = Some (Create_snapshot snapshot_id keys)
                               \<and> snapshot entry' = snapshot_id
                               \<and> (\<forall>key. shards entry' key \<noteq> None \<longrightarrow> key \<in> keys)"
    then obtain snapshot_id keys where event: "event = Some (Create_snapshot snapshot_id keys)"
      and keyed: "\<forall>key. shards entry' key \<noteq> None \<longrightarrow> key \<in> keys" by blast
    from keyed named have "(index, shard) \<in> keys" by blast
    then have "index \<in> fst ` keys" by (auto intro: image_eqI[of index fst "(index, shard)"])
    with event show ?thesis by (simp add: event_indices_def)
  qed
qed

subsection \<open>The entries name minted index ids\<close>

definition link_entries_minted :: "system \<Rightarrow> bool"
  where "link_entries_minted sys = (entry_indices (system_sip sys) \<subseteq> system_minted_indices sys)"

lemma link_entries_minted_initial:
  assumes "system_initial sys"
  shows "link_entries_minted sys"
  using assms
  by (simp add: link_entries_minted_def entry_indices_def system_initial_def sip_initial_def initial_sip_state_def)

lemma system_step_minted:
  assumes "system_step participants sys sys'"
  shows "(system_sip sys' = system_sip sys \<and> system_minted_indices sys' = system_minted_indices sys)
         \<or> (\<exists>event. sip_step (system_sip sys) event (system_sip sys')
                    \<and> system_minted_indices sys' = system_minted_indices sys \<union> event_indices event)"
  using assms
  by (cases rule: system_step.cases) (auto simp: event_indices_def)

lemma link_entries_minted_step:
  assumes "link_entries_minted sys" and "system_step participants sys sys'"
  shows "link_entries_minted sys'"
  using system_step_minted[OF assms(2)]
proof
  assume "system_sip sys' = system_sip sys \<and> system_minted_indices sys' = system_minted_indices sys"
  with assms(1) show ?thesis by (simp add: link_entries_minted_def)
next
  assume "\<exists>event. sip_step (system_sip sys) event (system_sip sys')
                  \<and> system_minted_indices sys' = system_minted_indices sys \<union> event_indices event"
  then obtain event where step: "sip_step (system_sip sys) event (system_sip sys')"
    and minted: "system_minted_indices sys' = system_minted_indices sys \<union> event_indices event" by blast
  from sip_step_entry_indices[OF step] assms(1) minted
  show ?thesis
    by (auto simp: link_entries_minted_def)
qed

subsection \<open>The links together\<close>

definition snapshot_links :: "system \<Rightarrow> bool"
  where "snapshot_links sys =
    (live_entries_created sys
     \<and> link_finalize_created sys
     \<and> link_finalize_slot sys
     \<and> link_delete_slot sys
     \<and> link_markers sys
     \<and> link_store sys
     \<and> link_entries_minted sys)"

lemma snapshot_links_initial:
  assumes "system_initial sys"
  shows "snapshot_links sys"
  using assms
  by (simp add: snapshot_links_def live_entries_created_initial link_finalize_created_initial
      link_slots_initial link_markers_initial link_store_initial link_entries_minted_initial)

lemma snapshot_links_step:
  assumes "system_guarantee sys" and "snapshot_links sys" and "system_step participants sys sys'"
  shows "snapshot_links sys'"
proof -
  from assms(2) have created: "live_entries_created sys" and finalize_created: "link_finalize_created sys"
    and finalize_slot: "link_finalize_slot sys" and delete_slot: "link_delete_slot sys"
    and markers: "link_markers sys" and store: "link_store sys" and minted: "link_entries_minted sys"
    by (simp_all add: snapshot_links_def)
  from live_entries_created_step[OF created assms(3)] link_finalize_created_step[OF created finalize_created assms(3)]
    link_finalize_slot_step[OF assms(1) finalize_created finalize_slot assms(3)]
    link_delete_slot_step[OF delete_slot assms(3)] link_markers_step[OF assms(1) created markers assms(3)]
    link_store_step[OF assms(1) created finalize_created finalize_slot markers store assms(3)]
    link_entries_minted_step[OF minted assms(3)]
  show ?thesis by (simp add: snapshot_links_def)
qed

subsection \<open>The blobs a delete has listed\<close>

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
                                                                 \<longrightarrow> (\<exists>position. system_finalize sys = Some position
                                                                               \<and> finalize_position_snapshot position = snapshot_id))"
      unfolding link_store_def by blast
    show ?thesis
    proof (intro conjI notI)
      from link show "snapshot_id \<in> system_created sys" by simp
    next
      assume member: "snapshot_id \<in> entry_snapshots (system_sip sys)"
      with link obtain position where position: "system_finalize sys = Some position"
        and snap: "finalize_position_snapshot position = snapshot_id" by blast
      from finalize_slot position have slot: "if finalize_position_emitting position
          then finalize_position_snapshot position \<notin> entry_snapshots (system_sip sys)
          else \<exists>expected. write_task (system_sip sys)
                        = Write_finalizing (finalize_position_snapshot position) expected"
        by (simp add: link_finalize_slot_def)
      show False
      proof (cases "finalize_position_emitting position")
        case True
        with slot snap member show False by simp
      next
        case False
        with slot assms(3) show False by auto
      qed
    qed
  next
    case (Global_metadata_blob other)
    with assms(5) have named: "other = snapshot_id" by simp
    from store assms(4) Global_metadata_blob named
    have link: "snapshot_id \<in> system_created sys
                \<and> (snapshot_id \<in> entry_snapshots (system_sip sys)
                    \<longrightarrow> (\<exists>position. system_finalize sys = Some position
                                  \<and> finalize_position_snapshot position = snapshot_id))"
      unfolding link_store_def by blast
    show ?thesis
    proof (intro conjI notI)
      from link show "snapshot_id \<in> system_created sys" by simp
    next
      assume member: "snapshot_id \<in> entry_snapshots (system_sip sys)"
      with link obtain position where position: "system_finalize sys = Some position"
        and snap: "finalize_position_snapshot position = snapshot_id" by blast
      from finalize_slot position have slot: "if finalize_position_emitting position
          then finalize_position_snapshot position \<notin> entry_snapshots (system_sip sys)
          else \<exists>expected. write_task (system_sip sys)
                        = Write_finalizing (finalize_position_snapshot position) expected"
        by (simp add: link_finalize_slot_def)
      show False
      proof (cases "finalize_position_emitting position")
        case True
        with slot snap member show False by simp
      next
        case False
        with slot assms(3) show False by auto
      qed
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
      then obtain status where "shards entry (index, shard) = Some status" "status \<noteq> Snapshots_In_Progress.Shard_queued"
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
        case (root_publish_delete result root_after shared_after delete_after)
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
  where "has_active entry key = (\<exists>generation. shards entry key = Some (Snapshots_In_Progress.Shard_init generation))"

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
  proof (cases "shards first other = Some Snapshots_In_Progress.Shard_queued")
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
      by (auto simp: has_active_def Let_def intro!: bexI[of _ "first\<lparr>shards := \<lambda>key. if shards first key = Some Snapshots_In_Progress.Shard_queued
                                                                                        \<and> key \<notin> started then Some (Snapshots_In_Progress.Shard_init (start_generation key)) else shards first key\<rparr>"])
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
         \<or> (\<exists>generation. event = Some (Receive_shard_result (Shard_snapshot_result
                                                                 (snapshot entry)
                                                                 (fst key)
                                                                 (snd key)
                                                                 (Shard_snapshot_success generation))))"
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
        by (auto simp: has_active_def intro!: bexI[of _ "entry\<lparr>shards := (shards entry)((index, shard) \<mapsto> Snapshots_In_Progress.Shard_success generation)\<rparr>"])
    qed
  next
    assume "entry \<in> set after"
    from hand_over_shard_active[OF this assms(3), of "(index, shard)" generation] update_shard_snapshot_status
    show ?thesis by auto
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
    with \<open>entry = entry0\<close> assms(3) show False unfolding completed_def has_active_def by blast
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
  case (finish_delete_snapshots generation new_shard_generations before deletion after)
  from start_queued_shards_active[OF assms(2,3), of "inflight_generation new_shard_generations (entries state)" "{}"]
  obtain mid where "mid \<in> set (start_queued_shards
                                   (inflight_generation new_shard_generations (entries state))
                                   {}
                                   (entries state))" "snapshot mid = snapshot entry" "has_active mid key" by blast
  from rebase_entries_active[OF this(1) this(3)] this(2) finish_delete_snapshots
  show ?thesis
    by (auto simp: finish_delete_state_def Let_def)
qed (use assms(2,3) in \<open>auto intro!: bexI[of _ entry]\<close>)

lemma system_markers_new:
  assumes "system_step participants sys sys'"
    and "marker \<in> system_markers (system_common sys')" and "marker \<notin> system_markers (system_common sys)"
  shows "\<exists>entry index shard previous. entry \<in> set (entries (system_sip sys))
                                      \<and> shards entry (index, shard) = Some (Snapshots_In_Progress.Shard_init previous)
                                      \<and> marker = Init_marker (snapshot entry) index shard previous
                                      \<and> system_sip sys' = system_sip sys"
  using assms(1)
proof (cases rule: system_step.cases)
  case (publish_markers marker_entry marker_index marker_shard marker_previous)
  with assms(2,3) show ?thesis by auto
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
      system_common := (shard_inject shared_after (system_common sys))\<lparr>
        system_results := record_shard_result result (system_results (system_common sys))\<rparr>
    \<rparr>"
    by blast+
  from step_frame[OF step] assms(2,3) eq show ?thesis by (auto simp: shard_inject_def shard_view_def)
qed (use assms(2,3) in \<open>auto simp: root_inject_def finalize_inject_def delete_inject_def
       removal_inject_def restore_inject_def\<close>)

lemma shard_result_removes_markers:
  assumes "shard_snapshotter_step
               records
               shared
               (Some (Shard_snapshot_result snapshot_id index shard outcome))
               records'
               shared'"
  shows "\<And>previous. Init_marker snapshot_id index shard previous \<notin> shard_markers shared'"
  using assms
  by (auto simp: shard_snapshotter_step_def report_shard_result_def)

end
