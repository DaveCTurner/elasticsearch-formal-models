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
    (snapshot entry' = snapshot entry \<and> (\<forall>key. nonqueued entry key \<longrightarrow> nonqueued entry' key))"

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
  have "\<And>key. nonqueued entry key \<Longrightarrow> nonqueued (rewrite_generations finished entry) key"
    by (auto simp: nonqueued_def rewrite_generations_def split: option.splits shard_status.splits)
  then show ?thesis by (simp add: entry_grows_def rewrite_generations_def)
qed

lemma sip_step_entries_grow:
  assumes "sip_step state event state'" and "entry' \<in> set (entries state')"
  shows "(\<exists>entry \<in> set (entries state). entry_grows entry entry')
         \<or> (\<exists>snapshot_id keys. event = Some (Create_snapshot snapshot_id keys)
                               \<and> snapshot entry' = snapshot_id)"
  using assms(1)
proof (cases rule: sip_step.cases)
  case (create_snapshot snapshot_id keys)
  with assms(2) show ?thesis by (auto dest: entry_grows_in)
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
                     \<and> (\<not> finalize_position_emitting position' \<longrightarrow> \<not> finalize_position_emitting position))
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

end
