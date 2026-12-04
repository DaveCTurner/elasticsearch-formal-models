theory System_Entry_Links
  imports System_Discharge
begin

section \<open>The links from the master's entries to the store\<close>

text \<open>
  The clauses of the live set that name a snapshot need to know which snapshots exist and where
  their blobs come from. They are links between the master's entries, the statuses it publishes, the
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

lemma entry_snapshots_slot [simp]:
  "entry_snapshots (state\<lparr>write_task := slot\<rparr>) = entry_snapshots state"
  by (simp add: entry_snapshots_def)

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
         \<union> (case event of Some (Create_snapshot snapshot_id source keys) \<Rightarrow> {snapshot_id} | _ \<Rightarrow> {})"
  using assms
proof (cases rule: sip_step.cases)
  case (create_snapshot snapshot_id source keys)
  then show ?thesis by (auto simp: entry_snapshots_map)
next
  case (update_shard_snapshot_status snapshot_id index shard generation before entry after previous)
  then show ?thesis
    by (auto simp: entry_snapshots_map hand_over_shard_snapshots[of _ _ after]
        hand_over_shard_snapshots[of _ _ "[]"])
next
  case (update_shard_snapshot_failed snapshot_id index shard before entry after previous)
  then show ?thesis
    by (auto simp: entry_snapshots_map hand_over_shard_snapshots[of _ _ after]
        hand_over_shard_snapshots[of _ _ "[]"])
next
  case (finalize_snapshot_done snapshot_id generation before entry after)
  then show ?thesis
    by (auto simp: entry_snapshots_map finalize_snapshot_state_def Let_def rebase_entries_snapshots
        rewrite_generations_snapshot comp_def)
  next
  case (finalize_snapshot_failed snapshot_id expected before entry after)
  then show ?thesis
    by (auto simp: entry_snapshots_map finalize_snapshot_state_def Let_def rebase_entries_snapshots
        rewrite_generations_snapshot comp_def)
next
  case (publish_delete_snapshots generation new_shard_generations)
  then show ?thesis
    by (auto simp: entry_snapshots_map publish_delete_state_def Let_def rebase_entries_snapshots)
next
  case (finish_delete_snapshots generation before deletion after)
  then show ?thesis
    by (auto simp: entry_snapshots_map finish_delete_state_def fail_delete_state_def Let_def start_queued_shards_snapshots)
  next
  case (finish_delete_failed expected before deletion after)
  then show ?thesis
    by (auto simp: entry_snapshots_map fail_delete_state_def Let_def start_queued_shards_snapshots)
next
  case (resolve_safe_generation generation)
  then show ?thesis by (auto simp: entry_snapshots_map rebase_entries_snapshots)
next
  case (delete_snapshots_add_to_waiting targets before deletion after)
  then show ?thesis using abort_entries_snapshots[of targets "entries state"]
    by (auto simp: entry_snapshots_map set_map)
next
  case (delete_snapshots_new_entry targets)
  then show ?thesis using abort_entries_snapshots[of targets "entries state"]
    by (auto simp: entry_snapshots_map set_map)
next
  case (delete_snapshots_aborted_only targets)
  then show ?thesis using abort_entries_snapshots[of targets "entries state"]
    by (auto simp: entry_snapshots_map set_map)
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
         \<or> ((system_takeover sys sys' \<or> system_restart sys sys')
            \<and> system_created sys' = system_created sys)
         \<or> (\<exists>event. sip_step (system_sip sys) event (system_sip sys')
                    \<and> system_created sys' = system_created sys \<union> event_snapshots event)"
  using assms
  by (cases rule: system_step.cases) (auto simp: event_snapshots_def system_takeover_def)

lemma live_entries_created_step:
  assumes "live_entries_created sys" and "system_step participants sys sys'"
  shows "live_entries_created sys'"
  using system_step_sip_created[OF assms(2)]
proof (elim disjE)
  assume "system_sip sys' = system_sip sys \<and> system_created sys' = system_created sys"
  with assms(1) show ?thesis by (simp add: live_entries_created_def)
next
  assume "(system_takeover sys sys' \<or> system_restart sys sys')
          \<and> system_created sys' = system_created sys"
  with assms(1) show ?thesis
    by (auto simp: live_entries_created_def entry_snapshots_def system_takeover_def)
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
                                         \<and> status \<noteq> Shard_Snapshot_Status.Shard_queued)"

definition entry_grows :: "snapshot_entry \<Rightarrow> snapshot_entry \<Rightarrow> bool"
  where "entry_grows entry entry' =
    (snapshot entry' = snapshot entry
     \<and> (\<forall>key. nonqueued entry key \<longrightarrow> nonqueued entry' key)
     \<and> (\<forall>key. shards entry' key \<noteq> None \<longrightarrow> shards entry key \<noteq> None))"

lemma entry_grows_refl: "entry_grows entry entry"
  by (simp add: entry_grows_def)

lemma entry_grows_in: "entry \<in> set entries_list \<Longrightarrow> \<exists>other \<in> set entries_list. entry_grows other entry"
  by (auto intro: bexI[of _ entry] simp: entry_grows_refl)

lemma abort_entry_grows: "entry_grows entry (abort_entry entry)"
  unfolding entry_grows_def nonqueued_def abort_entry_def abort_status_def
  by (auto split: if_splits)

lemma abort_entries_grows:
  "entry' \<in> set (abort_entries targets entries_list) \<Longrightarrow> \<exists>entry \<in> set entries_list. entry_grows entry entry'"
  by (auto dest!: abort_entries_member intro: abort_entry_grows entry_grows_refl)

lemma hand_over_shard_grows:
  "entry' \<in> set (hand_over_shard key shard_generation entries_list)
    \<Longrightarrow> \<exists>entry \<in> set entries_list. entry_grows entry entry'"
proof (induct entries_list)
  case Nil
  then show ?case by simp
next
  case (Cons first rest)
  show ?case
  proof (cases "shards first key = Some Shard_Snapshot_Status.Shard_queued")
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
  from Cons.prems have "entry' = first\<lparr>shards := \<lambda>key. if shards first key = Some Shard_Snapshot_Status.Shard_queued
                                                          \<and> key \<notin> started
                                  then Some (Shard_Snapshot_Status.Shard_init (start_generation key)) else shards first key\<rparr>
                        \<or> entry' \<in> set (start_queued_shards
                                            start_generation
                                            (started \<union> {key. shards first key = Some Shard_Snapshot_Status.Shard_queued
                                                        \<and> key \<notin> started})
                                            rest)"
    by (auto simp: Let_def)
  then show ?case
  proof
    assume "entry' = first\<lparr>shards := \<lambda>key. if shards first key = Some Shard_Snapshot_Status.Shard_queued
                                              \<and> key \<notin> started
                                  then Some (Shard_Snapshot_Status.Shard_init (start_generation key)) else shards first key\<rparr>"
    then show ?thesis by (auto simp: entry_grows_def nonqueued_def intro!: bexI[of _ first])
  next
    assume "entry' \<in> set (start_queued_shards
                              start_generation
                              (started \<union> {key. shards first key = Some Shard_Snapshot_Status.Shard_queued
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
    by (auto simp: nonqueued_def rewrite_generations_def split: option.splits Shard_Snapshot_Status.shard_snapshot_status.splits)
  have dom: "\<And>key. shards (rewrite_generations finished entry) key \<noteq> None \<Longrightarrow> shards entry key \<noteq> None"
  proof -
    fix key
    assume "shards (rewrite_generations finished entry) key \<noteq> None"
    then show "shards entry key \<noteq> None"
      by (cases "shards entry key") (auto simp: rewrite_generations_def split: option.splits Shard_Snapshot_Status.shard_snapshot_status.splits)
  qed
  from nonq dom show ?thesis by (simp add: entry_grows_def rewrite_generations_def)
qed

lemma sip_step_entries_grow:
  assumes "sip_step state event state'" and "entry' \<in> set (entries state')"
  shows "(\<exists>entry \<in> set (entries state). entry_grows entry entry')
         \<or> (\<exists>snapshot_id source keys. event = Some (Create_snapshot snapshot_id source keys)
                                      \<and> snapshot entry' = snapshot_id
                                      \<and> (\<forall>key. shards entry' key \<noteq> None \<longrightarrow> key \<in> keys))"
  using assms(1)
proof (cases rule: sip_step.cases)
  case (create_snapshot snapshot_id source keys)
  with assms(2) show ?thesis by (auto dest: entry_grows_in split: if_splits)
next
  case (update_shard_snapshot_status snapshot_id index shard generation before entry after previous)
  with assms(2) have "entry' \<in> set before
                      \<or> entry' \<in> set (hand_over_shard (index, shard) generation after)
                      \<or> entry' = entry\<lparr>shards := (shards entry)((index, shard) \<mapsto> Shard_Snapshot_Status.Shard_success generation)\<rparr>"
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
    assume "entry' = entry\<lparr>shards := (shards entry)((index, shard) \<mapsto> Shard_Snapshot_Status.Shard_success generation)\<rparr>"
    with update_shard_snapshot_status show ?thesis
      by (auto simp: entry_grows_def nonqueued_def intro!: bexI[of _ entry])
  qed
next
  case (update_shard_snapshot_failed snapshot_id index shard before entry after previous)
  with assms(2) have "entry' \<in> set before
                      \<or> entry' \<in> set (hand_over_shard (index, shard) previous after)
                      \<or> entry' = entry\<lparr>shards := (shards entry)((index, shard) \<mapsto> Shard_failed)\<rparr>"
    by auto
  then show ?thesis
  proof (elim disjE)
    assume "entry' \<in> set before"
    with update_shard_snapshot_failed show ?thesis by (auto dest: entry_grows_in)
  next
    assume "entry' \<in> set (hand_over_shard (index, shard) previous after)"
    from hand_over_shard_grows[OF this] update_shard_snapshot_failed
    show ?thesis by auto
  next
    assume "entry' = entry\<lparr>shards := (shards entry)((index, shard) \<mapsto> Shard_failed)\<rparr>"
    with update_shard_snapshot_failed show ?thesis
      by (auto simp: entry_grows_def nonqueued_def intro!: bexI[of _ entry])
  qed
next
  case (mark_shard_missing before entry after index shard)
  with assms(2) have "entry' \<in> set before
                      \<or> entry' \<in> set (after)
                      \<or> entry' = entry\<lparr>shards := (shards entry)((index, shard) \<mapsto> Shard_missing)\<rparr>"
    by auto
  then show ?thesis
  proof (elim disjE)
    assume "entry' \<in> set before"
    with mark_shard_missing show ?thesis by (auto dest: entry_grows_in)
  next
    assume "entry' \<in> set (after)"
    with mark_shard_missing show ?thesis by (auto dest: entry_grows_in)
  next
    assume "entry' = entry\<lparr>shards := (shards entry)((index, shard) \<mapsto> Shard_missing)\<rparr>"
    with mark_shard_missing show ?thesis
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
  case (finalize_snapshot_failed snapshot_id expected before entry after)
  with assms(2) have rebased: "entry' \<in> set (rebase_entries
                                                 (safe_generation state)
                                                 (safe_generation state)
                                                 (map (rewrite_generations entry) before @ after))"
    by (auto simp: finalize_snapshot_state_def Let_def)
  from rebase_entries_grows[OF rebased] obtain mid where
    mid: "mid \<in> set (map (rewrite_generations entry) before @ after)" "entry_grows mid entry'" by blast
  from mid(1) have "(\<exists>old \<in> set before. mid = rewrite_generations entry old) \<or> mid \<in> set after" by auto
  then show ?thesis
  proof
    assume "\<exists>old \<in> set before. mid = rewrite_generations entry old"
    then obtain old where "old \<in> set before" "mid = rewrite_generations entry old" by blast
    with mid(2) finalize_snapshot_failed rewrite_generations_grows[of old entry]
    show ?thesis
      by (auto simp: entry_grows_def)
  next
    assume "mid \<in> set after"
    with mid(2) finalize_snapshot_failed show ?thesis by auto
  qed
next
  case (publish_delete_snapshots generation new_shard_generations)
  with assms(2) have "entry' \<in> set (rebase_entries
                                        (safe_generation state)
                                        generation
                                        (entries state))"
    by (auto simp: publish_delete_state_def Let_def)
  from rebase_entries_grows[OF this] show ?thesis by blast
next
  case (finish_delete_snapshots generation before deletion after)
  with assms(2) have "entry' \<in> set (start_queued_shards
                                        (inflight_generation (repository_shard_generations state) (entries state))
                                        {}
                                        (entries state))"
    by (auto simp: finish_delete_state_def fail_delete_state_def Let_def)
  from start_queued_shards_grows[OF this]
  show ?thesis
    by (auto simp: entry_grows_def)
  next
  case (finish_delete_failed expected before deletion after)
  with assms(2) have "entry' \<in> set (start_queued_shards
                                        (inflight_generation (repository_shard_generations state) (entries state))
                                        {}
                                        (entries state))"
    by (auto simp: fail_delete_state_def Let_def)
  from start_queued_shards_grows[OF this]
  show ?thesis
    by (auto simp: entry_grows_def)
next
  case (resolve_safe_generation generation)
  with assms(2) have "entry' \<in> set (rebase_entries
                                        (safe_generation state)
                                        generation
                                        (entries state))"
    by simp
  from rebase_entries_grows[OF this] show ?thesis by blast
next
  case (delete_snapshots_add_to_waiting targets before deletion after)
  with assms(2) have "entry' \<in> set (abort_entries targets (entries state))" by simp
  from abort_entries_grows[OF this] show ?thesis by blast
next
  case (delete_snapshots_new_entry targets)
  with assms(2) have "entry' \<in> set (abort_entries targets (entries state))" by simp
  from abort_entries_grows[OF this] show ?thesis by blast
next
  case (delete_snapshots_aborted_only targets)
  with assms(2) have "entry' \<in> set (abort_entries targets (entries state))" by simp
  from abort_entries_grows[OF this] show ?thesis by blast
qed (use assms(2) in \<open>auto intro: bexI[of _ entry'] simp: entry_grows_refl\<close>)

end
