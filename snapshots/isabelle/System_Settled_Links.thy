theory System_Settled_Links
  imports System_Dropping_Containers
begin

section \<open>A settled shard of an entry never starts again\<close>

text \<open>
  A shard key that an entry does not hold, or holds as @{text Shard_success}, never becomes
  @{text Shard_queued} or @{text Shard_init} while the entry is in the list: only a queued shard
  is started, and a success is at most rewritten to a later generation.
\<close>

definition shard_settled :: "Shard_Snapshot_Status.shard_snapshot_status option \<Rightarrow> bool"
  where "shard_settled status =
    (case status of None \<Rightarrow> True | Some shard_status \<Rightarrow> terminal_status shard_status)"

definition entry_settled :: "snapshot_entry \<Rightarrow> snapshot_entry \<Rightarrow> bool"
  where "entry_settled entry entry' =
    (snapshot entry' = snapshot entry
     \<and> (\<forall>key. shard_settled (shards entry key) \<longrightarrow> shard_settled (shards entry' key)))"

lemma entry_settled_refl: "entry_settled entry entry"
  by (simp add: entry_settled_def)

lemma entry_settled_in: "entry \<in> set entries_list \<Longrightarrow> \<exists>other \<in> set entries_list. entry_settled other entry"
  by (auto intro: bexI[of _ entry] simp: entry_settled_refl)

lemma abort_entry_settled: "entry_settled entry (abort_entry entry)"
  unfolding entry_settled_def abort_entry_def abort_status_def shard_settled_def terminal_status_def
  by (auto split: if_splits option.splits shard_snapshot_status.splits)

lemma abort_entries_settled:
  "entry' \<in> set (abort_entries targets entries_list) \<Longrightarrow> \<exists>entry \<in> set entries_list. entry_settled entry entry'"
  by (auto dest!: abort_entries_member intro: abort_entry_settled entry_settled_refl)

lemma hand_over_shard_settled:
  "entry' \<in> set (hand_over_shard key shard_generation entries_list)
    \<Longrightarrow> \<exists>entry \<in> set entries_list. entry_settled entry entry'"
proof (induct entries_list)
  case Nil
  then show ?case by simp
next
  case (Cons first rest)
  show ?case
  proof (cases "shards first key = Some Shard_Snapshot_Status.Shard_queued")
    case True
    with Cons.prems show ?thesis
      by (auto simp: entry_settled_def shard_settled_def terminal_status_def split: if_splits)
  next
    case False
    with Cons.prems have "entry' = first \<or> entry' \<in> set (hand_over_shard key shard_generation rest)"
      by simp
    then show ?thesis
    proof
      assume "entry' = first"
      then show ?thesis by (auto intro: bexI[of _ first] simp: entry_settled_refl)
    next
      assume "entry' \<in> set (hand_over_shard key shard_generation rest)"
      from Cons.hyps[OF this] show ?thesis by auto
    qed
  qed
qed

lemma start_queued_shards_settled:
  "entry' \<in> set (start_queued_shards start_generation started entries_list)
    \<Longrightarrow> \<exists>entry \<in> set entries_list. entry_settled entry entry'"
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
    then show ?thesis
      by (auto simp: entry_settled_def shard_settled_def terminal_status_def intro!: bexI[of _ first])
  next
    assume "entry' \<in> set (start_queued_shards
                              start_generation
                              (started \<union> {key. shards first key = Some Shard_Snapshot_Status.Shard_queued
                                          \<and> key \<notin> started})
                              rest)"
    from Cons.hyps[OF this] show ?thesis by auto
  qed
qed

lemma rebase_entries_settled:
  "entry' \<in> set (rebase_entries old_gen new_gen entries_list)
    \<Longrightarrow> \<exists>entry \<in> set entries_list. entry_settled entry entry'"
  by (auto simp: rebase_entries_def entry_settled_def split: if_splits)

lemma rewrite_generations_settled: "entry_settled entry (rewrite_generations finished entry)"
proof -
  have "\<And>key. shard_settled (shards entry key) \<Longrightarrow> shard_settled (shards (rewrite_generations finished entry) key)"
    by (auto simp: rewrite_generations_def shard_settled_def terminal_status_def split: option.splits Shard_Snapshot_Status.shard_snapshot_status.splits)
  then show ?thesis by (simp add: entry_settled_def rewrite_generations_def)
qed

lemma entry_settled_trans: "entry_settled earlier_entry middle_entry \<Longrightarrow> entry_settled middle_entry later_entry \<Longrightarrow> entry_settled earlier_entry later_entry"
  by (simp add: entry_settled_def)

lemma sip_step_entries_settled:
  assumes "sip_step state event state'" and "entry' \<in> set (entries state')"
  shows "(\<exists>entry \<in> set (entries state). entry_settled entry entry')
         \<or> (\<exists>snapshot_id source keys. event = Some (Create_snapshot snapshot_id source keys)
                                      \<and> snapshot entry' = snapshot_id)"
  using assms(1)
proof (cases rule: sip_step.cases)
  case (create_snapshot snapshot_id source keys)
  with assms(2) show ?thesis by (auto dest: entry_settled_in split: if_splits)
next
  case (update_shard_snapshot_status snapshot_id index shard generation before entry after previous)
  with assms(2) have "entry' \<in> set before
                      \<or> entry' \<in> set (hand_over_shard (index, shard) generation after)
                      \<or> entry' = entry\<lparr>shards := (shards entry)((index, shard) \<mapsto> Shard_Snapshot_Status.Shard_success generation)\<rparr>"
    by auto
  then show ?thesis
  proof (elim disjE)
    assume "entry' \<in> set before"
    with update_shard_snapshot_status show ?thesis by (auto dest: entry_settled_in)
  next
    assume "entry' \<in> set (hand_over_shard (index, shard) generation after)"
    from hand_over_shard_settled[OF this] update_shard_snapshot_status
    show ?thesis by auto
  next
    assume "entry' = entry\<lparr>shards := (shards entry)((index, shard) \<mapsto> Shard_Snapshot_Status.Shard_success generation)\<rparr>"
    with update_shard_snapshot_status show ?thesis
      by (auto simp: entry_settled_def shard_settled_def terminal_status_def intro!: bexI[of _ entry])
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
    with update_shard_snapshot_failed show ?thesis by (auto dest: entry_settled_in)
  next
    assume "entry' \<in> set (hand_over_shard (index, shard) previous after)"
    from hand_over_shard_settled[OF this] update_shard_snapshot_failed
    show ?thesis by auto
  next
    assume "entry' = entry\<lparr>shards := (shards entry)((index, shard) \<mapsto> Shard_failed)\<rparr>"
    with update_shard_snapshot_failed show ?thesis
      by (auto simp: entry_settled_def shard_settled_def terminal_status_def intro!: bexI[of _ entry])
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
    with mark_shard_missing show ?thesis by (auto dest: entry_settled_in)
  next
    assume "entry' \<in> set (after)"
    with mark_shard_missing show ?thesis by (auto dest: entry_settled_in)
  next
    assume "entry' = entry\<lparr>shards := (shards entry)((index, shard) \<mapsto> Shard_missing)\<rparr>"
    with mark_shard_missing show ?thesis
      by (auto simp: entry_settled_def shard_settled_def terminal_status_def intro!: bexI[of _ entry])
  qed
next
  case (finalize_snapshot_done snapshot_id generation before entry after)
  with assms(2) have rebased: "entry' \<in> set (rebase_entries
                                                 (safe_generation state)
                                                 generation
                                                 (map (rewrite_generations entry) before @ after))"
    by (auto simp: finalize_snapshot_state_def Let_def)
  from rebase_entries_settled[OF rebased] obtain mid where
    mid: "mid \<in> set (map (rewrite_generations entry) before @ after)" "entry_settled mid entry'" by blast
  from mid(1) have "(\<exists>old \<in> set before. mid = rewrite_generations entry old) \<or> mid \<in> set after" by auto
  then show ?thesis
  proof
    assume "\<exists>old \<in> set before. mid = rewrite_generations entry old"
    then obtain old where "old \<in> set before" "mid = rewrite_generations entry old" by blast
    with mid(2) finalize_snapshot_done rewrite_generations_settled[of old entry]
    show ?thesis
      by (auto intro: entry_settled_trans)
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
  from rebase_entries_settled[OF rebased] obtain mid where
    mid: "mid \<in> set (map (rewrite_generations entry) before @ after)" "entry_settled mid entry'" by blast
  from mid(1) have "(\<exists>old \<in> set before. mid = rewrite_generations entry old) \<or> mid \<in> set after" by auto
  then show ?thesis
  proof
    assume "\<exists>old \<in> set before. mid = rewrite_generations entry old"
    then obtain old where "old \<in> set before" "mid = rewrite_generations entry old" by blast
    with mid(2) finalize_snapshot_failed rewrite_generations_settled[of old entry]
    show ?thesis
      by (auto intro: entry_settled_trans)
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
  from rebase_entries_settled[OF this] show ?thesis by blast
next
  case (finish_delete_snapshots generation before deletion after)
  with assms(2) have "entry' \<in> set (start_queued_shards
                                        (inflight_generation (repository_shard_generations state) (entries state))
                                        {}
                                        (entries state))"
    by (auto simp: finish_delete_state_def fail_delete_state_def Let_def)
  from start_queued_shards_settled[OF this]
  show ?thesis
    by (auto intro: entry_settled_trans)
  next
  case (finish_delete_failed expected before deletion after)
  with assms(2) have "entry' \<in> set (start_queued_shards
                                        (inflight_generation (repository_shard_generations state) (entries state))
                                        {}
                                        (entries state))"
    by (auto simp: fail_delete_state_def Let_def)
  from start_queued_shards_settled[OF this]
  show ?thesis
    by (auto intro: entry_settled_trans)
next
  case (resolve_safe_generation generation)
  with assms(2) have "entry' \<in> set (rebase_entries
                                        (safe_generation state)
                                        generation
                                        (entries state))" by simp
  from rebase_entries_settled[OF this] show ?thesis by blast
next
  case (delete_snapshots_add_to_waiting targets before deletion after)
  with assms(2) have "entry' \<in> set (abort_entries targets (entries state))" by simp
  from abort_entries_settled[OF this] show ?thesis by blast
next
  case (delete_snapshots_new_entry targets)
  with assms(2) have "entry' \<in> set (abort_entries targets (entries state))" by simp
  from abort_entries_settled[OF this] show ?thesis by blast
next
  case (delete_snapshots_aborted_only targets)
  with assms(2) have "entry' \<in> set (abort_entries targets (entries state))" by simp
  from abort_entries_settled[OF this] show ?thesis by blast
qed (use assms(2) in \<open>auto intro: bexI[of _ entry'] simp: entry_settled_refl\<close>)


section \<open>A started shard of an entry was queued or started already\<close>

text \<open>
  A shard that an entry holds as @{text Shard_init} with a generation held it so, or queued,
  before the step. So the generation of a started shard is fixed from its start to its report.
\<close>

definition entry_started :: "snapshot_entry \<Rightarrow> snapshot_entry \<Rightarrow> bool"
  where "entry_started entry entry' =
    (snapshot entry' = snapshot entry
     \<and> (\<forall>key generation. shards entry' key = Some (Shard_Snapshot_Status.Shard_init generation)
          \<longrightarrow> shards entry key = Some (Shard_Snapshot_Status.Shard_init generation)
            \<or> shards entry key = Some Shard_Snapshot_Status.Shard_queued)
     \<and> (\<forall>key. shards entry' key = Some Shard_Snapshot_Status.Shard_queued
          \<longrightarrow> shards entry key = Some Shard_Snapshot_Status.Shard_queued))"

lemma entry_started_refl: "entry_started entry entry"
  by (simp add: entry_started_def)

lemma abort_entry_started: "entry_started entry (abort_entry entry)"
  unfolding entry_started_def abort_entry_def abort_status_def
  by (auto split: if_splits option.splits shard_snapshot_status.splits)

lemma abort_entries_started:
  "entry' \<in> set (abort_entries targets entries_list) \<Longrightarrow> \<exists>entry \<in> set entries_list. entry_started entry entry'"
  by (auto dest!: abort_entries_member intro: abort_entry_started entry_started_refl)

lemma entry_started_in: "entry \<in> set entries_list \<Longrightarrow> \<exists>other \<in> set entries_list. entry_started other entry"
  by (auto intro: bexI[of _ entry] simp: entry_started_refl)

lemma hand_over_shard_started:
  "entry' \<in> set (hand_over_shard key shard_generation entries_list)
    \<Longrightarrow> \<exists>entry \<in> set entries_list. entry_started entry entry'"
proof (induct entries_list)
  case Nil
  then show ?case by simp
next
  case (Cons first rest)
  show ?case
  proof (cases "shards first key = Some Shard_Snapshot_Status.Shard_queued")
    case True
    with Cons.prems show ?thesis
      by (auto simp: entry_started_def split: if_splits)
  next
    case False
    with Cons.prems have "entry' = first \<or> entry' \<in> set (hand_over_shard key shard_generation rest)"
      by simp
    then show ?thesis
    proof
      assume "entry' = first"
      then show ?thesis by (auto intro: bexI[of _ first] simp: entry_started_refl)
    next
      assume "entry' \<in> set (hand_over_shard key shard_generation rest)"
      from Cons.hyps[OF this] show ?thesis by auto
    qed
  qed
qed

lemma start_queued_shards_started:
  "entry' \<in> set (start_queued_shards start_generation started entries_list)
    \<Longrightarrow> \<exists>entry \<in> set entries_list. entry_started entry entry'"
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
    then show ?thesis
      by (auto simp: entry_started_def intro!: bexI[of _ first])
  next
    assume "entry' \<in> set (start_queued_shards
                              start_generation
                              (started \<union> {key. shards first key = Some Shard_Snapshot_Status.Shard_queued
                                          \<and> key \<notin> started})
                              rest)"
    from Cons.hyps[OF this] show ?thesis by auto
  qed
qed

lemma rebase_entries_started:
  "entry' \<in> set (rebase_entries old_gen new_gen entries_list)
    \<Longrightarrow> \<exists>entry \<in> set entries_list. entry_started entry entry'"
  by (auto simp: rebase_entries_def entry_started_def split: if_splits)

lemma rewrite_generations_started: "entry_started entry (rewrite_generations finished entry)"
  by (auto simp: entry_started_def rewrite_generations_def split: option.splits Shard_Snapshot_Status.shard_snapshot_status.splits)

lemma entry_started_trans: "entry_started earlier_entry middle_entry \<Longrightarrow> entry_started middle_entry later_entry \<Longrightarrow> entry_started earlier_entry later_entry"
  unfolding entry_started_def by metis

lemma sip_step_entries_started:
  assumes "sip_step state event state'" and "entry' \<in> set (entries state')"
  shows "(\<exists>entry \<in> set (entries state). entry_started entry entry')
         \<or> (\<exists>snapshot_id source keys. event = Some (Create_snapshot snapshot_id source keys)
                                      \<and> snapshot entry' = snapshot_id)"
  using assms(1)
proof (cases rule: sip_step.cases)
  case (create_snapshot snapshot_id source keys)
  with assms(2) show ?thesis by (auto dest: entry_started_in split: if_splits)
next
  case (update_shard_snapshot_status snapshot_id index shard generation before entry after previous)
  with assms(2) have "entry' \<in> set before
                      \<or> entry' \<in> set (hand_over_shard (index, shard) generation after)
                      \<or> entry' = entry\<lparr>shards := (shards entry)((index, shard) \<mapsto> Shard_Snapshot_Status.Shard_success generation)\<rparr>"
    by auto
  then show ?thesis
  proof (elim disjE)
    assume "entry' \<in> set before"
    with update_shard_snapshot_status show ?thesis by (auto dest: entry_started_in)
  next
    assume "entry' \<in> set (hand_over_shard (index, shard) generation after)"
    from hand_over_shard_started[OF this] update_shard_snapshot_status
    show ?thesis by auto
  next
    assume "entry' = entry\<lparr>shards := (shards entry)((index, shard) \<mapsto> Shard_Snapshot_Status.Shard_success generation)\<rparr>"
    with update_shard_snapshot_status show ?thesis
      by (auto simp: entry_started_def intro!: bexI[of _ entry])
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
    with update_shard_snapshot_failed show ?thesis by (auto dest: entry_started_in)
  next
    assume "entry' \<in> set (hand_over_shard (index, shard) previous after)"
    from hand_over_shard_started[OF this] update_shard_snapshot_failed
    show ?thesis by auto
  next
    assume "entry' = entry\<lparr>shards := (shards entry)((index, shard) \<mapsto> Shard_failed)\<rparr>"
    with update_shard_snapshot_failed show ?thesis
      by (auto simp: entry_started_def intro!: bexI[of _ entry])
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
    with mark_shard_missing show ?thesis by (auto dest: entry_started_in)
  next
    assume "entry' \<in> set (after)"
    with mark_shard_missing show ?thesis by (auto dest: entry_started_in)
  next
    assume "entry' = entry\<lparr>shards := (shards entry)((index, shard) \<mapsto> Shard_missing)\<rparr>"
    with mark_shard_missing show ?thesis
      by (auto simp: entry_started_def intro!: bexI[of _ entry])
  qed
next
  case (finalize_snapshot_done snapshot_id generation before entry after)
  with assms(2) have rebased: "entry' \<in> set (rebase_entries
                                                 (safe_generation state)
                                                 generation
                                                 (map (rewrite_generations entry) before @ after))"
    by (auto simp: finalize_snapshot_state_def Let_def)
  from rebase_entries_started[OF rebased] obtain mid where
    mid: "mid \<in> set (map (rewrite_generations entry) before @ after)" "entry_started mid entry'" by blast
  from mid(1) have "(\<exists>old \<in> set before. mid = rewrite_generations entry old) \<or> mid \<in> set after" by auto
  then show ?thesis
  proof
    assume "\<exists>old \<in> set before. mid = rewrite_generations entry old"
    then obtain old where "old \<in> set before" "mid = rewrite_generations entry old" by blast
    with mid(2) finalize_snapshot_done rewrite_generations_started[of old entry]
    show ?thesis
      by (auto intro: entry_started_trans)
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
  from rebase_entries_started[OF rebased] obtain mid where
    mid: "mid \<in> set (map (rewrite_generations entry) before @ after)" "entry_started mid entry'" by blast
  from mid(1) have "(\<exists>old \<in> set before. mid = rewrite_generations entry old) \<or> mid \<in> set after" by auto
  then show ?thesis
  proof
    assume "\<exists>old \<in> set before. mid = rewrite_generations entry old"
    then obtain old where "old \<in> set before" "mid = rewrite_generations entry old" by blast
    with mid(2) finalize_snapshot_failed rewrite_generations_started[of old entry]
    show ?thesis
      by (auto intro: entry_started_trans)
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
  from rebase_entries_started[OF this] show ?thesis by blast
next
  case (finish_delete_snapshots generation before deletion after)
  with assms(2) have "entry' \<in> set (start_queued_shards
                                        (inflight_generation (repository_shard_generations state) (entries state))
                                        {}
                                        (entries state))"
    by (auto simp: finish_delete_state_def fail_delete_state_def Let_def)
  from start_queued_shards_started[OF this]
  show ?thesis
    by (auto intro: entry_started_trans)
  next
  case (finish_delete_failed expected before deletion after)
  with assms(2) have "entry' \<in> set (start_queued_shards
                                        (inflight_generation (repository_shard_generations state) (entries state))
                                        {}
                                        (entries state))"
    by (auto simp: fail_delete_state_def Let_def)
  from start_queued_shards_started[OF this]
  show ?thesis
    by (auto intro: entry_started_trans)
next
  case (resolve_safe_generation generation)
  with assms(2) have "entry' \<in> set (rebase_entries
                                        (safe_generation state)
                                        generation
                                        (entries state))" by simp
  from rebase_entries_started[OF this] show ?thesis by blast
next
  case (delete_snapshots_add_to_waiting targets before deletion after)
  with assms(2) have "entry' \<in> set (abort_entries targets (entries state))" by simp
  from abort_entries_started[OF this] show ?thesis by blast
next
  case (delete_snapshots_new_entry targets)
  with assms(2) have "entry' \<in> set (abort_entries targets (entries state))" by simp
  from abort_entries_started[OF this] show ?thesis by blast
next
  case (delete_snapshots_aborted_only targets)
  with assms(2) have "entry' \<in> set (abort_entries targets (entries state))" by simp
  from abort_entries_started[OF this] show ?thesis by blast
qed (use assms(2) in \<open>auto intro: bexI[of _ entry'] simp: entry_started_refl\<close>)


section \<open>A status agrees with the generation its shard started from\<close>

definition link_snapshot_status_unique :: "system \<Rightarrow> bool"
  where "link_snapshot_status_unique sys =
    (\<forall>snapshot_id index shard previous generation entry.
       Init_shard_snapshot_status snapshot_id index shard previous \<in> system_snapshot_statuses (system_common sys)
       \<longrightarrow> entry \<in> set (entries (system_sip sys)) \<longrightarrow> snapshot entry = snapshot_id
       \<longrightarrow> shards entry (index, shard) = Some (Shard_Snapshot_Status.Shard_init generation)
       \<longrightarrow> generation = previous)"

lemma link_snapshot_status_unique_initial:
  assumes "system_initial sys"
  shows "link_snapshot_status_unique sys"
proof -
  from assms have "system_snapshot_statuses (system_common sys) = {}"
    by (simp add: system_initial_def shard_initial_def shard_view_def)
  then show ?thesis by (simp add: link_snapshot_status_unique_def)
qed

lemma link_snapshot_status_unique_step:
  assumes "system_guarantee sys" and "live_entries_created sys" and "link_snapshot_statuses sys"
    and "link_snapshot_status_unique sys" and "system_step participants sys sys'"
  shows "link_snapshot_status_unique sys'"
proof -
  from assms(1) have distinct: "distinct_snapshots (system_sip sys)"
    by (simp add: system_guarantee_def sip_guarantee_def)
  show ?thesis
    unfolding link_snapshot_status_unique_def
  proof (intro allI impI)
    fix snapshot_id index shard previous generation entry'
    assume status: "Init_shard_snapshot_status snapshot_id index shard previous \<in> system_snapshot_statuses (system_common sys')"
      and member: "entry' \<in> set (entries (system_sip sys'))"
      and named: "snapshot entry' = snapshot_id"
      and init: "shards entry' (index, shard) = Some (Shard_Snapshot_Status.Shard_init generation)"
    have origin: "snapshot_id \<in> system_created sys \<Longrightarrow>
        \<exists>old \<in> set (entries (system_sip sys)). snapshot old = snapshot_id
                                               \<and> (shards old (index, shard) = Some (Shard_Snapshot_Status.Shard_init generation)
                                                  \<or> shards old (index, shard) = Some Shard_Snapshot_Status.Shard_queued)"
    proof -
      assume created: "snapshot_id \<in> system_created sys"
      from system_step_sip_events[OF assms(5)] show ?thesis
      proof (elim disjE)
        assume "system_sip sys' = system_sip sys \<and> system_created sys' = system_created sys"
        with member named init show ?thesis by auto
      next
        assume "(system_takeover sys sys' \<or> system_restart sys sys')
                \<and> system_created sys' = system_created sys
                \<and> Finalize_component \<in> participants
                \<and> Delete_component \<in> participants"
        with member named init show ?thesis by auto
      next
        assume "\<exists>event. sip_step (system_sip sys) event (system_sip sys')
                        \<and> system_created sys' = system_created sys \<union> event_snapshots event
                        \<and> event_snapshots event \<inter> system_created sys = {}
                        \<and> (\<forall>snapshot_id expected request_results. event = Some (Send_finalize_request (Finalize_start
                                                                                                           snapshot_id
                                                                                                           expected
                                                                                                           request_results))
                             \<longrightarrow> Finalize_component \<in> participants)
                        \<and> (\<forall>snapshot_id published. event = Some (Receive_finalize_response
                                                              (Finalize_done snapshot_id published))
                             \<longrightarrow> Finalize_component \<in> participants)
                        \<and> (\<forall>targets expected. event = Some (Send_delete_request (Delete_start targets expected))
                             \<longrightarrow> Delete_component \<in> participants)
                        \<and> (\<forall>published reported_shards. event = Some (Receive_delete_published published reported_shards)
                             \<longrightarrow> Delete_component \<in> participants)
                        \<and> (\<forall>published. event = Some (Receive_delete_done published)
                             \<longrightarrow> Delete_component \<in> participants)
                        \<and> (\<forall>snapshot_id. event = Some (Receive_finalize_response (Finalize_failed snapshot_id))
                             \<longrightarrow> Finalize_component \<in> participants)
                        \<and> (event = Some Receive_delete_failed \<longrightarrow> Delete_component \<in> participants)"
        then obtain event where sip: "sip_step (system_sip sys) event (system_sip sys')"
          and fresh: "event_snapshots event \<inter> system_created sys = {}" by blast
        from sip_step_entries_started[OF sip member]
        show ?thesis
        proof
          assume "\<exists>old \<in> set (entries (system_sip sys)). entry_started old entry'"
          then obtain old where "old \<in> set (entries (system_sip sys))" "entry_started old entry'" by blast
          with named init show ?thesis by (auto simp: entry_started_def intro!: bexI[of _ old])
        next
          assume "\<exists>snapshot_id' source keys. event = Some (Create_snapshot snapshot_id' source keys)
                                             \<and> snapshot entry' = snapshot_id'"
          with named fresh created show ?thesis by (auto simp: event_snapshots_def)
        qed
      qed
    qed
    have not_clone: "\<forall>snapshot_id' source_id index' shard'.
        Init_shard_snapshot_status snapshot_id index shard previous \<noteq> Clone_shard_status
                                                                          snapshot_id'
                                                                          source_id
                                                                          index'
                                                                          shard'"
      by simp
    from system_snapshot_statuses_step[OF assms(5) status not_clone]
    show "generation = previous"
    proof
      assume old_snapshot_status: "Init_shard_snapshot_status snapshot_id index shard previous \<in> system_snapshot_statuses (system_common sys)"
      with assms(3) have created: "snapshot_id \<in> system_created sys"
        and nonq: "\<forall>entry \<in> set (entries (system_sip sys)). snapshot entry = snapshot_id
                      \<longrightarrow> nonqueued entry (index, shard)"
        by (auto simp: link_snapshot_statuses_def)
      from origin[OF created] obtain old where
        old: "old \<in> set (entries (system_sip sys))" "snapshot old = snapshot_id"
        "shards old (index, shard) = Some (Shard_Snapshot_Status.Shard_init generation)
         \<or> shards old (index, shard) = Some Shard_Snapshot_Status.Shard_queued" by blast
      with nonq have "shards old (index, shard) = Some (Shard_Snapshot_Status.Shard_init generation)"
        by (auto simp: nonqueued_def)
      with assms(4) old_snapshot_status old show ?thesis by (auto simp: link_snapshot_status_unique_def)
    next
      assume "\<exists>entry index' shard' previous'. entry \<in> set (entries (system_sip sys))
                                              \<and> shards entry (index', shard') = Some (Shard_Snapshot_Status.Shard_init previous')
                                              \<and> Init_shard_snapshot_status
                                                    snapshot_id
                                                    index
                                                    shard
                                                    previous
                                                =
                                                 Init_shard_snapshot_status
                                                     (snapshot entry)
                                                     index'
                                                     shard'
                                                     previous'"
      then obtain entry index' shard' previous' where
        entry: "entry \<in> set (entries (system_sip sys))"
        "shards entry (index', shard') = Some (Shard_Snapshot_Status.Shard_init previous')"
        and eq: "Init_shard_snapshot_status snapshot_id index shard previous
                 = Init_shard_snapshot_status (snapshot entry) index' shard' previous'" by blast
      from eq have eqs: "snapshot_id = snapshot entry" "index' = index" "shard' = shard" "previous' = previous"
        by simp_all
      from assms(2) entry(1) eqs(1) have created: "snapshot_id \<in> system_created sys"
        by (auto simp: live_entries_created_def entry_snapshots_def)
      from origin[OF created] obtain old where
        old: "old \<in> set (entries (system_sip sys))" "snapshot old = snapshot_id"
        "shards old (index, shard) = Some (Shard_Snapshot_Status.Shard_init generation)
         \<or> shards old (index, shard) = Some Shard_Snapshot_Status.Shard_queued" by blast
      from distinct_snapshots_same[OF distinct old(1) entry(1)] old(2) eqs(1)
      have "old = entry" by simp
      with old(3) entry(2) eqs show ?thesis by auto
    qed
  qed
qed

section \<open>A published shard blob has its status, or its shard has reported\<close>

text \<open>
  A shard snapshot blob in the store names a shard whose status is still published, or whose
  entry (every entry of the snapshot) no longer has the shard to do: the shard reported, which
  removed the status. So a status published now (for a shard that is still to do) finds no blob.
\<close>

definition link_shard_blobs :: "system \<Rightarrow> bool"
  where "link_shard_blobs sys =
    (\<forall>snapshot_id index shard.
       system_store (system_common sys) (Shard_snapshot_blob index shard snapshot_id) \<noteq> None
       \<longrightarrow> (\<exists>previous. Init_shard_snapshot_status snapshot_id index shard previous \<in> system_snapshot_statuses (system_common sys))
         \<or> (\<forall>entry \<in> set (entries (system_sip sys)). snapshot entry = snapshot_id
              \<longrightarrow> shard_settled (shards entry (index, shard))))"

lemma link_shard_blobs_initial:
  assumes "system_initial sys"
  shows "link_shard_blobs sys"
proof -
  from assms have "system_store (system_common sys) = Map.empty"
    by (simp add: system_initial_def shard_initial_def shard_view_def)
  then show ?thesis by (simp add: link_shard_blobs_def)
qed

lemma shard_step_none_snapshot_statuses:
  assumes "shard_snapshotter_step records shared None records' shared'"
  shows "shard_snapshot_statuses shared' = shard_snapshot_statuses shared"
  using assms
  by (auto simp: shard_snapshotter_step_def start_shard_snapshot_def read_shard_generation_blob_def
      write_generation_blob_def upload_data_blob_def write_shard_level_snapshot_blob_def
      start_shard_clone_def write_clone_snapshot_blob_def write_clone_generation_blob_def)

lemma sip_step_receive_settled:
  assumes "sip_step
               state
               (Some (Receive_shard_result (Shard_snapshot_result snapshot_id index shard outcome)))
               state'"
    and "distinct_snapshots state" and "entry' \<in> set (entries state')"
    and "snapshot entry' = snapshot_id"
  shows "shard_settled (shards entry' (index, shard))"
  using assms(1)
proof (cases rule: sip_step.cases)
  case (update_shard_snapshot_status generation before entry after previous)
  from assms(2) update_shard_snapshot_status
  have distinct: "distinct (map snapshot (before @ entry # after))"
    by (simp add: distinct_snapshots_def)
  from assms(3) update_shard_snapshot_status
  have "entry' \<in> set before
        \<or> entry' \<in> set (hand_over_shard (index, shard) generation after)
        \<or> entry' = entry\<lparr>shards := (shards entry)((index, shard) \<mapsto> Shard_Snapshot_Status.Shard_success generation)\<rparr>"
    by auto
  then show ?thesis
  proof (elim disjE)
    assume "entry' \<in> set before"
    with assms(4) update_shard_snapshot_status show ?thesis by auto
  next
    assume "entry' \<in> set (hand_over_shard (index, shard) generation after)"
    from hand_over_shard_settled[OF this] obtain other where
      "other \<in> set after" "entry_settled other entry'" by blast
    with assms(4) distinct update_shard_snapshot_status
    show ?thesis by (auto simp: entry_settled_def)
  next
    assume "entry' = entry\<lparr>shards := (shards entry)((index, shard) \<mapsto> Shard_Snapshot_Status.Shard_success generation)\<rparr>"
    then show ?thesis by (simp add: shard_settled_def terminal_status_def)
  qed
next
  case (update_shard_snapshot_failed before entry after previous)
  from assms(2) update_shard_snapshot_failed
  have distinct: "distinct (map snapshot (before @ entry # after))"
    by (simp add: distinct_snapshots_def)
  from assms(3) update_shard_snapshot_failed
  have "entry' \<in> set before
        \<or> entry' \<in> set (hand_over_shard (index, shard) previous after)
        \<or> entry' = entry\<lparr>shards := (shards entry)((index, shard) \<mapsto> Shard_failed)\<rparr>"
    by auto
  then show ?thesis
  proof (elim disjE)
    assume "entry' \<in> set before"
    with assms(4) update_shard_snapshot_failed show ?thesis by auto
  next
    assume "entry' \<in> set (hand_over_shard (index, shard) previous after)"
    from hand_over_shard_settled[OF this] obtain other where
      "other \<in> set after" "entry_settled other entry'" by blast
    with assms(4) distinct update_shard_snapshot_failed
    show ?thesis by (auto simp: entry_settled_def)
  next
    assume "entry' = entry\<lparr>shards := (shards entry)((index, shard) \<mapsto> Shard_failed)\<rparr>"
    then show ?thesis by (simp add: shard_settled_def terminal_status_def)
  qed
qed

lemma system_step_snapshot_status_lost:
  assumes "system_step participants sys sys'" and "system_guarantee sys"
    and "Init_shard_snapshot_status snapshot_id index shard previous \<in> system_snapshot_statuses (system_common sys)"
    and "Init_shard_snapshot_status snapshot_id index shard previous \<notin> system_snapshot_statuses (system_common sys')"
    and "\<not> system_restart sys sys'"
  shows "\<exists>outcome. sip_step
                       (system_sip sys)
                       (Some (Receive_shard_result (Shard_snapshot_result
                                                        snapshot_id
                                                        index
                                                        shard
                                                        outcome)))
                       (system_sip sys')"
proof (cases "Shard_component \<in> participants")
  case False
  from system_step_snapshot_statuses[OF assms(1) False] assms(3,4,5) snapshot_status_published_adds(1)
  show ?thesis by blast
next
  case True
  from assms(1) True show ?thesis
  proof (cases rule: system_step.cases)
    case (shard_alone shard_after shared_after)
    then have step: "shard_snapshotter_step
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
    from shard_step_none_snapshot_statuses[OF step] assms(3,4) eq
    show ?thesis
      by (auto simp: shard_inject_def shard_view_def)
  next
    case (shard_result result shard_after shared_after sip_after)
    then have step: "shard_snapshotter_step
                         (system_shard sys)
                         (shard_view (system_common sys))
                         (Some result)
                         shard_after
                         shared_after"
      and sip: "sip_step (system_sip sys) (Some (Receive_shard_result result)) sip_after"
      and eq: "sys' = sys\<lparr>
        system_sip    := sip_after,
        system_shard  := shard_after,
        system_common := shard_inject shared_after (system_common sys)
      \<rparr>"
      by blast+
    from step have "(\<exists>snapshot index' shard' new. result = Shard_snapshot_result
                                                               snapshot
                                                               index'
                                                               shard'
                                                               (Shard_snapshot_success (Shard_generation new))
                                                  \<and> report_shard_result
                                                        snapshot
                                                        index'
                                                        shard'
                                                        new
                                                        (system_shard sys)
                                                        (shard_view (system_common sys))
                                                        shard_after
                                                        shared_after)
                    \<or> (\<exists>snapshot index' shard'. result = Shard_snapshot_result
                                                             snapshot
                                                             index'
                                                             shard'
                                                             Shard_snapshot_failure
                                                \<and> fail_shard_snapshot
                                                      snapshot
                                                      index'
                                                      shard'
                                                      (system_shard sys)
                                                      (shard_view (system_common sys))
                                                      shard_after
                                                      shared_after)"
      unfolding shard_snapshotter_step_def by blast
    then show ?thesis
    proof
      assume "\<exists>snapshot index' shard' new. result = Shard_snapshot_result
                                                        snapshot
                                                        index'
                                                        shard'
                                                        (Shard_snapshot_success (Shard_generation new))
                                           \<and> report_shard_result
                                                 snapshot
                                                 index'
                                                 shard'
                                                 new
                                                 (system_shard sys)
                                                 (shard_view (system_common sys))
                                                 shard_after
                                                 shared_after"
      then obtain snapshot index' shard' new where result: "result = Shard_snapshot_result
                                                                         snapshot
                                                                         index'
                                                                         shard'
                                                                         (Shard_snapshot_success (Shard_generation new))"
        and report: "report_shard_result
                         snapshot
                         index'
                         shard'
                         new
                         (system_shard sys)
                         (shard_view (system_common sys))
                         shard_after
                         shared_after" by blast
      from report have shared_eq: "shared_after = (shard_view (system_common sys))\<lparr>shard_snapshot_statuses :=
          {status \<in> shard_snapshot_statuses (shard_view (system_common sys)). snapshot_status_target status \<noteq> (snapshot, index', shard')}\<rparr>"
        by (simp add: report_shard_result_def)
      from assms(3,4) eq shared_eq have target: "(snapshot_id, index, shard) = (snapshot, index', shard')"
        by (auto simp: shard_inject_def shard_view_def)
      from target have ids: "snapshot_id = snapshot" "index = index'" "shard = shard'" by simp_all
      from result sip show ?thesis
        by (intro exI[of _ "Shard_snapshot_success (Shard_generation new)"]) (simp add: eq ids)
    next
      assume "\<exists>snapshot index' shard'. result = Shard_snapshot_result
                                                    snapshot
                                                    index'
                                                    shard'
                                                    Shard_snapshot_failure
                                       \<and> fail_shard_snapshot
                                             snapshot
                                             index'
                                             shard'
                                             (system_shard sys)
                                             (shard_view (system_common sys))
                                             shard_after
                                             shared_after"
      then obtain snapshot index' shard' where result: "result = Shard_snapshot_result
                                                                     snapshot
                                                                     index'
                                                                     shard'
                                                                     Shard_snapshot_failure"
        and failed: "fail_shard_snapshot
                         snapshot
                         index'
                         shard'
                         (system_shard sys)
                         (shard_view (system_common sys))
                         shard_after
                         shared_after" by blast
      from fail_shard_snapshot_effect[OF failed] have statuses: "shard_snapshot_statuses shared_after
          = {status \<in> shard_snapshot_statuses (shard_view (system_common sys)).
               snapshot_status_target status \<noteq> (snapshot, index', shard')}" by blast
      from assms(3,4) eq statuses have target: "(snapshot_id, index, shard) = (snapshot, index', shard')"
        by (auto simp: shard_inject_def shard_view_def)
      from target have ids: "snapshot_id = snapshot" "index = index'" "shard = shard'" by simp_all
      from result sip show ?thesis
        by (intro exI[of _ Shard_snapshot_failure]) (simp add: eq ids)
    qed
  qed auto
qed

lemma link_shard_blobs_step_not_restart:
  assumes "system_guarantee sys" and "link_store sys" and "link_shard_blobs sys"
    and "system_step participants sys sys'" and not_restart: "\<not> system_restart sys sys'"
  shows "link_shard_blobs sys'"
proof -
  from assms(1) have distinct: "distinct_snapshots (system_sip sys)"
    by (simp add: system_guarantee_def sip_guarantee_def)
  show ?thesis
    unfolding link_shard_blobs_def
  proof (intro allI impI)
    fix snapshot_id index shard
    assume present': "system_store (system_common sys') (Shard_snapshot_blob index shard snapshot_id) \<noteq> None"
    show "(\<exists>previous. Init_shard_snapshot_status snapshot_id index shard previous \<in> system_snapshot_statuses (system_common sys'))
          \<or> (\<forall>entry \<in> set (entries (system_sip sys')). snapshot entry = snapshot_id
               \<longrightarrow> shard_settled (shards entry (index, shard)))"
    proof (cases "system_store (system_common sys) (Shard_snapshot_blob index shard snapshot_id) = None")
      case none: True
      from store_new_blob[OF assms(1,4) none present']
      obtain operation where
        operation: "system_shard sys (index, shard) = Some operation"
        "shard_position_target operation = (snapshot_id, index, shard)"
        by auto
      from assms(1) have shard_g: "shard_guarantee (system_shard sys) (shard_view (system_common sys))"
        by (simp add: system_guarantee_def)
      from shard_record_snapshot_status[OF shard_g operation]
      obtain previous where
        status: "Init_shard_snapshot_status snapshot_id index shard previous \<in> system_snapshot_statuses (system_common sys)"
        by (auto simp: shard_view_def)
      show ?thesis
      proof (cases "Init_shard_snapshot_status snapshot_id index shard previous \<in> system_snapshot_statuses (system_common sys')")
        case True
        then show ?thesis by blast
      next
        case lost: False
        from system_step_snapshot_status_lost[OF assms(4,1) status lost not_restart]
        obtain outcome where "sip_step
                                  (system_sip sys)
                                  (Some (Receive_shard_result (Shard_snapshot_result
                                                                   snapshot_id
                                                                   index
                                                                   shard
                                                                   outcome)))
                                  (system_sip sys')" by blast
        from sip_step_receive_settled[OF this distinct]
        show ?thesis by blast
      qed
    next
      case False
      then have store_before: "system_store (system_common sys) (Shard_snapshot_blob
                                                                     index
                                                                     shard
                                                                     snapshot_id) \<noteq> None"
        by simp
    from system_step_store(1)[OF assms(1,4)] store_before present'
    have store_same: "system_store (system_common sys') (Shard_snapshot_blob index shard snapshot_id)
                        = system_store (system_common sys) (Shard_snapshot_blob
                                                                index
                                                                shard
                                                                snapshot_id)"
      by auto
    from assms(3) store_before have old: "(\<exists>previous. Init_shard_snapshot_status
                                                          snapshot_id
                                                          index
                                                          shard
                                                          previous
                                           \<in> system_snapshot_statuses (system_common sys))
                                          \<or> (\<forall>entry \<in> set (entries (system_sip sys)). snapshot entry = snapshot_id
                                               \<longrightarrow> shard_settled (shards entry (index, shard)))"
      by (simp add: link_shard_blobs_def)
    from assms(2) store_before have created: "snapshot_id \<in> system_created sys"
      by (simp add: link_store_def)
    show ?thesis
    proof (cases "\<exists>previous. Init_shard_snapshot_status snapshot_id index shard previous \<in> system_snapshot_statuses (system_common sys)")
      case True
      then obtain previous where status: "Init_shard_snapshot_status
                                              snapshot_id
                                              index
                                              shard
                                              previous
                                           \<in> system_snapshot_statuses (system_common sys)" by blast
      show ?thesis
      proof (cases "Init_shard_snapshot_status snapshot_id index shard previous \<in> system_snapshot_statuses (system_common sys')")
        case True
        then show ?thesis by blast
      next
        case False
        from system_step_snapshot_status_lost[OF assms(4,1) status False not_restart]
        obtain outcome where
          sip: "sip_step
                    (system_sip sys)
                    (Some (Receive_shard_result (Shard_snapshot_result
                                                     snapshot_id
                                                     index
                                                     shard
                                                     outcome)))
                    (system_sip sys')" by blast
        from sip_step_receive_settled[OF sip distinct]
        show ?thesis by blast
      qed
    next
      case False
      with old have settled: "\<forall>entry \<in> set (entries (system_sip sys)). snapshot entry = snapshot_id
                                \<longrightarrow> shard_settled (shards entry (index, shard))" by blast
      from system_step_sip_events[OF assms(4)] show ?thesis
      proof (elim disjE)
        assume "system_sip sys' = system_sip sys \<and> system_created sys' = system_created sys"
        with settled show ?thesis by simp
      next
        assume "(system_takeover sys sys' \<or> system_restart sys sys')
                \<and> system_created sys' = system_created sys
                \<and> Finalize_component \<in> participants
                \<and> Delete_component \<in> participants"
        with settled show ?thesis by (auto simp: entry_snapshots_def)
      next
        assume "\<exists>event. sip_step (system_sip sys) event (system_sip sys')
                        \<and> system_created sys' = system_created sys \<union> event_snapshots event
                        \<and> event_snapshots event \<inter> system_created sys = {}
                        \<and> (\<forall>snapshot_id expected request_results. event = Some (Send_finalize_request (Finalize_start
                                                                                                           snapshot_id
                                                                                                           expected
                                                                                                           request_results))
                             \<longrightarrow> Finalize_component \<in> participants)
                        \<and> (\<forall>snapshot_id published. event = Some (Receive_finalize_response
                                                              (Finalize_done snapshot_id published))
                             \<longrightarrow> Finalize_component \<in> participants)
                        \<and> (\<forall>targets expected. event = Some (Send_delete_request (Delete_start targets expected))
                             \<longrightarrow> Delete_component \<in> participants)
                        \<and> (\<forall>published reported_shards. event = Some (Receive_delete_published published reported_shards)
                             \<longrightarrow> Delete_component \<in> participants)
                        \<and> (\<forall>published. event = Some (Receive_delete_done published)
                             \<longrightarrow> Delete_component \<in> participants)
                        \<and> (\<forall>snapshot_id. event = Some (Receive_finalize_response (Finalize_failed snapshot_id))
                             \<longrightarrow> Finalize_component \<in> participants)
                        \<and> (event = Some Receive_delete_failed \<longrightarrow> Delete_component \<in> participants)"
        then obtain event where sip: "sip_step (system_sip sys) event (system_sip sys')"
          and fresh: "event_snapshots event \<inter> system_created sys = {}" by blast
        have "\<forall>entry' \<in> set (entries (system_sip sys')). snapshot entry' = snapshot_id
                \<longrightarrow> shard_settled (shards entry' (index, shard))"
        proof (intro ballI impI)
          fix entry'
          assume member: "entry' \<in> set (entries (system_sip sys'))" and named: "snapshot entry' = snapshot_id"
          from sip_step_entries_settled[OF sip member]
          show "shard_settled (shards entry' (index, shard))"
          proof
            assume "\<exists>entry \<in> set (entries (system_sip sys)). entry_settled entry entry'"
            then obtain entry where "entry \<in> set (entries (system_sip sys))" "entry_settled entry entry'" by blast
            with named settled show ?thesis by (auto simp: entry_settled_def)
          next
            assume "\<exists>snapshot_id' source keys. event = Some (Create_snapshot
                                                                 snapshot_id'
                                                                 source
                                                                 keys)
                                               \<and> snapshot entry' = snapshot_id'"
            with named fresh created show ?thesis by (auto simp: event_snapshots_def)
          qed
        qed
        then show ?thesis by blast
      qed
    qed
    qed
  qed
qed


lemma link_shard_blobs_step:
  assumes "system_guarantee sys" and "link_store sys" and "link_shard_blobs sys"
    and "system_step participants sys sys'"
  shows "link_shard_blobs sys'"
proof (cases "system_restart sys sys'")
  case True
  then show ?thesis by (simp add: link_shard_blobs_def)
next
  case False
  from link_shard_blobs_step_not_restart[OF assms False]
  show ?thesis .
qed


lemma snapshot_status_published_blob_absent:
  assumes "link_shard_blobs sys" and "link_snapshot_status_unique sys" and "snapshot_status_published sys sys'"
    and "Init_shard_snapshot_status snapshot_id index shard previous \<in> system_snapshot_statuses (system_common sys')"
    and "Init_shard_snapshot_status snapshot_id index shard previous \<notin> system_snapshot_statuses (system_common sys)"
  shows "system_store (system_common sys) (Shard_snapshot_blob index shard snapshot_id) = None"
proof (rule ccontr)
  assume "\<not> ?thesis"
  with assms(1) have "(\<exists>previous'. Init_shard_snapshot_status snapshot_id index shard previous'
                                    \<in> system_snapshot_statuses (system_common sys))
                      \<or> (\<forall>entry \<in> set (entries (system_sip sys)). snapshot entry = snapshot_id
                           \<longrightarrow> shard_settled (shards entry (index, shard)))"
    by (auto simp: link_shard_blobs_def)
  moreover from assms(3) obtain entry index' shard' previous' where
    entry: "entry \<in> set (entries (system_sip sys))"
    "shards entry (index', shard') = Some (Shard_Snapshot_Status.Shard_init previous')"
    and common: "system_common sys' = (system_common sys)\<lparr>system_snapshot_statuses :=
         publish_statuses
             entry
             index'
             shard'
             previous'
             (system_snapshot_statuses (system_common sys))\<rparr>"
    by (auto simp: snapshot_status_published_def)
  from assms(4,5) common
  have target: "Init_shard_snapshot_status snapshot_id index shard previous
                = Init_shard_snapshot_status (snapshot entry) index' shard' previous'"
    by auto
  from target have eqs: "snapshot_id = snapshot entry" "index = index'" "shard = shard'"
    "previous = previous'" by simp_all
  ultimately show False
  proof (elim disjE)
    assume "\<exists>previous''. Init_shard_snapshot_status snapshot_id index shard previous'' \<in> system_snapshot_statuses (system_common sys)"
    then obtain previous'' where status: "Init_shard_snapshot_status
                                              snapshot_id
                                              index
                                              shard
                                              previous''
                                           \<in> system_snapshot_statuses (system_common sys)" by blast
    from assms(2) status entry(1) eqs entry(2) have "previous' = previous''"
      by (auto simp: link_snapshot_status_unique_def)
    with status eqs assms(5) show False by simp
  next
    assume "\<forall>entry \<in> set (entries (system_sip sys)). snapshot entry = snapshot_id
              \<longrightarrow> shard_settled (shards entry (index, shard))"
    with entry eqs show False by (auto simp: shard_settled_def terminal_status_def)
  qed
qed

end
