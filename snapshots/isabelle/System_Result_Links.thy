theory System_Result_Links
  imports System_Register_Indices
begin

section \<open>The results of a snapshot name keys that its entry holds\<close>

text \<open>
  The master records a shard's result only for a shard the entry of the snapshot holds. An entry's
  set of shard keys never changes while it is in the list, so the results of a snapshot name only
  keys of its entry, and only snapshots that were created (the finalize reads them, and the indices
  they name are then indices of the entry).
\<close>

definition entry_keeps :: "snapshot_entry \<Rightarrow> snapshot_entry \<Rightarrow> bool"
  where "entry_keeps entry entry' =
    (snapshot entry' = snapshot entry
     \<and> (\<forall>key. shards entry' key \<noteq> None \<longleftrightarrow> shards entry key \<noteq> None))"

lemma entry_keeps_refl: "entry_keeps entry entry"
  by (simp add: entry_keeps_def)

lemma entry_keeps_key:
  "entry_keeps entry entry' \<Longrightarrow> (shards entry' key \<noteq> None) = (shards entry key \<noteq> None)"
  by (metis entry_keeps_def)

lemma entry_keeps_snapshot: "entry_keeps entry entry' \<Longrightarrow> snapshot entry' = snapshot entry"
  by (simp add: entry_keeps_def)

lemma entry_keeps_in: "entry \<in> set entries_list \<Longrightarrow> \<exists>other \<in> set entries_list. entry_keeps other entry"
  by (auto intro: bexI[of _ entry] simp: entry_keeps_refl)

lemma hand_over_shard_keeps:
  "entry' \<in> set (hand_over_shard key shard_generation entries_list)
    \<Longrightarrow> \<exists>entry \<in> set entries_list. entry_keeps entry entry'"
proof (induct entries_list)
  case Nil
  then show ?case by simp
next
  case (Cons first rest)
  show ?case
  proof (cases "shards first key = Some Snapshots_In_Progress.Shard_queued")
    case True
    with Cons.prems show ?thesis
      by (auto simp: entry_keeps_def split: if_splits)
  next
    case False
    with Cons.prems have "entry' = first \<or> entry' \<in> set (hand_over_shard key shard_generation rest)"
      by simp
    then show ?thesis
    proof
      assume "entry' = first"
      then show ?thesis by (auto intro: bexI[of _ first] simp: entry_keeps_refl)
    next
      assume "entry' \<in> set (hand_over_shard key shard_generation rest)"
      from Cons.hyps[OF this] show ?thesis by auto
    qed
  qed
qed

lemma start_queued_shards_keeps:
  "entry' \<in> set (start_queued_shards start_generation started entries_list)
    \<Longrightarrow> \<exists>entry \<in> set entries_list. entry_keeps entry entry'"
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
    then show ?thesis by (auto simp: entry_keeps_def intro!: bexI[of _ first])
  next
    assume "entry' \<in> set (start_queued_shards
                              start_generation
                              (started \<union> {key. shards first key = Some Snapshots_In_Progress.Shard_queued
                                          \<and> key \<notin> started})
                              rest)"
    from Cons.hyps[OF this] show ?thesis by auto
  qed
qed

lemma rebase_entries_keeps:
  "entry' \<in> set (rebase_entries old_gen new_gen entries_list)
    \<Longrightarrow> \<exists>entry \<in> set entries_list. entry_keeps entry entry'"
  by (auto simp: rebase_entries_def entry_keeps_def split: if_splits)

lemma rewrite_generations_keeps: "entry_keeps entry (rewrite_generations finished entry)"
proof -
  have "\<And>key. (shards (rewrite_generations finished entry) key \<noteq> None) = (shards entry key \<noteq> None)"
  proof -
    fix key
    show "(shards (rewrite_generations finished entry) key \<noteq> None) = (shards entry key \<noteq> None)"
      by (cases "shards entry key") (auto simp: rewrite_generations_def split: option.splits shard_status.splits)
  qed
  then show ?thesis by (simp add: entry_keeps_def rewrite_generations_def)
qed

lemma sip_step_entries_keeps:
  assumes "sip_step state event state'" and "entry' \<in> set (entries state')"
  shows "(\<exists>entry \<in> set (entries state). entry_keeps entry entry')
         \<or> (\<exists>snapshot_id keys. event = Some (Create_snapshot snapshot_id keys)
                               \<and> snapshot entry' = snapshot_id
                               \<and> (\<forall>key. shards entry' key \<noteq> None \<longrightarrow> key \<in> keys))"
  using assms(1)
proof (cases rule: sip_step.cases)
  case (create_snapshot snapshot_id keys)
  with assms(2) show ?thesis by (auto dest: entry_keeps_in split: if_splits)
next
  case (update_shard_snapshot_status snapshot_id index shard generation before entry after previous)
  with assms(2) have "entry' \<in> set before
                      \<or> entry' \<in> set (hand_over_shard (index, shard) generation after)
                      \<or> entry' = entry\<lparr>shards := (shards entry)((index, shard) \<mapsto> Snapshots_In_Progress.Shard_success generation)\<rparr>"
    by auto
  then show ?thesis
  proof (elim disjE)
    assume "entry' \<in> set before"
    with update_shard_snapshot_status show ?thesis by (auto dest: entry_keeps_in)
  next
    assume "entry' \<in> set (hand_over_shard (index, shard) generation after)"
    from hand_over_shard_keeps[OF this] update_shard_snapshot_status
    show ?thesis by auto
  next
    assume "entry' = entry\<lparr>shards := (shards entry)((index, shard) \<mapsto> Snapshots_In_Progress.Shard_success generation)\<rparr>"
    with update_shard_snapshot_status show ?thesis
      by (auto simp: entry_keeps_def intro!: bexI[of _ entry])
  qed
next
  case (finalize_snapshot_done snapshot_id generation before entry after)
  with assms(2) have rebased: "entry' \<in> set (rebase_entries
                                                 (safe_generation state)
                                                 generation
                                                 (map (rewrite_generations entry) before @ after))"
    by (auto simp: finalize_snapshot_state_def Let_def)
  from rebase_entries_keeps[OF rebased] obtain mid where
    mid: "mid \<in> set (map (rewrite_generations entry) before @ after)" "entry_keeps mid entry'" by blast
  from mid(1) have "(\<exists>old \<in> set before. mid = rewrite_generations entry old) \<or> mid \<in> set after" by auto
  then show ?thesis
  proof
    assume "\<exists>old \<in> set before. mid = rewrite_generations entry old"
    then obtain old where "old \<in> set before" "mid = rewrite_generations entry old" by blast
    with mid(2) finalize_snapshot_done rewrite_generations_keeps[of old entry]
    show ?thesis
      by (auto simp: entry_keeps_def)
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
  from rebase_entries_keeps[OF this] obtain mid where
    "mid \<in> set (start_queued_shards
                    (inflight_generation new_shard_generations (entries state))
                    {}
                    (entries state))"
    "entry_keeps mid entry'" by blast
  from start_queued_shards_keeps[OF this(1)] this(2)
  show ?thesis
    by (auto simp: entry_keeps_def)
qed (use assms(2) in \<open>auto intro: bexI[of _ entry'] simp: entry_keeps_refl\<close>)

lemma distinct_snapshots_same:
  assumes "distinct_snapshots state" and "entry \<in> set (entries state)" and "other \<in> set (entries state)"
    and "snapshot entry = snapshot other"
  shows "entry = other"
  using assms by (auto simp: distinct_snapshots_def distinct_map inj_on_def)

end
