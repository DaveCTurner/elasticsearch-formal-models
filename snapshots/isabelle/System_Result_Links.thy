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
  proof (cases "shards first key = Some Shard_Snapshot_Status.Shard_queued")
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
    then show ?thesis by (auto simp: entry_keeps_def intro!: bexI[of _ first])
  next
    assume "entry' \<in> set (start_queued_shards
                              start_generation
                              (started \<union> {key. shards first key = Some Shard_Snapshot_Status.Shard_queued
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
      by (cases "shards entry key") (auto simp: rewrite_generations_def split: option.splits Shard_Snapshot_Status.shard_snapshot_status.splits)
  qed
  then show ?thesis by (simp add: entry_keeps_def rewrite_generations_def)
qed

lemma distinct_snapshots_same:
  assumes "distinct_snapshots state" and "entry \<in> set (entries state)" and "other \<in> set (entries state)"
    and "snapshot entry = snapshot other"
  shows "entry = other"
  using assms by (auto simp: distinct_snapshots_def distinct_map inj_on_def)

end
