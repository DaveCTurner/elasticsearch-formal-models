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

subsection \<open>The link\<close>

definition link_results :: "system \<Rightarrow> bool"
  where "link_results sys =
    (\<forall>snapshot_id key. system_results (system_common sys) snapshot_id key \<noteq> None
       \<longrightarrow> snapshot_id \<in> system_created sys
         \<and> (\<forall>entry \<in> set (entries (system_sip sys)).
              snapshot entry = snapshot_id \<longrightarrow> shards entry key \<noteq> None))"

lemma link_results_initial:
  assumes "system_initial sys"
  shows "link_results sys"
  using assms by (simp add: link_results_def system_initial_def)

lemma system_step_results:
  assumes "system_step participants sys sys'"
  shows "system_results (system_common sys') = system_results (system_common sys)
         \<or> (\<exists>result. system_results (system_common sys') =
                        record_shard_result result (system_results (system_common sys))
                     \<and> sip_step
                           (system_sip sys)
                           (Some (Receive_shard_result result))
                           (system_sip sys')
                     \<and> system_created sys' = system_created sys)"
  using assms
  by (cases rule: system_step.cases)
     (auto simp: shard_inject_def finalize_inject_def delete_inject_def restore_inject_def
      removal_inject_def root_inject_def dest: finalizer_step_results)

lemma sip_step_receive_result:
  assumes "sip_step
               state
               (Some (Receive_shard_result
  (Shard_snapshot_result snapshot_id index shard (Shard_snapshot_success reported))))
               state'"
  shows "\<exists>entry \<in> set (entries state). snapshot entry = snapshot_id
                                       \<and> shards entry (index, shard) \<noteq> None"
  using assms by (cases rule: sip_step.cases) auto

lemma distinct_snapshots_same:
  assumes "distinct_snapshots state" and "entry \<in> set (entries state)" and "other \<in> set (entries state)"
    and "snapshot entry = snapshot other"
  shows "entry = other"
  using assms by (auto simp: distinct_snapshots_def distinct_map inj_on_def)

lemma link_results_old:
  assumes "link_results sys" and "system_step participants sys sys'"
    and known: "system_results (system_common sys) snapshot_id key \<noteq> None"
    and member: "entry' \<in> set (entries (system_sip sys'))" and named: "snapshot entry' = snapshot_id"
  shows "shards entry' key \<noteq> None"
proof -
  from assms(1)[unfolded link_results_def, rule_format, OF known]
  have created: "snapshot_id \<in> system_created sys"
    and held: "\<forall>entry \<in> set (entries (system_sip sys)). snapshot entry = snapshot_id
                                                     \<longrightarrow> shards entry key \<noteq> None"
    by blast+
  from system_step_sip_events[OF assms(2)]
  have cases: "system_sip sys' = system_sip sys
               \<or> (\<exists>event. sip_step (system_sip sys) event (system_sip sys')
                          \<and> event_snapshots event \<inter> system_created sys = {})"
    by blast
  show ?thesis
  proof (cases "system_sip sys' = system_sip sys")
    case True
    with held member named show ?thesis by simp
  next
    case False
    with cases obtain event where step: "sip_step (system_sip sys) event (system_sip sys')"
      and disjoint: "event_snapshots event \<inter> system_created sys = {}" by blast
    from sip_step_entries_keeps[OF step member]
    consider (kept) entry where "entry \<in> set (entries (system_sip sys))" "entry_keeps entry entry'"
      | (fresh) other keys where "event = Some (Create_snapshot other keys)" "snapshot entry' = other"
      by blast
    then show ?thesis
    proof cases
      case kept
      with held named show ?thesis by (metis entry_keeps_key entry_keeps_snapshot)
    next
      case fresh
      with named disjoint created show ?thesis by (auto simp: event_snapshots_def)
    qed
  qed
qed

lemma link_results_step:
  assumes "system_guarantee sys" and "live_entries_created sys" and "link_results sys"
    and "system_step participants sys sys'"
  shows "link_results sys'"
  unfolding link_results_def
proof (intro allI impI)
  fix snapshot_id key
  assume results': "system_results (system_common sys') snapshot_id key \<noteq> None"
  have distinct: "distinct_snapshots (system_sip sys)"
    using assms(1) by (simp add: system_guarantee_def sip_guarantee_def)
  have created_mono: "system_created sys \<subseteq> system_created sys'"
    using system_step_sip_events[OF assms(4)] by auto
  have old: "\<And>entry'. system_results (system_common sys) snapshot_id key \<noteq> None
       \<Longrightarrow> entry' \<in> set (entries (system_sip sys')) \<Longrightarrow> snapshot entry' = snapshot_id
       \<Longrightarrow> shards entry' key \<noteq> None"
    by (rule link_results_old[OF assms(3) assms(4)])
  from system_step_results[OF assms(4)] show "snapshot_id \<in> system_created sys'
                                              \<and> (\<forall>entry \<in> set (entries (system_sip sys')). snapshot entry = snapshot_id \<longrightarrow> shards entry key \<noteq> None)"
  proof (elim disjE)
    assume same: "system_results (system_common sys') = system_results (system_common sys)"
    with results' have "system_results (system_common sys) snapshot_id key \<noteq> None" by simp
    from assms(3)[unfolded link_results_def, rule_format, OF this] created_mono old this
    show ?thesis by blast
  next
    assume "\<exists>result. system_results (system_common sys') =
                        record_shard_result result (system_results (system_common sys))
                     \<and> sip_step
                           (system_sip sys)
                           (Some (Receive_shard_result result))
                           (system_sip sys')
                     \<and> system_created sys' = system_created sys"
    then obtain result where recorded: "system_results (system_common sys') =
                        record_shard_result result (system_results (system_common sys))"
      and step: "sip_step (system_sip sys) (Some (Receive_shard_result result)) (system_sip sys')"
      and created: "system_created sys' = system_created sys" by blast
    show ?thesis
    proof (cases "system_results (system_common sys) snapshot_id key = None")
      case False
      from assms(3)[unfolded link_results_def, rule_format, OF False] created old False
      show ?thesis by blast
    next
      case True
      obtain recorded_snapshot recorded_index recorded_shard outcome where
        shape: "result
                = Shard_snapshot_result recorded_snapshot recorded_index recorded_shard outcome"
        by (cases result)
      with results' recorded True obtain reported where
        result: "result = Shard_snapshot_result
                              snapshot_id
                              (fst key)
                              (snd key)
                              (Shard_snapshot_success reported)"
        by (cases outcome) (auto simp: record_shard_result_def split: if_splits)
      from sip_step_receive_result[OF step[unfolded result, simplified]]
      obtain entry where member: "entry \<in> set (entries (system_sip sys))"
        and named: "snapshot entry = snapshot_id" and held: "shards entry key \<noteq> None" by auto
      from assms(2) member named created
      have "snapshot_id \<in> system_created sys'" by (auto simp: live_entries_created_def entry_snapshots_def)
      moreover have "\<forall>entry' \<in> set (entries (system_sip sys')). snapshot entry' = snapshot_id
                       \<longrightarrow> shards entry' key \<noteq> None"
      proof (intro ballI impI)
        fix entry'
        assume member': "entry' \<in> set (entries (system_sip sys'))" and named': "snapshot entry' = snapshot_id"
        from sip_step_entries_keeps[OF step member'] result
        obtain other where "other \<in> set (entries (system_sip sys))" "entry_keeps other entry'"
          by auto
        with named named' distinct_snapshots_same[OF distinct member] held
        show "shards entry' key \<noteq> None"
          by (metis entry_keeps_key entry_keeps_snapshot)
      qed
      ultimately show ?thesis by blast
    qed
  qed
qed

end
