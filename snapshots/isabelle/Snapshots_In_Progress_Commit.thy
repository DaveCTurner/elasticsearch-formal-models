theory Snapshots_In_Progress_Commit
  imports Snapshots_In_Progress_Queueing
begin

section \<open>Queueing when a root generation is committed (SIP-G1, SIP-G2)\<close>

text \<open>
  The two steps that commit a root generation change the entries: the finalization removes a
  snapshot and rewrites the generations of the entries before it, and the end of a delete starts
  the queued shards. The lemmas show that the queueing clauses survive them.
\<close>

subsection \<open>Operations that leave the entries alone\<close>

lemma queueing_same_entries:
  assumes "queueing state"
    and "entries state' = entries state"
    and "repository_shard_generations state' = repository_shard_generations state"
    and "executing_deletion (deletions state) \<Longrightarrow> executing_deletion (deletions state')"
  shows "queueing state'"
  using assms
  by (auto simp: queueing_def shard_queueing_def queued_shards_follow_active_def generation_hand_over_def)

lemma executing_rebase_deletions_same:
  "executing_deletion (rebase_deletions old_generation new_generation deletion_list)
   \<longleftrightarrow> executing_deletion deletion_list"
  by (induct deletion_list) (auto simp: executing_deletion_def rebase_deletions_def)

subsection \<open>A finalized snapshot is removed\<close>

lemma latest_generation_all_same:
  "latest_generation generation (map (\<lambda>_. Shard_success generation) statuses) = generation"
  by (induction statuses) auto

lemma chain_rebase_entries:
  "chain key (rebase_entries old_generation new_generation entry_list) = chain key entry_list"
proof -
  have "\<forall>entry \<in> set entry_list. shards (if repository_state_id entry = old_generation
      then entry\<lparr>repository_state_id := new_generation\<rparr> else entry) key = shards entry key"
    by simp
  then show ?thesis
    unfolding rebase_entries_def by (rule mp[OF chain_map_same])
qed

lemma queueing_resolve:
  assumes "queueing state"
    and "entries state' = rebase_entries old_generation new_generation (entries state)"
    and "deletions state' = rebase_deletions old_generation new_generation (deletions state)"
    and "repository_shard_generations state' = repository_shard_generations state"
  shows "queueing state'"
  using assms
  by (simp add: queueing_def shard_queueing_def queued_shards_follow_active_def generation_hand_over_def
                chain_rebase_entries executing_rebase_deletions_same)

lemma queueing_finalize:
  assumes "queueing state" and "entries state = before @ finished # after" and "completed finished"
  shows "queueing (finalize_snapshot_state state before finished after new_generation)"
proof -
  let ?remaining = "map (rewrite_generations finished) before @ after"
  let ?state = "finalize_snapshot_state state before finished after new_generation"
  have entries_new: "entries ?state = rebase_entries (safe_generation state) new_generation ?remaining"
    by (simp add: finalize_snapshot_state_def Let_def)
  have chain_new: "\<And>key. chain key (entries ?state) =
      map (rewrite_status finished key) (chain key before) @ chain key after"
    by (simp add: entries_new chain_rebase_entries chain_append chain_rewrite_generations)
  have chain_old: "\<And>key. chain key (entries state) =
      chain key before @ (case shards finished key of None \<Rightarrow> [] | Some status \<Rightarrow> [status]) @ chain key after"
    using assms(2) by (simp add: chain_append split: option.splits)
  have base_new: "\<And>key. repository_shard_generations ?state key =
      (case shards finished key of Some (Shard_success generation) \<Rightarrow> generation
        | _ \<Rightarrow> repository_shard_generations state key)"
    by (simp add: finalize_snapshot_state_def Let_def)
  have executing_back: "\<not> executing_deletion (deletions ?state) \<Longrightarrow> \<not> executing_deletion (deletions state)"
    using executing_start_ready_deletions executing_rebase_deletions
    by (auto simp: finalize_snapshot_state_def Let_def)
  note queueing = queueing_sorted[OF assms(1)] and follow = queueing_follow[OF assms(1)]
    and hand_over = queueing_hand_over[OF assms(1)]
  \<comment> \<open>For a shard the finished snapshot does not cover, nothing changes. For a shard it covers, the
      earlier successes take the finished snapshot's generation.\<close>
  have unaffected: "\<And>key. shards finished key = None \<Longrightarrow>
      chain key (entries ?state) = chain key (entries state)
      \<and> repository_shard_generations ?state key = repository_shard_generations state key"
  proof -
    fix key assume none: "shards finished key = None"
    have "map (rewrite_status finished key) (chain key before) = chain key before"
      by (induction "chain key before") (auto simp: rewrite_status_def none)
    then show "chain key (entries ?state) = chain key (entries state)
               \<and> repository_shard_generations ?state key = repository_shard_generations state key"
      using none chain_new[of key] chain_old[of key] base_new[of key] by simp
  qed
  have affected: "\<And>key generation. shards finished key = Some (Shard_success generation) \<Longrightarrow>
      chain key (entries state) = chain key before @ Shard_success generation # chain key after
      \<and> chain key (entries ?state) = map (\<lambda>_. Shard_success generation) (chain key before) @ chain key after
      \<and> repository_shard_generations ?state key = generation
      \<and> (\<forall>status \<in> set (chain key before). \<exists>success_generation. status = Shard_success success_generation)"
  proof -
    fix key generation assume covered: "shards finished key = Some (Shard_success generation)"
    from chain_old[of key] covered have old: "chain key (entries state) = chain key before @ Shard_success generation # chain key after"
      by simp
    from queueing[of key] old have before_success:
      "\<forall>status \<in> set (chain key before). \<exists>success_generation. status = Shard_success success_generation"
      using chain_around_success(1) by metis
    then have "map (rewrite_status finished key) (chain key before) = map (\<lambda>_. Shard_success generation) (chain key before)"
      by (intro map_cong) (auto simp: rewrite_status_def covered)
    with chain_new[of key] base_new[of key] covered old
    show
      "chain key (entries state) = chain key before @ Shard_success generation # chain key after
       \<and> chain key (entries ?state) = map (\<lambda>_. Shard_success generation) (chain key before) @ chain key after
       \<and> repository_shard_generations ?state key = generation
       \<and> (\<forall>status \<in> set (chain key before). \<exists>success_generation. status = Shard_success success_generation)"
      using before_success by simp
  qed
  have covered_or_not: "\<And>key. shards finished key = None
                              \<or> (\<exists>generation. shards finished key = Some (Shard_success generation))"
    using assms(3) by (auto simp: completed_def) (metis option.exhaust)
  show ?thesis
    unfolding queueing_def shard_queueing_def queued_shards_follow_active_def generation_hand_over_def
  proof (intro conjI allI impI)
    fix key
    from covered_or_not[of key] show "sorted_wrt chain_before (chain key (entries ?state))"
    proof
      assume "shards finished key = None"
      with unaffected queueing show ?thesis by simp
    next
      assume "\<exists>generation. shards finished key = Some (Shard_success generation)"
      then obtain generation where covered: "shards finished key = Some (Shard_success generation)" by blast
      from affected[OF covered] have old: "chain key (entries state) = chain key before @ Shard_success generation # chain key after"
        and new: "chain key (entries ?state) = map (\<lambda>_. Shard_success generation) (chain key before) @ chain key after"
        by blast+
      from queueing[of key] old have "sorted_wrt chain_before (chain key after)"
        using chain_around_success(2) by metis
      then show ?thesis using new sorted_success_prefix[of "map (\<lambda>_. Shard_success generation) (chain key before)"]
        by auto
    qed
  next
    fix key
    assume not_executing: "\<not> executing_deletion (deletions ?state)"
      and queued: "Shard_queued \<in> set (chain key (entries ?state))"
    from executing_back[OF not_executing] have not_executing_old: "\<not> executing_deletion (deletions state)" .
    from covered_or_not[of key] show "\<exists>generation. Shard_init generation \<in> set (chain key (entries ?state))"
    proof
      assume "shards finished key = None"
      with unaffected queued follow[OF not_executing_old]
      show ?thesis by simp
    next
      assume "\<exists>generation. shards finished key = Some (Shard_success generation)"
      then obtain generation where covered: "shards finished key = Some (Shard_success generation)" by blast
      from affected[OF covered] have old: "chain key (entries state) = chain key before @ Shard_success generation # chain key after"
        and new: "chain key (entries ?state) = map (\<lambda>_. Shard_success generation) (chain key before) @ chain key after"
        by blast+
      from affected[OF covered] have before_success: "\<forall>status \<in> set (chain key before). \<exists>success_generation. status = Shard_success success_generation"
        by blast
      from queued new have "Shard_queued \<in> set (chain key after)" by auto
      with old have "Shard_queued \<in> set (chain key (entries state))" by simp
      from follow[OF not_executing_old this] old new before_success
      show ?thesis by auto
    qed
  next
    fix key before_key generation after_key
    assume "chain key (entries ?state) = before_key @ Shard_init generation # after_key"
    then have eq: "chain key (entries ?state) = before_key @ Shard_init generation # after_key" by simp
    show "generation = latest_generation (repository_shard_generations ?state key) before_key"
    proof -
      from covered_or_not[of key] show ?thesis
      proof
        assume "shards finished key = None"
        with unaffected eq hand_over show ?thesis by simp
      next
        assume "\<exists>generation. shards finished key = Some (Shard_success generation)"
        then obtain finished_generation where covered: "shards finished key = Some (Shard_success finished_generation)" by blast
        from affected[OF covered] have old: "chain key (entries state) = chain key before @ Shard_success finished_generation # chain key after"
          and new: "chain key (entries ?state) = map (\<lambda>_. Shard_success finished_generation) (chain key before) @ chain key after"
          and base: "repository_shard_generations ?state key = finished_generation" by blast+
        let ?rewritten = "map (\<lambda>_. Shard_success finished_generation) (chain key before)"
        from eq new have "?rewritten @ chain key after = before_key @ Shard_init generation # after_key" by simp
        from split_at_init[OF this] obtain after_before where
          after_split: "chain key after = after_before @ Shard_init generation # after_key"
          and before_key: "before_key = ?rewritten @ after_before" by auto
        from old after_split have old_split:
          "chain key (entries state) = (chain key before @ Shard_success finished_generation # after_before) @ Shard_init generation # after_key"
          by simp
        from hand_over[OF old_split] have generation_old:
          "generation = latest_generation (repository_shard_generations state key)
             (chain key before @ Shard_success finished_generation # after_before)" .
        from queueing[of key] old_split have "\<forall>status \<in> set (chain key before @ Shard_success finished_generation # after_before).
            \<exists>success_generation. status = Shard_success success_generation"
          using chain_around_init(1) by metis
        then have after_success: "\<forall>status \<in> set after_before. \<exists>success_generation. status = Shard_success success_generation"
          by simp
        show ?thesis using base before_key generation_old
        proof (cases after_before rule: rev_cases)
          case Nil
          with generation_old base before_key show ?thesis
            by (simp add: latest_generation_append latest_generation_all_same)
        next
          case (snoc initial_after last_status)
          with after_success obtain last_generation where "last_status = Shard_success last_generation" by auto
          with snoc generation_old base before_key
          show ?thesis
            by (simp add: latest_generation_append)
        qed
      qed
    qed
  qed
qed

subsection \<open>An executing delete finishes and queued shards start\<close>

lemma queueing_publish_delete:
  assumes "queueing state" and "no_active_shard_while_executing state"
    and "executing_deletion (deletions state)"
  shows "queueing (publish_delete_state state new_generation new_shard_generations)"
proof -
  let ?state = "publish_delete_state state new_generation new_shard_generations"
  from assms(2,3) have no_init: "\<And>key generation. Shard_init generation \<notin> set (chain key (entries state))"
    by (auto simp: no_active_shard_while_executing_def chain_members has_init_def)
  have chain_new: "\<And>key. chain key (entries ?state) = chain key (entries state)"
    by (simp add: publish_delete_state_def Let_def chain_rebase_entries)
  note queueing = assms(1)[unfolded queueing_def shard_queueing_def queued_shards_follow_active_def generation_hand_over_def]
  show ?thesis
    unfolding queueing_def shard_queueing_def queued_shards_follow_active_def generation_hand_over_def
  proof (intro conjI allI impI)
    fix key
    show "sorted_wrt chain_before (chain key (entries ?state))"
      using chain_new conjunct1[OF queueing] by (cases key) simp
  next
    fix key
    assume "\<not> executing_deletion (deletions ?state)" "Shard_queued \<in> set (chain key (entries ?state))"
    with assms(3) show "\<exists>generation. Shard_init generation \<in> set (chain key (entries ?state))"
      by (simp add: publish_delete_state_def Let_def executing_rebase_deletions)
  next
    fix key before_key generation after_key
    assume "chain key (entries ?state) = before_key @ Shard_init generation # after_key"
    with chain_new no_init show "generation = latest_generation (repository_shard_generations ?state key) before_key"
      by (metis in_set_conv_decomp)
  qed
qed

lemma queueing_finish_delete:
  assumes "queueing state" and "no_active_shard_while_executing state"
    and "executing_deletion (deletions state)"
  shows "queueing (finish_delete_state state before deleted after)"
proof -
  let ?state = "finish_delete_state state before deleted after"
  let ?start_generation = "inflight_generation (repository_shard_generations state) (entries state)"
  have entries_new: "entries ?state = start_queued_shards ?start_generation {} (entries state)"
    by (simp add: finish_delete_state_def Let_def)
  have chain_new: "\<And>key. chain key (entries ?state) =
      start_first_queued (?start_generation key) (chain key (entries state))"
    by (simp add: entries_new chain_start_queued_shards)
  have base_new: "\<And>key. repository_shard_generations ?state key = repository_shard_generations state key"
    by (simp add: finish_delete_state_def Let_def)
  from assms(2,3) have no_init: "\<And>key generation. Shard_init generation \<notin> set (chain key (entries state))"
    by (auto simp: no_active_shard_while_executing_def chain_members has_init_def)
  note queueing = queueing_sorted[OF assms(1)]
  show ?thesis
    unfolding queueing_def shard_queueing_def queued_shards_follow_active_def generation_hand_over_def
  proof (intro conjI allI impI)
    fix key
    show "sorted_wrt chain_before (chain key (entries ?state))"
      using chain_new sorted_start_first_queued[OF queueing no_init] by simp
  next
    fix key
    assume queued: "Shard_queued \<in> set (chain key (entries ?state))"
    from queued chain_new have "Shard_queued \<in> set (chain key (entries state))"
      using queued_in_start_first_queued by simp
    from init_in_start_first_queued[OF this] chain_new
    show "\<exists>generation. Shard_init generation \<in> set (chain key (entries ?state))"
      by auto
  next
    fix key before_key generation after_key
    assume "chain key (entries ?state) = before_key @ Shard_init generation # after_key"
    with chain_new have eq: "start_first_queued (?start_generation key) (chain key (entries state))
        = before_key @ Shard_init generation # after_key" by simp
    show "generation = latest_generation (repository_shard_generations ?state key) before_key"
    proof (cases "Shard_queued \<in> set (chain key (entries state))")
      case False
      with eq start_first_queued_none have "chain key (entries state) = before_key @ Shard_init generation # after_key"
        by simp
      then have "Shard_init generation \<in> set (chain key (entries state))" by simp
      with no_init show ?thesis by blast
    next
      case True
      from start_first_queued_split[OF True, of "?start_generation key"] obtain queued_before queued_after where
        old: "chain key (entries state) = queued_before @ Shard_queued # queued_after"
        and not_before: "Shard_queued \<notin> set queued_before"
        and started: "start_first_queued (?start_generation key) (chain key (entries state))
          = queued_before @ Shard_init (?start_generation key) # queued_after" by blast
      from eq started have "queued_before @ Shard_init (?start_generation key) # queued_after
          = before_key @ Shard_init generation # after_key" by simp
      have no_init_key: "\<And>other. Shard_init other \<notin> set (chain key (entries state))" using no_init by blast
      have "\<forall>other. Shard_init other \<notin> set queued_before" using no_init_key old by auto
      from split_at_init[OF \<open>queued_before @ Shard_init (?start_generation key) # queued_after = before_key @ Shard_init generation # after_key\<close> this]
      obtain ys_before where ys: "Shard_init (?start_generation key) # queued_after = ys_before @ Shard_init generation # after_key"
        and before_key: "before_key = queued_before @ ys_before" by blast
      have ys_before: "ys_before = []"
      proof (cases ys_before)
        case Nil
        then show ?thesis by simp
      next
        case (Cons first remaining)
        with ys have "Shard_init generation \<in> set queued_after" by (auto simp: Cons_eq_append_conv)
        with no_init_key old show ?thesis by auto
      qed
      with ys have generation: "generation = ?start_generation key" by simp
      from queueing[of key] old have "\<forall>status \<in> set queued_after. status = Shard_queued"
        by (auto simp: sorted_wrt_append chain_before_def)
      then have no_success: "\<And>success_generation. Shard_success success_generation \<notin> set queued_after" by auto
      from generation old have "generation = latest_generation (repository_shard_generations state key) (queued_before @ Shard_queued # queued_after)"
        by (simp add: inflight_generation_def)
      also have "\<dots> = latest_generation (repository_shard_generations state key) queued_before"
        using no_success by (simp add: latest_generation_append latest_generation_no_success)
      finally show ?thesis using base_new before_key ys_before by simp
    qed
  qed
qed

lemma queueing_fail_delete:
  assumes "queueing state" and "no_active_shard_while_executing state"
    and "executing_deletion (deletions state)"
  shows "queueing (fail_delete_state state before after)"
proof -
  let ?state = "fail_delete_state state before after"
  let ?start_generation = "inflight_generation (repository_shard_generations state) (entries state)"
  have entries_new: "entries ?state = start_queued_shards ?start_generation {} (entries state)"
    by (simp add: fail_delete_state_def Let_def)
  have chain_new: "\<And>key. chain key (entries ?state) =
      start_first_queued (?start_generation key) (chain key (entries state))"
    by (simp add: entries_new chain_start_queued_shards)
  have base_new: "\<And>key. repository_shard_generations ?state key = repository_shard_generations state key"
    by (simp add: fail_delete_state_def Let_def)
  from assms(2,3) have no_init: "\<And>key generation. Shard_init generation \<notin> set (chain key (entries state))"
    by (auto simp: no_active_shard_while_executing_def chain_members has_init_def)
  note queueing = queueing_sorted[OF assms(1)]
  show ?thesis
    unfolding queueing_def shard_queueing_def queued_shards_follow_active_def generation_hand_over_def
  proof (intro conjI allI impI)
    fix key
    show "sorted_wrt chain_before (chain key (entries ?state))"
      using chain_new sorted_start_first_queued[OF queueing no_init] by simp
  next
    fix key
    assume queued: "Shard_queued \<in> set (chain key (entries ?state))"
    from queued chain_new have "Shard_queued \<in> set (chain key (entries state))"
      using queued_in_start_first_queued by simp
    from init_in_start_first_queued[OF this] chain_new
    show "\<exists>generation. Shard_init generation \<in> set (chain key (entries ?state))"
      by auto
  next
    fix key before_key generation after_key
    assume "chain key (entries ?state) = before_key @ Shard_init generation # after_key"
    with chain_new have eq: "start_first_queued (?start_generation key) (chain key (entries state))
        = before_key @ Shard_init generation # after_key" by simp
    show "generation = latest_generation (repository_shard_generations ?state key) before_key"
    proof (cases "Shard_queued \<in> set (chain key (entries state))")
      case False
      with eq start_first_queued_none have "chain key (entries state) = before_key @ Shard_init generation # after_key"
        by simp
      then have "Shard_init generation \<in> set (chain key (entries state))" by simp
      with no_init show ?thesis by blast
    next
      case True
      from start_first_queued_split[OF True, of "?start_generation key"] obtain queued_before queued_after where
        old: "chain key (entries state) = queued_before @ Shard_queued # queued_after"
        and not_before: "Shard_queued \<notin> set queued_before"
        and started: "start_first_queued (?start_generation key) (chain key (entries state))
          = queued_before @ Shard_init (?start_generation key) # queued_after" by blast
      from eq started have "queued_before @ Shard_init (?start_generation key) # queued_after
          = before_key @ Shard_init generation # after_key" by simp
      have no_init_key: "\<And>other. Shard_init other \<notin> set (chain key (entries state))" using no_init by blast
      have "\<forall>other. Shard_init other \<notin> set queued_before" using no_init_key old by auto
      from split_at_init[OF \<open>queued_before @ Shard_init (?start_generation key) # queued_after = before_key @ Shard_init generation # after_key\<close> this]
      obtain ys_before where ys: "Shard_init (?start_generation key) # queued_after = ys_before @ Shard_init generation # after_key"
        and before_key: "before_key = queued_before @ ys_before" by blast
      have ys_before: "ys_before = []"
      proof (cases ys_before)
        case Nil
        then show ?thesis by simp
      next
        case (Cons first remaining)
        with ys have "Shard_init generation \<in> set queued_after" by (auto simp: Cons_eq_append_conv)
        with no_init_key old show ?thesis by auto
      qed
      with ys have generation: "generation = ?start_generation key" by simp
      from queueing[of key] old have "\<forall>status \<in> set queued_after. status = Shard_queued"
        by (auto simp: sorted_wrt_append chain_before_def)
      then have no_success: "\<And>success_generation. Shard_success success_generation \<notin> set queued_after" by auto
      from generation old have "generation = latest_generation (repository_shard_generations state key) (queued_before @ Shard_queued # queued_after)"
        by (simp add: inflight_generation_def)
      also have "\<dots> = latest_generation (repository_shard_generations state key) queued_before"
        using no_success by (simp add: latest_generation_append latest_generation_no_success)
      finally show ?thesis using base_new before_key ys_before by simp
    qed
  qed
qed

end
