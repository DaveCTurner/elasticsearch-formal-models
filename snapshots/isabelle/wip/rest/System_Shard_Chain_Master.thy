theory System_Shard_Chain_Master
  imports System_Shard_Chain
begin

section \<open>The chain across a step of the master\<close>

text \<open>
  The chain of the shard generations under the steps of the master.
\<close>

text \<open>
  What a step of the master other than a shard result does to the chain: either no entry has a
  success afterwards (a delete is executing), or the chain holds in the same store for the new
  entries and the new copy, and every success of the new entries comes from a success of an old
  entry of the same snapshot, with a generation the master held before.
\<close>

definition chain_facts ::
  "repository_blob_store \<Rightarrow> sip_state \<Rightarrow> sip_state \<Rightarrow> bool"
  where "chain_facts store state state' =
    ((\<forall>entry \<in> set (entries state'). \<forall>key shard_gen.
         shards entry key \<noteq> Some (Shard_Snapshot_Status.Shard_success shard_gen))
     \<or> ((\<forall>key. shard_chain_ok store key (repository_shard_generations state' key) (entries state'))
        \<and> (\<forall>entry key shard_gen. entry \<in> set (entries state')
             \<longrightarrow> shards entry key = Some (Shard_Snapshot_Status.Shard_success shard_gen)
             \<longrightarrow> (\<exists>old \<in> set (entries state). snapshot old = snapshot entry
                                            \<and> (\<exists>old_gen. shards old key = Some (Shard_Snapshot_Status.Shard_success old_gen)))
               \<and> shard_held state key shard_gen)
        \<and> (\<forall>key. shard_held state key (repository_shard_generations state' key))))"

lemma start_queued_shards_no_success:
  assumes "\<forall>entry \<in> set entry_list. \<forall>key shard_gen. shards entry key \<noteq> Some (Shard_Snapshot_Status.Shard_success shard_gen)"
  shows "\<forall>entry \<in> set (start_queued_shards start_generation started entry_list).
           \<forall>key shard_gen. shards entry key \<noteq> Some (Shard_Snapshot_Status.Shard_success shard_gen)"
  using assms by (induction entry_list arbitrary: started) (auto split: if_splits)

lemma initial_shard_status_not_success:
  "initial_shard_status state key \<noteq> Shard_Snapshot_Status.Shard_success shard_gen"
  by (auto simp: initial_shard_status_def split: if_splits)

lemma hand_over_shard_origin:
  assumes "entry \<in> set (hand_over_shard key_handed shard_gen entry_list)"
    and "shards entry key = Some (Shard_Snapshot_Status.Shard_success success_gen)"
  shows "\<exists>old \<in> set entry_list. snapshot old = snapshot entry
                                \<and> shards old key = Some (Shard_Snapshot_Status.Shard_success success_gen)"
  using assms
proof (induction entry_list)
  case Nil
  then show ?case by simp
next
  case (Cons head rest)
  show ?case
  proof (cases "shards head key_handed = Some Shard_queued")
    case True
    with Cons show ?thesis by (auto split: if_splits)
  next
    case False
    with Cons show ?thesis by auto
  qed
qed

lemma success_files_update: "success_files store key (entry\<lparr>shards := new_shards\<rparr>) shard_gen
                             = success_files store key entry shard_gen"
  by (simp add: success_files_def)

lemma shard_chain_ok_failed:
  assumes init: "shards entry position = Some (Shard_Snapshot_Status.Shard_init previous)"
  shows "shard_chain_ok
             store
             key
             current
             (before @ entry\<lparr>shards := (shards entry)(position \<mapsto> Shard_failed)\<rparr>
                # hand_over_shard position previous after)
         =
          shard_chain_ok store key current (before @ entry # after)"
proof (cases "key = position")
  case True
  with init show ?thesis by (simp add: shard_chain_ok_append shard_chain_ok_hand_over)
next
  case False
  show ?thesis
    by (simp add: shard_chain_ok_append shard_chain_ok_hand_over success_files_update False
        split: option.splits Shard_Snapshot_Status.shard_snapshot_status.splits)
qed

lemma chain_facts_abort:
  assumes entries: "entries state' = abort_entries targets (entries state)"
    and copy: "repository_shard_generations state' = repository_shard_generations state"
    and chain: "\<forall>key. shard_chain_ok
                          store
                          key
                          (repository_shard_generations state key)
                          (entries state)"
  shows "chain_facts store state state'"
proof -
  have origin: "\<And>entry' key shard_gen. entry' \<in> set (entries state')
      \<Longrightarrow> shards entry' key = Some (Shard_Snapshot_Status.Shard_success shard_gen)
      \<Longrightarrow> \<exists>old \<in> set (entries state). snapshot old = snapshot entry'
                                    \<and> shards old key = Some (Shard_Snapshot_Status.Shard_success shard_gen)"
  proof -
    fix entry' key shard_gen
    assume member: "entry' \<in> set (entries state')"
      and success: "shards entry' key = Some (Shard_Snapshot_Status.Shard_success shard_gen)"
    from member entries obtain old where old: "old \<in> set (entries state)"
      and variant: "entry' = old \<or> entry' = abort_entry old" by (auto dest: abort_entries_member)
    from variant success abort_entry_shards[of old key]
    have "shards old key = Some (Shard_Snapshot_Status.Shard_success shard_gen)"
      by auto
    with old variant show "\<exists>old \<in> set (entries state). snapshot old = snapshot entry'
                                                       \<and> shards old key = Some (Shard_Snapshot_Status.Shard_success shard_gen)"
      by auto
  qed
  show ?thesis unfolding chain_facts_def
  proof (rule disjI2, intro conjI allI impI)
    fix key
    show "shard_chain_ok store key (repository_shard_generations state' key) (entries state')"
      using chain[rule_format, of key] entries copy by (simp add: shard_chain_ok_abort)
  next
    fix entry' key shard_gen
    assume member: "entry' \<in> set (entries state')"
      and success: "shards entry' key = Some (Shard_Snapshot_Status.Shard_success shard_gen)"
    from origin[OF member success] obtain old where old: "old \<in> set (entries state)"
      and "snapshot old = snapshot entry'" and "shards old key = Some (Shard_Snapshot_Status.Shard_success shard_gen)" by blast
    then show "\<exists>old \<in> set (entries state). snapshot old = snapshot entry'
                                           \<and> (\<exists>old_gen. shards old key = Some (Shard_Snapshot_Status.Shard_success old_gen))"
      by blast
  next
    fix entry' key shard_gen
    assume member: "entry' \<in> set (entries state')"
      and success: "shards entry' key = Some (Shard_Snapshot_Status.Shard_success shard_gen)"
    from origin[OF member success] obtain old where old: "old \<in> set (entries state)"
      and "shards old key = Some (Shard_Snapshot_Status.Shard_success shard_gen)" by blast
    then show "shard_held state key shard_gen" unfolding shard_held_def by blast
  next
    fix key
    show "shard_held state key (repository_shard_generations state' key)" using copy by (simp add: shard_held_def)
  qed
qed

lemma sip_step_chain:
  assumes step: "sip_step state event state'"
    and not_success: "\<forall>snapshot_id index shard generation. event \<noteq> Some (Receive_shard_result
                          (Shard_snapshot_result
                               snapshot_id
                               index
                               shard
                               (Shard_snapshot_success generation)))"
    and chain: "\<forall>key. shard_chain_ok
                          store
                          key
                          (repository_shard_generations state key)
                          (entries state)"
    and present: "\<forall>key shard_gen. shard_held state key shard_gen \<longrightarrow> generation_entries
                                                                       store
                                                                       key
                                                                       shard_gen \<noteq> None"
    and queued: "executing_queued state"
  shows "chain_facts store state state'"
proof -
  have unchanged: "entries state' = entries state \<Longrightarrow> repository_shard_generations state' = repository_shard_generations state
                   \<Longrightarrow> chain_facts store state state'"
    unfolding chain_facts_def using chain by (auto simp: shard_held_def intro: exI[of _ "_"])
  from step show ?thesis
  proof (cases rule: sip_step.cases)
    case (create_snapshot snapshot_id source keys)
    let ?new = "\<lparr>
      snapshot            = snapshot_id,
      shards              = \<lambda>key. if key \<in> keys then Some (initial_shard_status state key) else None,
      repository_state_id = safe_generation state,
      aborted             = False,
      clone_source             = source
    \<rparr>"
    have no_success: "\<And>key shard_gen. shards ?new key \<noteq> Some (Shard_Snapshot_Status.Shard_success shard_gen)"
      by (auto simp: initial_shard_status_def split: if_splits)
    have entries': "entries state' = entries state @ [?new]" using create_snapshot by simp
    have copy: "repository_shard_generations state' = repository_shard_generations state" using create_snapshot by simp
    have h_chain: "\<forall>key. shard_chain_ok
                             store
                             key
                             (repository_shard_generations state' key)
                             (entries state')"
    proof
      fix key
      have "shard_chain_ok
                store
                key
                (shard_chain_end key (repository_shard_generations state key) (entries state))
                [?new]"
        by (rule shard_chain_ok_no_success) (auto simp: initial_shard_status_not_success split: if_splits)
      then have "shard_chain_ok
                     store
                     key
                     (repository_shard_generations state key)
                     (entries state @ [?new])"
        using chain[rule_format, of key] by (subst shard_chain_ok_append) blast
      then show "shard_chain_ok store key (repository_shard_generations state' key) (entries state')"
        using entries' copy by simp
    qed
    have h_origin: "\<forall>entry key shard_gen. entry \<in> set (entries state')
             \<longrightarrow> shards entry key = Some (Shard_Snapshot_Status.Shard_success shard_gen)
             \<longrightarrow> (\<exists>old \<in> set (entries state). snapshot old = snapshot entry
                                            \<and> (\<exists>old_gen. shards old key = Some (Shard_Snapshot_Status.Shard_success old_gen)))
               \<and> shard_held state key shard_gen"
    proof (intro allI impI)
      fix entry key shard_gen
      assume member: "entry \<in> set (entries state')" and succ: "shards entry key = Some (Shard_Snapshot_Status.Shard_success shard_gen)"
      with entries' have old_entry: "entry \<in> set (entries state)"
        by (auto split: if_splits) (metis initial_shard_status_not_success)
      show "(\<exists>old \<in> set (entries state). snapshot old = snapshot entry
                                         \<and> (\<exists>old_gen. shards old key = Some (Shard_Snapshot_Status.Shard_success old_gen)))
            \<and> shard_held state key shard_gen"
        using old_entry succ unfolding shard_held_def by blast
    qed
    have h_held: "\<forall>key. shard_held state key (repository_shard_generations state' key)"
      using copy by (simp add: shard_held_def)
    show ?thesis unfolding chain_facts_def
      by (rule disjI2, rule conjI[OF h_chain conjI[OF h_origin h_held]])
  next
    case (update_shard_snapshot_status snapshot_id index shard generation before entry after previous)
    with not_success show ?thesis by simp
  next
    case (update_shard_snapshot_failed snapshot_id index shard before entry after previous)
    let ?failed = "entry\<lparr>shards := (shards entry)((index, shard) \<mapsto> Shard_failed)\<rparr>"
    have entries_eq: "entries state = before @ entry # after"
      and init: "shards entry (index, shard) = Some (Shard_Snapshot_Status.Shard_init previous)"
      and entries': "entries state' = before @ ?failed # hand_over_shard
                                                             (index, shard)
                                                             previous
                                                             after"
      and copy: "repository_shard_generations state' = repository_shard_generations state"
      using update_shard_snapshot_failed by simp_all
    have h_chain: "\<forall>key. shard_chain_ok
                             store
                             key
                             (repository_shard_generations state' key)
                             (entries state')"
    proof
      fix key
      from chain[rule_format, of key] entries_eq have "shard_chain_ok
                                                           store
                                                           key
                                                           (repository_shard_generations state key)
                                                           (before @ entry # after)"
        by simp
      then show "shard_chain_ok store key (repository_shard_generations state' key) (entries state')"
        using shard_chain_ok_failed[OF init, of store key "repository_shard_generations state key" before after]
        by (simp add: entries' copy)
    qed
    have h_origin: "\<forall>entry' key shard_gen. entry' \<in> set (entries state')
             \<longrightarrow> shards entry' key = Some (Shard_Snapshot_Status.Shard_success shard_gen)
             \<longrightarrow> (\<exists>old \<in> set (entries state). snapshot old = snapshot entry'
                                            \<and> (\<exists>old_gen. shards old key = Some (Shard_Snapshot_Status.Shard_success old_gen)))
               \<and> shard_held state key shard_gen"
    proof (intro allI impI)
      fix entry' key shard_gen
      assume member: "entry' \<in> set (entries state')"
        and succ: "shards entry' key = Some (Shard_Snapshot_Status.Shard_success shard_gen)"
      from member entries' have "entry' \<in> set before
                                 \<or> entry' = ?failed
                                 \<or> entry' \<in> set (hand_over_shard (index, shard) previous after)"
        by (simp add: entries') blast
      then obtain old where old: "old \<in> set (entries state)" "snapshot old = snapshot entry'"
        "shards old key = Some (Shard_Snapshot_Status.Shard_success shard_gen)"
      proof (elim disjE)
        assume "entry' \<in> set before"
        with succ entries_eq that show ?thesis by auto
      next
        assume "entry' = ?failed"
        with succ entries_eq init that show ?thesis by (auto split: if_splits)
      next
        assume "entry' \<in> set (hand_over_shard (index, shard) previous after)"
        from hand_over_shard_origin[OF this succ] entries_eq that
        show ?thesis by auto
      qed
      then show "(\<exists>old \<in> set (entries state). snapshot old = snapshot entry'
                                              \<and> (\<exists>old_gen. shards old key = Some (Shard_Snapshot_Status.Shard_success old_gen)))
                 \<and> shard_held state key shard_gen"
        unfolding shard_held_def by blast
    qed
    have h_held: "\<forall>key. shard_held state key (repository_shard_generations state' key)"
      using copy by (simp add: shard_held_def)
    show ?thesis unfolding chain_facts_def
      by (rule disjI2, rule conjI[OF h_chain conjI[OF h_origin h_held]])
  next
    case (mark_shard_missing before entry after index shard)
    let ?failed = "entry\<lparr>shards := (shards entry)((index, shard) \<mapsto> Shard_missing)\<rparr>"
    have entries_eq: "entries state = before @ entry # after"
      and init: "shards entry (index, shard) = Some Shard_Snapshot_Status.Shard_queued"
      and entries': "entries state' = before @ ?failed # after"
      and copy: "repository_shard_generations state' = repository_shard_generations state"
      using mark_shard_missing by simp_all
    have h_chain: "\<forall>key. shard_chain_ok
                             store
                             key
                             (repository_shard_generations state' key)
                             (entries state')"
    proof
      fix key
      from chain[rule_format, of key] entries_eq have "shard_chain_ok
                                                           store
                                                           key
                                                           (repository_shard_generations state key)
                                                           (before @ entry # after)"
        by simp
      then show "shard_chain_ok store key (repository_shard_generations state' key) (entries state')"
        using shard_chain_ok_missing[OF init, of store key "repository_shard_generations state key" before after]
        by (simp add: entries' copy)
    qed
    have h_origin: "\<forall>entry' key shard_gen. entry' \<in> set (entries state')
             \<longrightarrow> shards entry' key = Some (Shard_Snapshot_Status.Shard_success shard_gen)
             \<longrightarrow> (\<exists>old \<in> set (entries state). snapshot old = snapshot entry'
                                            \<and> (\<exists>old_gen. shards old key = Some (Shard_Snapshot_Status.Shard_success old_gen)))
               \<and> shard_held state key shard_gen"
    proof (intro allI impI)
      fix entry' key shard_gen
      assume member: "entry' \<in> set (entries state')"
        and succ: "shards entry' key = Some (Shard_Snapshot_Status.Shard_success shard_gen)"
      from member entries' have "entry' \<in> set before
                                 \<or> entry' = ?failed
                                 \<or> entry' \<in> set (after)"
        by (simp add: entries') blast
      then obtain old where old: "old \<in> set (entries state)" "snapshot old = snapshot entry'"
        "shards old key = Some (Shard_Snapshot_Status.Shard_success shard_gen)"
      proof (elim disjE)
        assume "entry' \<in> set before"
        with succ entries_eq that show ?thesis by auto
      next
        assume "entry' = ?failed"
        with succ entries_eq init that show ?thesis by (auto split: if_splits)
      next
        assume "entry' \<in> set (after)"
        with succ entries_eq that show ?thesis by auto
      qed
      then show "(\<exists>old \<in> set (entries state). snapshot old = snapshot entry'
                                              \<and> (\<exists>old_gen. shards old key = Some (Shard_Snapshot_Status.Shard_success old_gen)))
                 \<and> shard_held state key shard_gen"
        unfolding shard_held_def by blast
    qed
    have h_held: "\<forall>key. shard_held state key (repository_shard_generations state' key)"
      using copy by (simp add: shard_held_def)
    show ?thesis unfolding chain_facts_def
      by (rule disjI2, rule conjI[OF h_chain conjI[OF h_origin h_held]])
  next
    case (delete_snapshots_add_to_waiting targets before deletion after)
    show ?thesis by (rule chain_facts_abort[OF _ _ chain]) (use delete_snapshots_add_to_waiting in \<open>simp_all\<close>)
  next
    case (delete_snapshots_new_entry targets)
    show ?thesis by (rule chain_facts_abort[OF _ _ chain]) (use delete_snapshots_new_entry in \<open>simp_all\<close>)
  next
    case (delete_snapshots_aborted_only targets)
    show ?thesis by (rule chain_facts_abort[OF _ _ chain]) (use delete_snapshots_aborted_only in \<open>simp_all\<close>)
  next
    case (delete_snapshots_covered targets)
    then show ?thesis by (intro unchanged) simp_all
  next
    case (begin_delete_snapshots deletion)
    then show ?thesis by (intro unchanged) simp_all
  next
    case (begin_finalize_snapshot before entry after)
    then show ?thesis by (intro unchanged) simp_all
  next
    case end_repository_data_write_task
    then show ?thesis by (intro unchanged) simp_all
  next
    case (finalize_snapshot_done snapshot_id generation before entry after)
    have entries_eq: "entries state = before @ entry # after" and completed: "completed entry"
      using finalize_snapshot_done by simp_all
    have entries': "entries state' = rebase_entries
                                         (safe_generation state)
                                         generation
                                         (map (rewrite_generations entry) before @ after)"
      using finalize_snapshot_done by (simp add: finalize_snapshot_state_def Let_def)
    have copy: "\<And>key. repository_shard_generations state' key
                  = (case shards entry key of
                       Some (Shard_Snapshot_Status.Shard_success shard_gen) \<Rightarrow> shard_gen
                     | _ \<Rightarrow> repository_shard_generations state key)"
      using finalize_snapshot_done by (simp add: finalize_snapshot_state_def Let_def)
    have origin: "\<And>shard_entry key shard_gen. shard_entry \<in> set (map (rewrite_generations entry) before @ after)
                    \<Longrightarrow> shards shard_entry key = Some (Shard_Snapshot_Status.Shard_success shard_gen)
                    \<Longrightarrow> (\<exists>old \<in> set (entries state). snapshot old = snapshot shard_entry
                                                   \<and> (\<exists>old_gen. shards old key = Some (Shard_Snapshot_Status.Shard_success old_gen)))
                      \<and> shard_held state key shard_gen"
    proof -
      fix shard_entry key shard_gen
      assume member: "shard_entry \<in> set (map (rewrite_generations entry) before @ after)"
        and success: "shards shard_entry key = Some (Shard_Snapshot_Status.Shard_success shard_gen)"
      from member consider (rewritten) old where "old \<in> set before" "shard_entry = rewrite_generations entry old"
        | (later) "shard_entry \<in> set after" by auto
      then show "(\<exists>old \<in> set (entries state). snapshot old = snapshot shard_entry
                                              \<and> (\<exists>old_gen. shards old key = Some (Shard_Snapshot_Status.Shard_success old_gen)))
                 \<and> shard_held state key shard_gen"
      proof cases
        case rewritten
        with success obtain old_status where old_status: "shards old key = Some old_status"
          and "rewrite_status entry key old_status = Shard_Snapshot_Status.Shard_success shard_gen"
          by (auto simp: shards_rewrite_generations)
        then have old_success: "\<exists>old_gen. old_status = Shard_Snapshot_Status.Shard_success old_gen"
          by (cases old_status) (auto simp: rewrite_status_def split: option.splits Shard_Snapshot_Status.shard_snapshot_status.splits)
        then obtain old_gen where "old_status = Shard_Snapshot_Status.Shard_success old_gen" by blast
        have new_gen: "shard_gen = old_gen
                       \<or> shards entry key = Some (Shard_Snapshot_Status.Shard_success shard_gen)"
          using \<open>rewrite_status entry key old_status = _\<close> \<open>old_status = _\<close>
          by (auto simp: rewrite_status_def split: option.splits Shard_Snapshot_Status.shard_snapshot_status.splits)
        from rewritten entries_eq have "old \<in> set (entries state)" "entry \<in> set (entries state)" by auto
        with new_gen old_status \<open>old_status = _\<close> rewritten
        show ?thesis
          by (auto simp: shard_held_def rewrite_generations_def)
      next
        case later
        with entries_eq success show ?thesis by (auto simp: shard_held_def)
      qed
    qed
    have h_chain: "\<forall>key. shard_chain_ok
                             store
                             key
                             (repository_shard_generations state' key)
                             (entries state')"
    proof
      fix key
      have ok: "shard_chain_ok
                    store
                    key
                    (repository_shard_generations state key)
                    (before @ entry # after)"
        using chain[rule_format, of key] entries_eq by simp
      have gens: "gens_present
                      store
                      key
                      (repository_shard_generations state key)
                      (before @ entry # after)"
        unfolding gens_present_def
      proof (intro conjI ballI allI impI)
        have "shard_held state key (repository_shard_generations state key)" by (simp add: shard_held_def)
        from present[rule_format, OF this] show "generation_entries
                                                     store
                                                     key
                                                     (repository_shard_generations state key) \<noteq> None" .
      next
        fix shard_entry shard_gen
        assume member: "shard_entry \<in> set (before @ entry # after)"
          and success: "shards shard_entry key = Some (Shard_Snapshot_Status.Shard_success shard_gen)"
        from member entries_eq have in_state: "shard_entry \<in> set (entries state)" by simp
        have "shard_held state key shard_gen"
          unfolding shard_held_def using in_state success by (intro disjI2 bexI[of _ shard_entry]) simp_all
        from present[rule_format, OF this] show "generation_entries store key shard_gen \<noteq> None" .
      qed
      from shard_chain_ok_finalize[OF ok gens completed]
      show "shard_chain_ok store key (repository_shard_generations state' key) (entries state')"
        using entries' copy by (simp add: shard_chain_ok_rebase)
    qed
    have h_origin: "\<forall>shard_entry key shard_gen. shard_entry \<in> set (entries state')
             \<longrightarrow> shards shard_entry key = Some (Shard_Snapshot_Status.Shard_success shard_gen)
             \<longrightarrow> (\<exists>old \<in> set (entries state). snapshot old = snapshot shard_entry
                                            \<and> (\<exists>old_gen. shards old key = Some (Shard_Snapshot_Status.Shard_success old_gen)))
               \<and> shard_held state key shard_gen"
    proof (intro allI impI)
      fix shard_entry key shard_gen
      assume member: "shard_entry \<in> set (entries state')"
        and succ: "shards shard_entry key = Some (Shard_Snapshot_Status.Shard_success shard_gen)"
      from member entries' obtain source where source: "source \<in> set (map (rewrite_generations entry) before @ after)"
        and "shard_entry = source \<or> shard_entry = source\<lparr>repository_state_id := generation\<rparr>"
        by (auto simp: rebase_entries_def split: if_splits)
      then have "snapshot shard_entry = snapshot source" "shards shard_entry key = shards source key"
        by auto
      with source succ origin[of source key shard_gen]
      show
        "(\<exists>old \<in> set (entries state). snapshot old = snapshot shard_entry
                                      \<and> (\<exists>old_gen. shards old key = Some (Shard_Snapshot_Status.Shard_success old_gen)))
         \<and> shard_held state key shard_gen" by simp
    qed
    have h_held: "\<forall>key. shard_held state key (repository_shard_generations state' key)"
    proof
      fix key
      show "shard_held state key (repository_shard_generations state' key)"
        using copy entries_eq by (auto simp: shard_held_def split: option.splits Shard_Snapshot_Status.shard_snapshot_status.splits)
    qed
    show ?thesis unfolding chain_facts_def
      by (rule disjI2, rule conjI[OF h_chain conjI[OF h_origin h_held]])
    next
    case (finalize_snapshot_failed snapshot_id expected before entry after)
    have entries_eq: "entries state = before @ entry # after" and completed: "completed entry"
      using finalize_snapshot_failed by simp_all
    have entries': "entries state' = rebase_entries
                                         (safe_generation state)
                                         (safe_generation state)
                                         (map (rewrite_generations entry) before @ after)"
      using finalize_snapshot_failed by (simp add: finalize_snapshot_state_def Let_def)
    have copy: "\<And>key. repository_shard_generations state' key
                  = (case shards entry key of
                       Some (Shard_Snapshot_Status.Shard_success shard_gen) \<Rightarrow> shard_gen
                     | _ \<Rightarrow> repository_shard_generations state key)"
      using finalize_snapshot_failed by (simp add: finalize_snapshot_state_def Let_def)
    have origin: "\<And>shard_entry key shard_gen. shard_entry \<in> set (map (rewrite_generations entry) before @ after)
                    \<Longrightarrow> shards shard_entry key = Some (Shard_Snapshot_Status.Shard_success shard_gen)
                    \<Longrightarrow> (\<exists>old \<in> set (entries state). snapshot old = snapshot shard_entry
                                                   \<and> (\<exists>old_gen. shards old key = Some (Shard_Snapshot_Status.Shard_success old_gen)))
                      \<and> shard_held state key shard_gen"
    proof -
      fix shard_entry key shard_gen
      assume member: "shard_entry \<in> set (map (rewrite_generations entry) before @ after)"
        and success: "shards shard_entry key = Some (Shard_Snapshot_Status.Shard_success shard_gen)"
      from member consider (rewritten) old where "old \<in> set before" "shard_entry = rewrite_generations entry old"
        | (later) "shard_entry \<in> set after" by auto
      then show "(\<exists>old \<in> set (entries state). snapshot old = snapshot shard_entry
                                              \<and> (\<exists>old_gen. shards old key = Some (Shard_Snapshot_Status.Shard_success old_gen)))
                 \<and> shard_held state key shard_gen"
      proof cases
        case rewritten
        with success obtain old_status where old_status: "shards old key = Some old_status"
          and "rewrite_status entry key old_status = Shard_Snapshot_Status.Shard_success shard_gen"
          by (auto simp: shards_rewrite_generations)
        then have old_success: "\<exists>old_gen. old_status = Shard_Snapshot_Status.Shard_success old_gen"
          by (cases old_status) (auto simp: rewrite_status_def split: option.splits Shard_Snapshot_Status.shard_snapshot_status.splits)
        then obtain old_gen where "old_status = Shard_Snapshot_Status.Shard_success old_gen" by blast
        have new_gen: "shard_gen = old_gen
                       \<or> shards entry key = Some (Shard_Snapshot_Status.Shard_success shard_gen)"
          using \<open>rewrite_status entry key old_status = _\<close> \<open>old_status = _\<close>
          by (auto simp: rewrite_status_def split: option.splits Shard_Snapshot_Status.shard_snapshot_status.splits)
        from rewritten entries_eq have "old \<in> set (entries state)" "entry \<in> set (entries state)" by auto
        with new_gen old_status \<open>old_status = _\<close> rewritten
        show ?thesis
          by (auto simp: shard_held_def rewrite_generations_def)
      next
        case later
        with entries_eq success show ?thesis by (auto simp: shard_held_def)
      qed
    qed
    have h_chain: "\<forall>key. shard_chain_ok
                             store
                             key
                             (repository_shard_generations state' key)
                             (entries state')"
    proof
      fix key
      have ok: "shard_chain_ok
                    store
                    key
                    (repository_shard_generations state key)
                    (before @ entry # after)"
        using chain[rule_format, of key] entries_eq by simp
      have gens: "gens_present
                      store
                      key
                      (repository_shard_generations state key)
                      (before @ entry # after)"
        unfolding gens_present_def
      proof (intro conjI ballI allI impI)
        have "shard_held state key (repository_shard_generations state key)" by (simp add: shard_held_def)
        from present[rule_format, OF this] show "generation_entries
                                                     store
                                                     key
                                                     (repository_shard_generations state key) \<noteq> None" .
      next
        fix shard_entry shard_gen
        assume member: "shard_entry \<in> set (before @ entry # after)"
          and success: "shards shard_entry key = Some (Shard_Snapshot_Status.Shard_success shard_gen)"
        from member entries_eq have in_state: "shard_entry \<in> set (entries state)" by simp
        have "shard_held state key shard_gen"
          unfolding shard_held_def using in_state success by (intro disjI2 bexI[of _ shard_entry]) simp_all
        from present[rule_format, OF this] show "generation_entries store key shard_gen \<noteq> None" .
      qed
      from shard_chain_ok_finalize[OF ok gens completed]
      show "shard_chain_ok store key (repository_shard_generations state' key) (entries state')"
        using entries' copy by (simp add: shard_chain_ok_rebase)
    qed
    have h_origin: "\<forall>shard_entry key shard_gen. shard_entry \<in> set (entries state')
             \<longrightarrow> shards shard_entry key = Some (Shard_Snapshot_Status.Shard_success shard_gen)
             \<longrightarrow> (\<exists>old \<in> set (entries state). snapshot old = snapshot shard_entry
                                            \<and> (\<exists>old_gen. shards old key = Some (Shard_Snapshot_Status.Shard_success old_gen)))
               \<and> shard_held state key shard_gen"
    proof (intro allI impI)
      fix shard_entry key shard_gen
      assume member: "shard_entry \<in> set (entries state')"
        and succ: "shards shard_entry key = Some (Shard_Snapshot_Status.Shard_success shard_gen)"
      from member entries' obtain source where source: "source \<in> set (map (rewrite_generations entry) before @ after)"
        and "shard_entry = source
             \<or> shard_entry = source\<lparr>repository_state_id := (safe_generation state)\<rparr>"
        by (auto simp: rebase_entries_def split: if_splits)
      then have "snapshot shard_entry = snapshot source" "shards shard_entry key = shards source key"
        by auto
      with source succ origin[of source key shard_gen]
      show
        "(\<exists>old \<in> set (entries state). snapshot old = snapshot shard_entry
                                      \<and> (\<exists>old_gen. shards old key = Some (Shard_Snapshot_Status.Shard_success old_gen)))
         \<and> shard_held state key shard_gen" by simp
    qed
    have h_held: "\<forall>key. shard_held state key (repository_shard_generations state' key)"
    proof
      fix key
      show "shard_held state key (repository_shard_generations state' key)"
        using copy entries_eq by (auto simp: shard_held_def split: option.splits Shard_Snapshot_Status.shard_snapshot_status.splits)
    qed
    show ?thesis unfolding chain_facts_def
      by (rule disjI2, rule conjI[OF h_chain conjI[OF h_origin h_held]])
  next
    case (publish_delete_snapshots generation new_shard_generations)
    from publish_delete_snapshots queued have "\<forall>entry \<in> set (entries state). \<forall>key status. shards entry key = Some status \<longrightarrow> status = Shard_queued"
      by (simp add: executing_queued_def)
    with publish_delete_snapshots show ?thesis
      unfolding chain_facts_def
      by (intro disjI1) (fastforce simp: publish_delete_state_def Let_def rebase_entries_def)
  next
    case (finish_delete_snapshots generation before deletion after)
    from finish_delete_snapshots have "executing_deletion (deletions state)" unfolding executing_deletion_def by auto
    with queued have all_queued: "\<forall>entry \<in> set (entries state). \<forall>key status. shards entry key = Some status \<longrightarrow> status = Shard_queued"
      by (simp add: executing_queued_def)
    have "\<forall>entry \<in> set (start_queued_shards
                            (inflight_generation (repository_shard_generations state) (entries state))
                            {}
                            (entries state)).
            \<forall>key shard_gen. shards entry key \<noteq> Some (Shard_Snapshot_Status.Shard_success shard_gen)"
      by (rule start_queued_shards_no_success) (use all_queued in fastforce)
    with finish_delete_snapshots show ?thesis
      unfolding chain_facts_def by (intro disjI1) (simp add: finish_delete_state_def fail_delete_state_def Let_def)
    next
    case (finish_delete_failed expected before deletion after)
    from finish_delete_failed have "executing_deletion (deletions state)" unfolding executing_deletion_def by auto
    with queued have all_queued: "\<forall>entry \<in> set (entries state). \<forall>key status. shards entry key = Some status \<longrightarrow> status = Shard_queued"
      by (simp add: executing_queued_def)
    have "\<forall>entry \<in> set (start_queued_shards
                            (inflight_generation (repository_shard_generations state) (entries state))
                            {}
                            (entries state)).
            \<forall>key shard_gen. shards entry key \<noteq> Some (Shard_Snapshot_Status.Shard_success shard_gen)"
      by (rule start_queued_shards_no_success) (use all_queued in fastforce)
    with finish_delete_failed show ?thesis
      unfolding chain_facts_def by (intro disjI1) (simp add: fail_delete_state_def Let_def)
  next
    case (resolve_safe_generation generation)
    have repo: "repository_shard_generations state' = repository_shard_generations state"
      and ents: "entries state' = rebase_entries (safe_generation state) generation (entries state)"
      using resolve_safe_generation by simp_all
    show ?thesis unfolding chain_facts_def
    proof (rule disjI2, intro conjI)
      show "\<forall>key. shard_chain_ok
                      store
                      key
                      (repository_shard_generations state' key)
                      (entries state')"
        using chain repo ents by (simp add: shard_chain_ok_rebase)
    next
      show "\<forall>entry key shard_gen. entry \<in> set (entries state')
              \<longrightarrow> shards entry key = Some (Shard_Snapshot_Status.Shard_success shard_gen)
              \<longrightarrow> (\<exists>old \<in> set (entries state). snapshot old = snapshot entry
                                             \<and> (\<exists>old_gen. shards old key = Some (Shard_Snapshot_Status.Shard_success old_gen)))
                \<and> shard_held state key shard_gen"
      proof (intro allI impI)
        fix entry key shard_gen
        assume mem: "entry \<in> set (entries state')"
          and success: "shards entry key = Some (Shard_Snapshot_Status.Shard_success shard_gen)"
        from mem ents have "entry \<in> set (rebase_entries
                                             (safe_generation state)
                                             generation
                                             (entries state))" by simp
        from rebase_entries_origin[OF this] obtain old where
          old: "old \<in> set (entries state)" "snapshot old = snapshot entry" "shards old = shards entry" by blast
        from old(3) success have old_success: "shards old key = Some (Shard_Snapshot_Status.Shard_success shard_gen)"
          by simp
        with old show "(\<exists>old \<in> set (entries state). snapshot old = snapshot entry
                                                    \<and> (\<exists>old_gen. shards old key = Some (Shard_Snapshot_Status.Shard_success old_gen)))
                       \<and> shard_held state key shard_gen"
          unfolding shard_held_def by blast
      qed
    next
      show "\<forall>key. shard_held state key (repository_shard_generations state' key)"
        by (simp add: repo shard_held_def)
    qed
  next
    case start_repository_cleanup
    then show ?thesis by (intro unchanged) simp_all
  next
    case (finish_repository_cleanup generation expected)
    then show ?thesis by (intro unchanged) simp_all
  next
    case (start_restore snapshot_id)
    then show ?thesis by (intro unchanged) simp_all
  next
    case (finish_restore snapshot_id)
    then show ?thesis by (intro unchanged) simp_all
  qed
qed

end
