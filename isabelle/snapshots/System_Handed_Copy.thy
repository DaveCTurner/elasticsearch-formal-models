theory System_Handed_Copy
  imports System_Shard_History
begin

section \<open>The copy that a failed finalize handed over (the step of link_handed_copy)\<close>

text \<open>
  After a failed finalize the master's copy of a shard's generation may differ from the generation of
  the repository data at the safe generation. The step of @{const link_handed_copy} says that the
  copy then extends the data's generation and that no entry names the data's generation.
\<close>

lemma extends_transfer:
  assumes "generation_extends store key earlier later"
    and "generation_stays store store' key earlier" and "generation_stays store store' key later"
  shows "generation_extends store' key earlier later"
  using assms unfolding generation_extends_def generation_stays_def by blast

text \<open>
  A generation that no entry named and that was used before a step is not named after it, unless the
  step reports it as the copy: the master's events only move generations that were already held,
  except the report of a shard snapshot (whose generation is not yet used) and of a delete (which sets
  the copy).
\<close>

text \<open>
  A generation that no entry held and that is not the master's copy before a restart is not the copy
  after it (the copy after the restart is the copy before or a success of an entry).
\<close>

lemma restart_not_held:
  assumes "restarted sys sys'" and "\<not> shard_held (system_sip sys) key shard_gen"
  shows "\<not> shard_held (system_sip sys') key shard_gen"
proof
  assume held: "shard_held (system_sip sys') key shard_gen"
  note eff = restarted_effects[OF assms(1)]
  from held eff(4,5) have copy': "restart_copy (system_sip sys) key = shard_gen"
    by (simp add: shard_held_def)
  have "restart_copy (system_sip sys) key = repository_shard_generations (system_sip sys) key
        \<or> (\<exists>generation. Shard_Snapshot_Status.Shard_success generation \<in> set (chain key (entries (system_sip sys)))
                        \<and> restart_copy (system_sip sys) key = generation)"
    using latest_generation_cases[of "repository_shard_generations (system_sip sys) key"
        "chain key (entries (system_sip sys))"]
    by (simp add: restart_copy_def inflight_generation_def)
  then show False
  proof (elim disjE exE conjE)
    assume "restart_copy (system_sip sys) key = repository_shard_generations (system_sip sys) key"
    with copy' assms(2) show False by (simp add: shard_held_def)
  next
    fix generation
    assume "Shard_Snapshot_Status.Shard_success generation \<in> set (chain key (entries (system_sip sys)))"
      and "restart_copy (system_sip sys) key = generation"
    with copy' have "Shard_Snapshot_Status.Shard_success shard_gen \<in> set (chain key (entries (system_sip sys)))"
      by simp
    from chain_success_member[OF this] assms(2) show False by (auto simp: shard_held_def)
  qed
qed

lemma unheld_step_general:
  assumes guarantee: "system_guarantee sys" and step: "system_step participants sys sys'"
    and unheld: "\<not> shard_held (system_sip sys) key shard_gen"
    and unrecorded: "\<forall>uuid. shard_gen = Shard_generation uuid \<longrightarrow> uuid \<notin> record_news (system_shard sys)"
    and differs: "repository_shard_generations (system_sip sys') key \<noteq> shard_gen
                  \<or> (\<forall>run rewrite_map new_data published removals.
                        system_delete sys' \<noteq> Some (Report_deleted
                                                       run
                                                       rewrite_map
                                                       new_data
                                                       published
                                                       removals))"
  shows "\<not> shard_held (system_sip sys') key shard_gen"
proof (cases "restarted sys sys'")
  case True
  from restart_not_held[OF True unheld] show ?thesis .
next
  case False
  then have not_restart: "\<not> restarted sys sys'" by simp
  show ?thesis
  proof (cases "same_except_slot (system_sip sys) (system_sip sys')")
  case True
  with unheld show ?thesis by (simp add: shard_held_def same_except_slot_def)
next
  case False
  from system_step_sip_generations[OF step False not_restart]
  obtain event where
    sstep: "sip_step (system_sip sys) event (system_sip sys')"
    and reported: "\<forall>snapshot_id index shard generation.
          event = Some (Receive_shard_result
                          (Shard_snapshot_result
                               snapshot_id
                               index
                               shard
                               (Shard_snapshot_success generation)))
          \<longrightarrow> (\<exists>uuid history. generation = Shard_generation uuid
                            \<and> system_shard sys (index, shard) = Some (Report_result
                                                                          snapshot_id
                                                                          index
                                                                          shard
                                                                          uuid
                                                                          history))"
    and left: "\<forall>generation new_shard_generations.
          event = Some (Receive_delete_published generation new_shard_generations)
          \<longrightarrow> (\<exists>run rewrite_map new_data published removals.
                 system_delete sys' = Some (Report_deleted
                                                run
                                                rewrite_map
                                                new_data
                                                published
                                                removals))"
    by blast
  show ?thesis
  proof
    assume held': "shard_held (system_sip sys') key shard_gen"
    from sip_step_held[OF sstep held'] show False
    proof (elim disjE exE conjE)
      assume "shard_held (system_sip sys) key shard_gen"
      with unheld show False by simp
    next
      fix snapshot_id index shard
      assume event: "event = Some (Receive_shard_result
                                     (Shard_snapshot_result
                                          snapshot_id
                                          index
                                          shard
                                          (Shard_snapshot_success shard_gen)))"
        and key: "key = (index, shard)"
      from reported event obtain uuid history where gen: "shard_gen = Shard_generation uuid"
        and reporting: "system_shard sys (index, shard) = Some (Report_result
                                                                    snapshot_id
                                                                    index
                                                                    shard
                                                                    uuid
                                                                    history)"
        by blast
      then have "uuid \<in> news_of (system_shard sys (index, shard))" by (simp add: news_of_def)
      then have "uuid \<in> record_news (system_shard sys)" unfolding record_news_def by blast
      with unrecorded gen show False by simp
    next
      fix generation news
      assume event: "event = Some (Receive_delete_published generation news)"
        and news_key: "news key = shard_gen"
      from sip_step_delete_published_copy[OF sstep[unfolded event]]
      have copy_eq: "repository_shard_generations (system_sip sys') = news"
        by simp
      from differs show False
      proof
        assume "repository_shard_generations (system_sip sys') key \<noteq> shard_gen"
        with news_key copy_eq show False by simp
      next
        assume "\<forall>run rewrite_map new_data published removals.
                   system_delete sys' \<noteq> Some (Report_deleted
                                                  run
                                                  rewrite_map
                                                  new_data
                                                  published
                                                  removals)"
        with left event show False by blast
      qed
    qed
  qed
  qed
qed

lemma unheld_step:
  assumes guarantee: "system_guarantee sys" and step: "system_step participants sys sys'"
    and unheld: "\<not> shard_held (system_sip sys) key shard_gen"
    and used: "shard_gen \<in> used_generations sys"
    and differs: "repository_shard_generations (system_sip sys') key \<noteq> shard_gen"
  shows "\<not> shard_held (system_sip sys') key shard_gen"
proof (rule unheld_step_general[OF guarantee step unheld _ disjI1[OF differs]])
  from used show "\<forall>uuid. shard_gen = Shard_generation uuid \<longrightarrow> uuid \<notin> record_news (system_shard sys)"
    by (auto simp: used_generations_def)
qed

lemma unheld_generation_step:
  assumes guarantee: "system_guarantee sys" and step: "system_step participants sys sys'"
    and unheld: "unheld_generation (system_sip sys) key shard_gen"
    and used: "shard_gen = New_shard_generation \<or> shard_gen \<in> used_generations sys"
    and differs: "repository_shard_generations (system_sip sys') key \<noteq> shard_gen"
  shows "unheld_generation (system_sip sys') key shard_gen"
proof (cases "shard_gen = New_shard_generation")
  case True
  then show ?thesis by (simp add: unheld_generation_def)
next
  case False
  with unheld used have "\<not> shard_held (system_sip sys) key shard_gen" "shard_gen \<in> used_generations sys"
    by (simp_all add: unheld_generation_def)
  from unheld_step[OF guarantee step this differs] False
  show ?thesis by (simp add: unheld_generation_def)
qed

text \<open>
  A shard snapshot that finished (an entry's success) extends the generation the master's copy held,
  and both generations are in the store.
\<close>

lemma chain_entry_extends:
  assumes chain: "link_shard_chain sys" and held_ok: "link_held_ok sys"
    and member: "entry \<in> set (entries (system_sip sys))"
    and success: "shards entry key = Some (Shard_Snapshot_Status.Shard_success shard_gen)"
  shows "generation_extends
             (system_store (system_common sys))
             key
             (repository_shard_generations (system_sip sys) key)
             shard_gen
         \<and> generation_entries
               (system_store (system_common sys))
               key
               (repository_shard_generations (system_sip sys) key) \<noteq> None"
proof -
  let ?store = "system_store (system_common sys)"
  from member obtain before after where entries: "entries (system_sip sys) = before @ entry # after"
    by (auto simp: in_set_conv_decomp)
  have ok: "shard_chain_ok ?store key (repository_shard_generations (system_sip sys) key) (before @ entry # after)"
    using chain[unfolded link_shard_chain_def, rule_format, of key] entries by simp
  have gens: "gens_present ?store key (repository_shard_generations (system_sip sys) key) (before @ entry # after)"
    unfolding gens_present_def
  proof (intro conjI ballI allI impI)
    have "shard_held (system_sip sys) key (repository_shard_generations (system_sip sys) key)"
      by (simp add: shard_held_def)
    from shard_held_present[OF held_ok this]
    show "generation_entries ?store key (repository_shard_generations (system_sip sys) key) \<noteq> None" .
  next
    fix shard_entry other_gen
    assume in_list: "shard_entry \<in> set (before @ entry # after)"
      and other: "shards shard_entry key = Some (Shard_Snapshot_Status.Shard_success other_gen)"
    from in_list entries have "shard_entry \<in> set (entries (system_sip sys))" by simp
    then have "shard_held (system_sip sys) key other_gen"
      unfolding shard_held_def using other by (intro disjI2 bexI[of _ shard_entry]) simp_all
    from shard_held_present[OF held_ok this] show "generation_entries ?store key other_gen \<noteq> None" .
  qed
  from ok have ok_before: "shard_chain_ok ?store key (repository_shard_generations (system_sip sys) key) before"
    and ok_rest: "shard_chain_ok ?store key
                     (shard_chain_end key (repository_shard_generations (system_sip sys) key) before) (entry # after)"
    by (simp_all add: shard_chain_ok_append)
  from ok_rest success have extends_last: "generation_extends ?store key
          (shard_chain_end key (repository_shard_generations (system_sip sys) key) before) shard_gen"
    by simp
  from gens have gens_before: "gens_present ?store key (repository_shard_generations (system_sip sys) key) before"
    using gens_present_append by blast
  from shard_chain_ok_extends_end[OF ok_before gens_before]
  have extends_before: "generation_extends ?store key (repository_shard_generations (system_sip sys) key)
                          (shard_chain_end
                               key
                               (repository_shard_generations (system_sip sys) key)
                               before)" .
  from shard_chain_end_present[OF gens_before]
  have "generation_entries ?store key
          (shard_chain_end key (repository_shard_generations (system_sip sys) key) before) \<noteq> None" .
  from generation_extends_trans[OF extends_before extends_last this]
  have extends: "generation_extends ?store key (repository_shard_generations (system_sip sys) key) shard_gen" .
  from gens have copy_present: "generation_entries ?store key (repository_shard_generations (system_sip sys) key) \<noteq> None"
    unfolding gens_present_def by blast
  from extends copy_present show ?thesis by blast
qed

lemma shard_chain_end_snoc:
  "shard_chain_end key current (entry_list @ [last_entry])
   = (case shards last_entry key of
        Some (Shard_Snapshot_Status.Shard_success shard_gen) \<Rightarrow> shard_gen
      | _ \<Rightarrow> shard_chain_end key current entry_list)"
  by (induction entry_list arbitrary: current) (auto split: option.splits Shard_Snapshot_Status.shard_snapshot_status.splits)

text \<open>
  A success of an entry before another one's success of the same shard is extended by it, and is in the store.
\<close>

lemma chain_earlier_extends:
  assumes chain: "link_shard_chain sys" and held_ok: "link_held_ok sys"
    and split: "entries (system_sip sys) = before @ finished # after"
    and earlier: "earlier_entry \<in> set before"
    and success: "shards earlier_entry key = Some (Shard_Snapshot_Status.Shard_success shard_gen)"
    and finished: "shards finished key = Some (Shard_Snapshot_Status.Shard_success new_gen)"
  shows "generation_extends (system_store (system_common sys)) key shard_gen new_gen
         \<and> generation_entries (system_store (system_common sys)) key shard_gen \<noteq> None"
proof -
  let ?store = "system_store (system_common sys)"
  from earlier obtain before_earlier before_later where
    before: "before = before_earlier @ earlier_entry # before_later" by (auto simp: in_set_conv_decomp)
  have ok: "shard_chain_ok ?store key (repository_shard_generations (system_sip sys) key)
              ((before_earlier @ [earlier_entry]) @ before_later @ finished # after)"
    using chain[unfolded link_shard_chain_def, rule_format, of key] split before by simp
  have end_earlier: "shard_chain_end
                         key
                         (repository_shard_generations (system_sip sys) key)
                         (before_earlier @ [earlier_entry])
                     =
                      shard_gen"
    using success by (simp add: shard_chain_end_snoc)
  from ok have ok_rest: "shard_chain_ok ?store key shard_gen (before_later @ finished # after)"
    by (simp only: shard_chain_ok_append end_earlier)
  then have ok_later: "shard_chain_ok ?store key shard_gen before_later"
    and ok_finished: "shard_chain_ok ?store key (shard_chain_end key shard_gen before_later) (finished # after)"
    by (simp_all add: shard_chain_ok_append)
  from ok_finished finished have extends_last: "generation_extends ?store key
                                                  (shard_chain_end key shard_gen before_later) new_gen" by simp
  have member_earlier: "earlier_entry \<in> set (entries (system_sip sys))" using split before by simp
  have present_gen: "generation_entries ?store key shard_gen \<noteq> None"
  proof -
    have "shard_held (system_sip sys) key shard_gen"
      unfolding shard_held_def using member_earlier success by (intro disjI2 bexI[of _ earlier_entry]) simp_all
    from shard_held_present[OF held_ok this] show ?thesis .
  qed
  have gens: "gens_present ?store key shard_gen before_later"
    unfolding gens_present_def
  proof (intro conjI ballI allI impI)
    from present_gen show "generation_entries ?store key shard_gen \<noteq> None" .
  next
    fix shard_entry other_gen
    assume in_list: "shard_entry \<in> set before_later"
      and other: "shards shard_entry key = Some (Shard_Snapshot_Status.Shard_success other_gen)"
    from in_list split before have "shard_entry \<in> set (entries (system_sip sys))" by simp
    then have "shard_held (system_sip sys) key other_gen"
      unfolding shard_held_def using other by (intro disjI2 bexI[of _ shard_entry]) simp_all
    from shard_held_present[OF held_ok this] show "generation_entries ?store key other_gen \<noteq> None" .
  qed
  from shard_chain_ok_extends_end[OF ok_later gens] shard_chain_end_present[OF gens]
  have "generation_extends ?store key shard_gen (shard_chain_end key shard_gen before_later)"
    and "generation_entries ?store key (shard_chain_end key shard_gen before_later) \<noteq> None" by simp_all
  from generation_extends_trans[OF this(1) extends_last this(2)] present_gen
  show ?thesis by blast
qed

lemma sip_step_finalize_response_state:
  assumes "sip_step state (Some (Receive_finalize_response response)) state'"
  shows "\<exists>before finished after new_gen. entries state = before @ finished # after
                                         \<and> completed finished
                                         \<and> state' = finalize_snapshot_state
                                                        state
                                                        before
                                                        finished
                                                        after
                                                        new_gen"
  using assms by (cases rule: sip_step.cases) auto

text \<open>
  A step of the system leaves a completed entry's success where it is, except for the finalize response
  (a delete publishes only when no entry has a success).
\<close>

lemma system_step_holder_cases:
  assumes guarantee: "system_guarantee sys" and step: "system_step participants sys sys'"
    and holder: "completed_holder (system_sip sys) key shard_gen"
  shows "completed_holder (system_sip sys') key shard_gen
         \<or> (\<exists>snapshot_id reported.
              sip_step
                  (system_sip sys)
                  (Some (Receive_finalize_response (Finalize_done snapshot_id reported)))
                  (system_sip sys'))
         \<or> (\<exists>snapshot_id.
              sip_step
                  (system_sip sys)
                  (Some (Receive_finalize_response (Finalize_failed snapshot_id)))
                  (system_sip sys'))
         \<or> restarted sys sys'"
proof (cases "restarted sys sys'")
  case True
  then show ?thesis by blast
next
  case False
  then have not_restart: "\<not> restarted sys sys'" by simp
  show ?thesis
  proof (cases "same_except_slot (system_sip sys) (system_sip sys')")
  case True
  with holder show ?thesis by (auto simp: same_except_slot_def completed_holder_def)
next
  case False
  from system_step_sip_generations[OF step False not_restart]
  obtain event where sstep: "sip_step (system_sip sys) event (system_sip sys')"
    by blast
  show ?thesis
  proof (cases "\<exists>snapshot_id reported. event = Some (Receive_finalize_response (Finalize_done snapshot_id reported))")
    case True
    with sstep show ?thesis by auto
  next
    case no_done: False
    show ?thesis
    proof (cases "\<exists>snapshot_id. event = Some (Receive_finalize_response (Finalize_failed snapshot_id))")
      case True
      with sstep show ?thesis by auto
    next
      case no_failed: False
      show ?thesis
      proof (cases "\<exists>reported shards. event = Some (Receive_delete_published reported shards)")
        case True
        then obtain reported shards where event: "event = Some (Receive_delete_published reported shards)" by blast
        with sstep have "executing_deletion (deletions (system_sip sys))" by (cases rule: sip_step.cases) auto
        with completed_holder_not_executing[of "system_sip sys" key shard_gen] guarantee holder
        show ?thesis by (auto simp: system_guarantee_def sip_guarantee_def)
      next
        case no_publish: False
        from guarantee have q: "queueing (system_sip sys)" by (simp add: system_guarantee_def sip_guarantee_def)
        from sip_step_completed_holder[OF sstep q holder] no_done no_failed no_publish
        show ?thesis by blast
      qed
    qed
  qed
  qed
qed

text \<open>
  A completed entry's success survives the finalize response, or becomes the master's copy (the entry
  was finalized, or the finalized entry rewrote it), or the copy extends it and no entry holds it.
\<close>

lemma holder_finalize_response:
  assumes guarantee: "system_guarantee sys" and chain: "link_shard_chain sys" and held_ok: "link_held_ok sys"
    and chosen: "link_generations_chosen sys"
    and step: "system_step participants sys sys'"
    and sip: "sip_step
                  (system_sip sys)
                  (Some (Receive_finalize_response response))
                  (system_sip sys')"
    and holder: "completed_holder (system_sip sys) key shard_gen"
    and used: "shard_gen \<in> used_generations sys"
    and not_copy: "repository_shard_generations (system_sip sys) key \<noteq> shard_gen"
  shows "copy_related sys' key shard_gen"
proof -
  from sip_step_finalize_response_state[OF sip] obtain before finished after new_gen where
    split: "entries (system_sip sys) = before @ finished # after"
    and state': "system_sip sys'
                 = finalize_snapshot_state (system_sip sys) before finished after new_gen" by blast
  from finalize_state_holder[OF split holder, of new_gen] state'
  have cases: "shards finished key = Some (Shard_Snapshot_Status.Shard_success shard_gen)
               \<or> completed_holder (system_sip sys') key shard_gen
               \<or> (\<exists>new entry. entry \<in> set before
                              \<and> shards entry key = Some (Shard_Snapshot_Status.Shard_success shard_gen)
                              \<and> shards finished key = Some (Shard_Snapshot_Status.Shard_success new)
                              \<and> completed_holder (system_sip sys') key new)" by simp
  have rsg': "repository_shard_generations (system_sip sys') key
      = (case shards finished key of Some (Shard_Snapshot_Status.Shard_success success) \<Rightarrow> success
         | _ \<Rightarrow> repository_shard_generations (system_sip sys) key)"
    using state' by (simp add: finalize_snapshot_state_def Let_def)
  from cases show ?thesis
  proof (elim disjE exE conjE)
    assume "shards finished key = Some (Shard_Snapshot_Status.Shard_success shard_gen)"
    with rsg' show ?thesis by (simp add: copy_related_def)
  next
    assume "completed_holder (system_sip sys') key shard_gen"
    then show ?thesis by (simp add: copy_related_def)
  next
    fix new entry
    assume in_before: "entry \<in> set before"
      and success: "shards entry key = Some (Shard_Snapshot_Status.Shard_success shard_gen)"
      and finished: "shards finished key = Some (Shard_Snapshot_Status.Shard_success new)"
      and "completed_holder (system_sip sys') key new"
    show ?thesis
    proof (cases "new = shard_gen")
      case True
      with finished rsg' show ?thesis by (simp add: copy_related_def)
    next
      case False
      from rsg' finished have new_copy: "repository_shard_generations (system_sip sys') key = new" by simp
      from guarantee have queueing: "queueing (system_sip sys)" by (simp add: system_guarantee_def sip_guarantee_def)
      from chosen have ordered: "success_chain_ordered (system_sip sys)"
        by (simp add: link_generations_chosen_def generations_fresh_def)
      have unheld: "\<not> shard_held (system_sip sys') key shard_gen"
        using finalize_state_not_held[OF queueing ordered split finished in_before success not_copy[symmetric], of new_gen]
          state' by simp
      from chain_earlier_extends[OF chain held_ok split in_before success finished]
      have extends: "generation_extends (system_store (system_common sys)) key shard_gen new"
        and present_gen: "generation_entries (system_store (system_common sys)) key shard_gen \<noteq> None" by simp_all
      have new_held: "shard_held (system_sip sys) key new"
      proof -
        from split have "finished \<in> set (entries (system_sip sys))" by simp
        with finished show ?thesis unfolding shard_held_def by (intro disjI2 bexI[of _ finished]) simp_all
      qed
      from shard_held_present[OF held_ok new_held]
      have present_new: "generation_entries (system_store (system_common sys)) key new \<noteq> None" .
      from extends_transfer[OF extends generation_stays_present[OF guarantee step present_gen]
                               generation_stays_present[OF guarantee step present_new]] new_copy unheld
      show ?thesis by (simp add: copy_related_def unheld_generation_def)
    qed
  qed
qed

lemma used_data_generation:
  assumes "link_generations_chosen sys"
    and "repository_data_at (system_store (system_common sys)) root_generation = Some repository_data"
  shows "delete_done_shard_generations repository_data key \<in> used_generations sys"
proof -
  from assms have "data_generations_used (used_generations sys) repository_data"
    by (auto simp: link_generations_chosen_def)
  then show ?thesis
    by (cases key)
       (auto simp: data_generations_used_def delete_done_shard_generations_def used_generations_def
         split: option.splits)
qed

lemma used_copy_generation:
  assumes "link_generations_chosen sys"
  shows "repository_shard_generations (system_sip sys) key \<in> used_generations sys"
proof -
  from assms have "generations_used (used_generations sys) (system_sip sys)"
    by (simp add: link_generations_chosen_def generations_fresh_def)
  then show ?thesis unfolding generations_used_def by (cases key) simp
qed

text \<open>
  The adoption of the data of an unresolved write (the root resolution) keeps the relation of the
  adopted data's generation to the master's copy: the copy and the entries are the same up to the
  re-basing of their expected generation.
\<close>

lemma handed_resolve_case:
  assumes guarantee: "system_guarantee sys" and handed: "link_handed_copy sys" and chosen: "link_generations_chosen sys"
    and register: "link_register_safe sys" and unresolved: "link_unresolved_roots sys"
    and unresolved_copy: "link_unresolved_copy sys"
    and step: "system_step participants sys sys'"
    and at: "repository_data_at (system_store (system_common sys)) (safe_generation (system_sip sys)) = Some data_before"
    and at': "repository_data_at (system_store (system_common sys')) (safe_generation (system_sip sys')) = Some data'"
    and rstep: "root_fault_step
                    (system_root sys)
                    (root_view (system_common sys))
                    (Some (Root_resolved candidate adopted))
                    root_after
                    shared_after"
    and sip: "sip_step (system_sip sys) (Some (Receive_root_resolved candidate)) (system_sip sys')"
    and common: "system_common sys' = root_inject shared_after (system_common sys)"
  shows "copy_related sys' key (delete_done_shard_generations data' key)"
proof -
  from adoption_register[OF guarantee unresolved rstep common]
  have reg: "register_data sys' = Some adopted" and adopt: "adoptable_data sys adopted"
    and gen: "generation (system_metadata (system_common sys')) = candidate" by simp_all
  from sip_step_root_resolved[OF sip]
  have copy': "repository_shard_generations (system_sip sys') = repository_shard_generations (system_sip sys)"
    and safe': "safe_generation (system_sip sys') = candidate" by simp_all
  from at' reg gen safe' have same: "data' = adopted" by (simp add: register_data_def)
  have related: "copy_related sys key (delete_done_shard_generations adopted key)
                 \<and> delete_done_shard_generations adopted key \<in> used_generations sys"
  proof (rule disjE[OF adopt[unfolded adoptable_data_def]])
    assume "register_data sys = Some adopted"
    with register have atd: "repository_data_at (system_store (system_common sys))
                               (safe_generation (system_sip sys)) = Some adopted"
      by (simp add: register_data_def link_register_safe_def)
    with at have "data_before = adopted" by simp
    with handed[unfolded link_handed_copy_def, rule_format, OF at, of key] used_data_generation[OF chosen atd, of key]
    show ?thesis by simp
  next
    assume member: "adopted \<in> system_unresolved sys"
    from unresolved_copy[unfolded link_unresolved_copy_def, rule_format, OF member]
    have used: "data_generations_used (used_generations sys) adopted"
      and rest: "\<forall>key. copy_related sys key (delete_done_shard_generations adopted key)" by simp_all
    from used have "delete_done_shard_generations adopted key \<in> used_generations sys"
      by (cases key) (auto simp: data_generations_used_def delete_done_shard_generations_def
          used_generations_def split: option.splits)
    with rest show ?thesis by blast
  qed
  then have related: "copy_related sys key (delete_done_shard_generations adopted key)"
    and used: "delete_done_shard_generations adopted key \<in> used_generations sys" by simp_all
  note used_copy = used_copy_generation[OF chosen, of key]
  note stays_old = used_generation_stays[OF guarantee step used, of key]
  note stays_copy = used_generation_stays[OF guarantee step used_copy, of key]
  from guarantee have queueing: "queueing (system_sip sys)" by (simp add: system_guarantee_def sip_guarantee_def)
  from related have cases: "repository_shard_generations (system_sip sys) key = delete_done_shard_generations adopted key
                            \<or> (generation_extends
                                   (system_store (system_common sys))
                                   key
                                   (delete_done_shard_generations adopted key)
                                   (repository_shard_generations (system_sip sys) key)
                               \<and> unheld_generation
                                     (system_sip sys)
                                     key
                                     (delete_done_shard_generations adopted key))
                            \<or> completed_holder
                                  (system_sip sys)
                                  key
                                  (delete_done_shard_generations adopted key)"
    by (simp add: copy_related_def)
  from cases show ?thesis
  proof (elim disjE conjE)
    assume "repository_shard_generations (system_sip sys) key = delete_done_shard_generations adopted key"
    with copy' same show ?thesis by (simp add: copy_related_def)
  next
    assume e: "generation_extends
                   (system_store (system_common sys))
                   key
                   (delete_done_shard_generations adopted key)
                   (repository_shard_generations (system_sip sys) key)"
      and u: "unheld_generation (system_sip sys) key (delete_done_shard_generations adopted key)"
    show ?thesis
    proof (cases "repository_shard_generations (system_sip sys) key = delete_done_shard_generations adopted key")
      case True
      with copy' same show ?thesis by (simp add: copy_related_def)
    next
      case False
      then have differs: "repository_shard_generations (system_sip sys') key \<noteq> delete_done_shard_generations adopted key"
        using copy' by simp
      from extends_transfer[OF e stays_old stays_copy]
      have extends':
        "generation_extends
             (system_store (system_common sys'))
             key
             (delete_done_shard_generations adopted key)
             (repository_shard_generations (system_sip sys) key)" .
      from unheld_generation_step[OF guarantee step u disjI2[OF used]] differs
      have unheld': "unheld_generation
                         (system_sip sys')
                         key
                         (delete_done_shard_generations adopted key)" by simp
      from extends' unheld' show ?thesis unfolding copy_related_def using copy' same
        by (intro disjI2 disjI1 conjI) simp_all
    qed
  next
    assume "completed_holder (system_sip sys) key (delete_done_shard_generations adopted key)"
    from sip_step_completed_holder[OF sip queueing this]
    have "completed_holder (system_sip sys') key (delete_done_shard_generations adopted key)"
      by simp
    with same show ?thesis by (simp add: copy_related_def)
  qed
qed

lemma shard_chain_end_append:
  "shard_chain_end key current (xs @ ys) = shard_chain_end key (shard_chain_end key current xs) ys"
  by (induction xs arbitrary: current) simp_all

lemma shard_chain_end_no_success:
  "no_success key xs \<Longrightarrow> shard_chain_end key current xs = current"
  by (induction xs arbitrary: current) (auto split: option.splits Shard_Snapshot_Status.shard_snapshot_status.splits)

lemma restart_copy_end:
  "restart_copy sip key = shard_chain_end key (repository_shard_generations sip key) (entries sip)"
  by (simp add: restart_copy_def inflight_generation_def shard_chain_end_latest)

text \<open>
  The generations of the chain are present in the store: the master's copy, and every success.
\<close>

lemma chain_gens_present:
  assumes held_ok: "link_held_ok sys"
  shows "gens_present
             (system_store (system_common sys))
             key
             (repository_shard_generations (system_sip sys) key)
             (entries (system_sip sys))"
  unfolding gens_present_def
proof (intro conjI ballI allI impI)
  have "shard_held (system_sip sys) key (repository_shard_generations (system_sip sys) key)"
    by (simp add: shard_held_def)
  from shard_held_present[OF held_ok this]
  show "generation_entries
            (system_store (system_common sys))
            key
            (repository_shard_generations (system_sip sys) key) \<noteq> None" .
next
  fix entry other_gen
  assume in_list: "entry \<in> set (entries (system_sip sys))"
    and other: "shards entry key = Some (Shard_Snapshot_Status.Shard_success other_gen)"
  then have "shard_held (system_sip sys) key other_gen"
    unfolding shard_held_def by (intro disjI2 bexI[of _ entry]) simp_all
  from shard_held_present[OF held_ok this]
  show "generation_entries (system_store (system_common sys)) key other_gen \<noteq> None" .
qed

text \<open>
  The copy after a restart extends the copy before, and is in the store.
\<close>

lemma restart_copy_extends:
  assumes chain: "link_shard_chain sys" and held_ok: "link_held_ok sys"
  shows "generation_extends
             (system_store (system_common sys))
             key
             (repository_shard_generations (system_sip sys) key)
             (restart_copy (system_sip sys) key)"
    and "generation_entries
             (system_store (system_common sys))
             key
             (restart_copy (system_sip sys) key) \<noteq> None"
proof -
  let ?store = "system_store (system_common sys)"
  from chain have ok: "shard_chain_ok ?store key (repository_shard_generations (system_sip sys) key)
                         (entries (system_sip sys))"
    unfolding link_shard_chain_def by metis
  note gens = chain_gens_present[OF held_ok, of key]
  have end_eq: "restart_copy (system_sip sys) key
        = shard_chain_end
              key
              (repository_shard_generations (system_sip sys) key)
              (entries (system_sip sys))"
    by (rule restart_copy_end)
  from shard_chain_ok_extends_end[OF ok gens] end_eq
  show "generation_extends ?store key (repository_shard_generations (system_sip sys) key)
          (restart_copy (system_sip sys) key)" by simp
  from shard_chain_end_present[OF gens] end_eq
  show "generation_entries ?store key (restart_copy (system_sip sys) key) \<noteq> None" by simp
qed

text \<open>
  The copy after a restart, when a completed entry holds the repository data's generation: the data's
  generation is extended by it.
\<close>

lemma restart_copy_extends_holder:
  assumes chain: "link_shard_chain sys" and held_ok: "link_held_ok sys"
    and holder: "completed_holder (system_sip sys) key shard_gen"
  shows "generation_extends
             (system_store (system_common sys))
             key
             shard_gen
             (restart_copy (system_sip sys) key)"
proof -
  let ?store = "system_store (system_common sys)"
  from holder obtain earlier_entries holder_entry later_entries where
    split: "entries (system_sip sys) = earlier_entries @ holder_entry # later_entries"
    and success: "shards holder_entry key = Some (Shard_Snapshot_Status.Shard_success shard_gen)"
    and none_before: "no_success key earlier_entries"
    by (auto simp: completed_holder_def)
  from chain have ok0: "shard_chain_ok ?store key (repository_shard_generations (system_sip sys) key)
                         (entries (system_sip sys))"
    unfolding link_shard_chain_def by metis
  with split have ok: "shard_chain_ok ?store key (repository_shard_generations (system_sip sys) key)
                         (earlier_entries @ holder_entry # later_entries)" by simp
  from shard_chain_end_no_success[OF none_before, of "repository_shard_generations (system_sip sys) key"]
  have at_holder: "shard_chain_end
                       key
                       (repository_shard_generations (system_sip sys) key)
                       earlier_entries
                   =
                    repository_shard_generations (system_sip sys) key" .
  from ok at_holder success have ok_rest: "shard_chain_ok ?store key shard_gen later_entries"
    by (simp add: shard_chain_ok_append)
  note gens = chain_gens_present[OF held_ok, of key]
  then have gens_later: "gens_present ?store key shard_gen later_entries"
    unfolding gens_present_def using split success
    by (auto simp: shard_held_def)
  have "generation_entries ?store key shard_gen \<noteq> None"
    using gens split success unfolding gens_present_def by auto
  with gens_later have gens_later': "gens_present ?store key shard_gen later_entries"
    unfolding gens_present_def by blast
  from shard_chain_ok_extends_end[OF ok_rest gens_later']
  have "generation_extends ?store key shard_gen (shard_chain_end key shard_gen later_entries)" .
  moreover have "restart_copy (system_sip sys) key = shard_chain_end key shard_gen later_entries"
    using success at_holder
    by (simp add: restart_copy_end split shard_chain_end_append)
  ultimately show ?thesis by simp
qed

text \<open>
  The copy after a restart extends the success of any entry of the chain.
\<close>

lemma restart_copy_extends_success:
  assumes chain: "link_shard_chain sys" and held_ok: "link_held_ok sys"
    and member: "entry \<in> set (entries (system_sip sys))"
    and success: "shards entry key = Some (Shard_Snapshot_Status.Shard_success shard_gen)"
  shows "generation_extends
             (system_store (system_common sys))
             key
             shard_gen
             (restart_copy (system_sip sys) key)"
proof -
  let ?store = "system_store (system_common sys)"
  from member obtain before after where split: "entries (system_sip sys) = before @ entry # after"
    by (auto simp: in_set_conv_decomp)
  from chain have ok0: "shard_chain_ok ?store key (repository_shard_generations (system_sip sys) key)
                          (entries (system_sip sys))"
    unfolding link_shard_chain_def by metis
  with split have ok: "shard_chain_ok ?store key (repository_shard_generations (system_sip sys) key)
                         (before @ entry # after)" by simp
  from ok success have ok_rest: "shard_chain_ok ?store key shard_gen after"
    by (simp add: shard_chain_ok_append)
  note gens = chain_gens_present[OF held_ok, of key]
  have "generation_entries ?store key shard_gen \<noteq> None"
    using gens member success unfolding gens_present_def by blast
  moreover have "\<forall>other \<in> set after. \<forall>other_gen. shards other key
      = Some (Shard_Snapshot_Status.Shard_success other_gen) \<longrightarrow> generation_entries ?store key other_gen \<noteq> None"
    using gens split unfolding gens_present_def by auto
  ultimately have gens_after: "gens_present ?store key shard_gen after"
    unfolding gens_present_def by blast
  from shard_chain_ok_extends_end[OF ok_rest gens_after]
  have "generation_extends ?store key shard_gen (shard_chain_end key shard_gen after)" .
  moreover have "restart_copy (system_sip sys) key = shard_chain_end key shard_gen after"
    using success by (simp add: restart_copy_end split shard_chain_end_append)
  ultimately show ?thesis by simp
qed

text \<open>
  A restart keeps the relation of a data generation to the master's copy: the copy after the restart
  is the last success of the entries' chain, which extends the copy before and every success of the
  chain, and no entry holds anything.
\<close>

lemma copy_related_restart:
  assumes chain: "link_shard_chain sys" and held_ok: "link_held_ok sys" and rs: "restarted sys sys'"
    and old: "copy_related sys key shard_gen"
  shows "copy_related sys' key shard_gen"
proof -
  note eff = restarted_effects[OF rs]
  note extends_copy = restart_copy_extends[OF chain held_ok, of key]
  note gens = chain_gens_present[OF held_ok, of key]
  have copy': "repository_shard_generations (system_sip sys') key = restart_copy (system_sip sys) key"
    using eff(4) by simp
  have store': "system_store (system_common sys') = system_store (system_common sys)" using eff(2) .
  show ?thesis
  proof (cases "restart_copy (system_sip sys) key = shard_gen")
    case True
    with copy' show ?thesis by (simp add: copy_related_def)
  next
    case differs: False
    have unheld': "unheld_generation (system_sip sys') key shard_gen"
      using differs copy' eff(5) by (simp add: unheld_generation_def shard_held_def)
    from old[unfolded copy_related_def] show ?thesis
    proof (elim disjE conjE)
      assume copy_eq: "repository_shard_generations (system_sip sys) key = shard_gen"
      from extends_copy(1) copy_eq have "generation_extends
                                             (system_store (system_common sys))
                                             key
                                             shard_gen
                                             (restart_copy (system_sip sys) key)" by simp
      with unheld' copy' store' show ?thesis by (auto simp: copy_related_def)
    next
      assume ext: "generation_extends
                       (system_store (system_common sys))
                       key
                       shard_gen
                       (repository_shard_generations (system_sip sys) key)"
        and unheld: "unheld_generation (system_sip sys) key shard_gen"
      from gens have present: "generation_entries
                                   (system_store (system_common sys))
                                   key
                                   (repository_shard_generations (system_sip sys) key) \<noteq> None"
        unfolding gens_present_def by blast
      from generation_extends_trans[OF ext extends_copy(1) present]
      have "generation_extends
                (system_store (system_common sys))
                key
                shard_gen
                (restart_copy (system_sip sys) key)" .
      with unheld' copy' store' show ?thesis by (auto simp: copy_related_def)
    next
      assume holder: "completed_holder (system_sip sys) key shard_gen"
      from restart_copy_extends_holder[OF chain held_ok holder]
      have "generation_extends
                (system_store (system_common sys))
                key
                shard_gen
                (restart_copy (system_sip sys) key)" .
      with unheld' copy' store' show ?thesis by (auto simp: copy_related_def)
    qed
  qed
qed

lemma link_handed_copy_step:
  assumes guarantee: "system_guarantee sys" and roots: "live_root_blobs sys"
    and handed: "link_handed_copy sys" and copy: "link_shard_copy sys"
    and chosen: "link_generations_chosen sys" and chain: "link_shard_chain sys" and held_ok: "link_held_ok sys"
    and data: "link_finalize_data sys" and old_data: "link_old_data sys" and register: "link_register_safe sys"
    and step: "system_step participants sys sys'"
    and unresolved: "link_unresolved_roots sys" and unresolved_copy: "link_unresolved_copy sys"
  shows "link_handed_copy sys'"
  unfolding link_handed_copy_def
proof (intro allI impI)
  fix data' key
  assume at': "repository_data_at (system_store (system_common sys')) (safe_generation (system_sip sys'))
                 = Some data'"
  from copy obtain data_before where at: "repository_data_at (system_store (system_common sys))
                                            (safe_generation (system_sip sys)) = Some data_before"
    by (auto simp: link_shard_copy_def)
  note hand = handed[unfolded link_handed_copy_def, rule_format, OF at]
  note used_old = used_data_generation[OF chosen at, of key]
  note used_copy = used_copy_generation[OF chosen, of key]
  note stays_old = used_generation_stays[OF guarantee step used_old, of key]
  note stays_copy = used_generation_stays[OF guarantee step used_copy, of key]
  from guarantee have queueing: "queueing (system_sip sys)" and distinct: "distinct_snapshots (system_sip sys)"
    by (simp_all add: system_guarantee_def sip_guarantee_def)
  from chosen have ordered: "success_chain_ordered (system_sip sys)"
    by (simp add: link_generations_chosen_def generations_fresh_def)
  show "copy_related sys' key (delete_done_shard_generations data' key)"
  proof (cases "restarted sys sys'")
    case True
    note eff = restarted_effects[OF True]
    from at' eff(1,2) at have "data' = data_before"
      using safe_data_same[OF guarantee roots step at eff(1)] by simp
    with copy_related_restart[OF chain held_ok True hand]
    show ?thesis by simp
  next
    case False
    then have not_restart: "\<not> restarted sys sys'" by simp
  show ?thesis
  proof (cases "repository_shard_generations (system_sip sys') key = delete_done_shard_generations data' key")
    case True
    then show ?thesis by (simp add: copy_related_def)
  next
    case False
    then have differs': "repository_shard_generations (system_sip sys') key
                           \<noteq> delete_done_shard_generations data' key" by simp
    show ?thesis
    proof (cases "completed_holder
                      (system_sip sys)
                      key
                      (delete_done_shard_generations data_before key)
                  \<and> repository_shard_generations (system_sip sys) key \<noteq> delete_done_shard_generations data_before key")
      case holder_case: True
      then have holder: "completed_holder
                             (system_sip sys)
                             key
                             (delete_done_shard_generations data_before key)"
        and not_copy: "repository_shard_generations (system_sip sys) key \<noteq> delete_done_shard_generations data_before key"
        by simp_all
      from system_step_copy_cases_other[OF step not_restart]
      show ?thesis
      proof (elim disjE)
        assume same: "repository_shard_generations (system_sip sys') = repository_shard_generations (system_sip sys)
                      \<and> safe_generation (system_sip sys') = safe_generation (system_sip sys)"
        from safe_data_same[OF guarantee roots step at conjunct2[OF same]] at'
        have data_eq: "data' = data_before" by simp
        from system_step_holder_cases[OF guarantee step holder]
        show ?thesis
        proof (elim disjE exE)
          assume "completed_holder
                      (system_sip sys')
                      key
                      (delete_done_shard_generations data_before key)"
          with data_eq show ?thesis by (simp add: copy_related_def)
        next
          fix snapshot_id reported
          assume "sip_step
                      (system_sip sys)
                      (Some (Receive_finalize_response (Finalize_done snapshot_id reported)))
                      (system_sip sys')"
          from holder_finalize_response[OF guarantee chain held_ok chosen step this holder used_old not_copy] data_eq
          show ?thesis by simp
        next
          fix snapshot_id
          assume "sip_step
                      (system_sip sys)
                      (Some (Receive_finalize_response (Finalize_failed snapshot_id)))
                      (system_sip sys')"
          from holder_finalize_response[OF guarantee chain held_ok chosen step this holder used_old not_copy] data_eq
          show ?thesis by simp
        next
          assume "restarted sys sys'"
          with not_restart show ?thesis by blast
        qed
      next
        assume "\<exists>snapshot_id reported expected existing new_data finalize_after sip_after.
                   sip_step
                       (system_sip sys)
                       (Some (Receive_finalize_response (Finalize_done snapshot_id reported)))
                       sip_after
                   \<and> system_finalize sys = Some (Finalizer_Contract.Await_publication
                                                     snapshot_id
                                                     expected
                                                     existing
                                                     new_data)
                   \<and> \<not> root_failing_operation (root_operation (system_root sys))
                   \<and> finalizer_step
                         (system_finalize sys)
                         (finalize_view (system_common sys))
                         (Some (Root_published (Published reported)))
                         finalize_after
                         (finalize_view (system_common sys))
                   \<and> system_store (system_common sys') = system_store (system_common sys)
                   \<and> system_sip sys' = sip_after"
        then obtain snapshot_id reported expected existing new_data finalize_after sip_after where
          sip: "sip_step
                    (system_sip sys)
                    (Some (Receive_finalize_response (Finalize_done snapshot_id reported)))
                    sip_after"
          and pos: "system_finalize sys = Some (Finalizer_Contract.Await_publication
                                                    snapshot_id
                                                    expected
                                                    existing
                                                    new_data)"
          and fin: "finalizer_step
                        (system_finalize sys)
                        (finalize_view (system_common sys))
                        (Some (Root_published (Published reported)))
                        finalize_after
                        (finalize_view (system_common sys))"
          and settled: "\<not> root_failing_operation (root_operation (system_root sys))"
          and store: "system_store (system_common sys') = system_store (system_common sys)"
          and sipeq: "system_sip sys' = sip_after" by blast
        from finalizer_step_shape[OF fin] pos
        have rec: "empty_repo_gen < reported
                   \<and> system_store (system_common sys) (Index_generation_blob reported) = Some (Repository_data_blob new_data)"
          by (auto simp: finalize_view_def)
        from sip_step_finalize_done_copy[OF sip] obtain before entry after where
          entries: "entries (system_sip sys) = before @ entry # after" "snapshot entry = snapshot_id"
          and safe: "safe_generation sip_after = reported"
          and copy': "repository_shard_generations sip_after =
             (\<lambda>key. case shards entry key of
                      Some (Shard_Snapshot_Status.Shard_success success) \<Rightarrow> success
                    | _ \<Rightarrow> repository_shard_generations (system_sip sys) key)" by blast
        from existing_at_safe[OF old_data register settled pos] at
        have existing_eq: "existing = data_before" by simp
        from link_finalize_data_await[OF data pos]
        have "finalize_data_from_entry (system_sip sys) snapshot_id existing new_data" .
        then obtain entry0 where entry0: "entry0 \<in> set (entries (system_sip sys))" "snapshot entry0 = snapshot_id"
          "\<forall>key. delete_done_shard_generations new_data key =
             (case shards entry0 key of
                Some (Shard_Snapshot_Status.Shard_success success) \<Rightarrow> success
              | _ \<Rightarrow> delete_done_shard_generations existing key)"
          by (auto simp: finalize_data_from_entry_def)
        from entries entry0 have "entry0 = entry" using distinct_snapshots_same[OF distinct entry0(1)] by auto
        from at' store sipeq safe rec have data_eq: "data' = new_data" by (simp add: repository_data_at_def)
        have e3: "delete_done_shard_generations new_data key =
            (case shards entry key of Some (Shard_Snapshot_Status.Shard_success success) \<Rightarrow> success
             | _ \<Rightarrow> delete_done_shard_generations existing key)"
          using spec[OF entry0(3), of key] \<open>entry0 = entry\<close> by simp
        from copy' sipeq have c3: "repository_shard_generations (system_sip sys') key =
            (case shards entry key of Some (Shard_Snapshot_Status.Shard_success success) \<Rightarrow> success
             | _ \<Rightarrow> repository_shard_generations (system_sip sys) key)" by simp
        show ?thesis
        proof (cases "\<exists>success. shards entry key = Some (Shard_Snapshot_Status.Shard_success success)")
          case True
          then obtain success where "shards entry key = Some (Shard_Snapshot_Status.Shard_success success)" by blast
          with c3 e3 data_eq differs' show ?thesis by simp
        next
          case False
          have notsucc: "\<And>fallback. (case shards entry key of
               Some (Shard_Snapshot_Status.Shard_success success) \<Rightarrow> success | _ \<Rightarrow> (fallback :: shard_generation)) = fallback"
            using False by (auto split: option.splits Shard_Snapshot_Status.shard_snapshot_status.splits)
          from e3 notsucc have k2: "delete_done_shard_generations new_data key
              = delete_done_shard_generations data_before key" using existing_eq by metis
          from holder_finalize_response[OF guarantee chain held_ok chosen step _ holder used_old not_copy] sip sipeq k2 data_eq
          show ?thesis by simp
        qed
      next
        assume "\<exists>reported run rewrite_map new_data sip_after.
                   sip_step
                       (system_sip sys)
                       (Some (Receive_delete_published reported (delete_done_shard_generations new_data)))
                       sip_after
                   \<and> system_delete sys = Some (Delete_Snapshots_Contract.Await_publication
                                                   run
                                                   rewrite_map
                                                   new_data)
                   \<and> \<not> root_failing_operation (root_operation (system_root sys))
                   \<and> empty_repo_gen < reported
                   \<and> system_store (system_common sys) (Index_generation_blob reported) = Some (Repository_data_blob new_data)
                   \<and> system_store (system_common sys') = system_store (system_common sys)
                   \<and> system_sip sys' = sip_after"
        then obtain reported run rewrite_map new_data sip_after where
          sip: "sip_step
                    (system_sip sys)
                    (Some (Receive_delete_published reported (delete_done_shard_generations new_data)))
                    sip_after"
          and above: "empty_repo_gen < reported"
          and blob: "system_store (system_common sys) (Index_generation_blob reported) = Some (Repository_data_blob new_data)"
          and store: "system_store (system_common sys') = system_store (system_common sys)"
          and sipeq: "system_sip sys' = sip_after" by blast
        from sip_step_delete_published_copy[OF sip] sipeq
        have copy': "repository_shard_generations (system_sip sys') = delete_done_shard_generations new_data"
          and safe: "safe_generation (system_sip sys') = reported" by simp_all
        from at' store safe blob above have "data' = new_data" by (simp add: repository_data_at_def)
        with differs' copy' show ?thesis by simp
      next
        assume "\<exists>snapshot_id sip_after.
                   sip_step
                       (system_sip sys)
                       (Some (Receive_finalize_response (Finalize_failed snapshot_id)))
                       sip_after
                   \<and> (\<exists>position. system_finalize sys = Some position
                                 \<and> \<not> finalize_position_emitting position)
                   \<and> system_sip sys' = sip_after
                   \<and> system_handed sys' = system_handed sys \<union> failed_finalize_handed (system_sip sys) snapshot_id"
        then obtain snapshot_id sip_after where
          sip: "sip_step
                    (system_sip sys)
                    (Some (Receive_finalize_response (Finalize_failed snapshot_id)))
                    sip_after"
          and sipeq: "system_sip sys' = sip_after" by blast
        from sip_step_finalize_failed_copy[OF sip]
        have safe: "safe_generation sip_after = safe_generation (system_sip sys)"
          by blast
        from safe_data_same[OF guarantee roots step at] safe sipeq at'
        have data_eq: "data' = data_before" by simp
        from holder_finalize_response[OF guarantee chain held_ok chosen step _ holder used_old not_copy] sip sipeq data_eq
        show ?thesis by simp

    next
      assume "\<exists>candidate repository_data root_after shared_after sip_after.
                 root_fault_step
                     (system_root sys)
                     (root_view (system_common sys))
                     (Some (Root_resolved candidate repository_data))
                     root_after
                     shared_after
                 \<and> sip_step (system_sip sys) (Some (Receive_root_resolved candidate)) sip_after
                 \<and> system_sip sys' = sip_after
                 \<and> system_root sys' = root_after
                 \<and> system_common sys' = root_inject shared_after (system_common sys)
                 \<and> system_store (system_common sys') = system_store (system_common sys)
                 \<and> system_handed sys' = system_handed sys \<union> adopted_handed (system_sip sys) repository_data"
      then obtain candidate adopted root_after shared_after sip_after where
        rstep: "root_fault_step
                    (system_root sys)
                    (root_view (system_common sys))
                    (Some (Root_resolved candidate adopted))
                    root_after
                    shared_after"
        and sip: "sip_step (system_sip sys) (Some (Receive_root_resolved candidate)) sip_after"
        and sipeq: "system_sip sys' = sip_after"
        and common: "system_common sys' = root_inject shared_after (system_common sys)" by blast
      from handed_resolve_case[OF guarantee handed chosen register unresolved unresolved_copy step at at' rstep _ common] sip sipeq
      show ?thesis by simp
      qed
    next
      case plain: False
      have hand_key: "repository_shard_generations (system_sip sys) key \<noteq> delete_done_shard_generations data_before key
          \<Longrightarrow> generation_extends
                (system_store (system_common sys))
                key
                (delete_done_shard_generations data_before key)
                (repository_shard_generations (system_sip sys) key)
            \<and> unheld_generation (system_sip sys) key (delete_done_shard_generations data_before key)"
        using hand[of key] plain by (auto simp: copy_related_def)
      have goal: "(generation_extends
                       (system_store (system_common sys'))
                       key
                       (delete_done_shard_generations data' key)
                       (repository_shard_generations (system_sip sys') key)
                   \<and> unheld_generation
                         (system_sip sys')
                         key
                         (delete_done_shard_generations data' key))
                  \<or> copy_related sys' key (delete_done_shard_generations data' key)"
      proof -
      from system_step_copy_cases_other[OF step not_restart]
      show ?thesis
  proof (elim disjE)
    assume same: "repository_shard_generations (system_sip sys') = repository_shard_generations (system_sip sys)
                  \<and> safe_generation (system_sip sys') = safe_generation (system_sip sys)"
    from safe_data_same[OF guarantee roots step at conjunct2[OF same]] at'
    have data_eq: "data' = data_before" by simp
    from differs' same data_eq have differs: "repository_shard_generations (system_sip sys) key
                                                \<noteq> delete_done_shard_generations data_before key" by simp
    from hand_key differs have e: "generation_extends
                                       (system_store (system_common sys))
                                       key
                                       (delete_done_shard_generations data_before key)
                                       (repository_shard_generations (system_sip sys) key)"
      and u: "unheld_generation (system_sip sys) key (delete_done_shard_generations data_before key)" by simp_all
    from extends_transfer[OF e stays_old stays_copy] same data_eq
    have "generation_extends
              (system_store (system_common sys'))
              key
              (delete_done_shard_generations data' key)
              (repository_shard_generations (system_sip sys') key)" by simp
    moreover from unheld_generation_step[OF guarantee step u disjI2[OF used_old]] differs' data_eq
    have "unheld_generation (system_sip sys') key (delete_done_shard_generations data' key)" by simp
    ultimately show ?thesis by blast
  next
    assume "\<exists>snapshot_id reported expected existing new_data finalize_after sip_after.
               sip_step
                   (system_sip sys)
                   (Some (Receive_finalize_response (Finalize_done snapshot_id reported)))
                   sip_after
               \<and> system_finalize sys = Some (Finalizer_Contract.Await_publication
                                                 snapshot_id
                                                 expected
                                                 existing
                                                 new_data)
               \<and> \<not> root_failing_operation (root_operation (system_root sys))
               \<and> finalizer_step
                     (system_finalize sys)
                     (finalize_view (system_common sys))
                     (Some (Root_published (Published reported)))
                     finalize_after
                     (finalize_view (system_common sys))
               \<and> system_store (system_common sys') = system_store (system_common sys)
               \<and> system_sip sys' = sip_after"
    then obtain snapshot_id reported expected existing new_data finalize_after sip_after where
      sip: "sip_step
                (system_sip sys)
                (Some (Receive_finalize_response (Finalize_done snapshot_id reported)))
                sip_after"
      and pos: "system_finalize sys = Some (Finalizer_Contract.Await_publication
                                                snapshot_id
                                                expected
                                                existing
                                                new_data)"
      and fin: "finalizer_step
                    (system_finalize sys)
                    (finalize_view (system_common sys))
                    (Some (Root_published (Published reported)))
                    finalize_after
                    (finalize_view (system_common sys))"
      and settled: "\<not> root_failing_operation (root_operation (system_root sys))"
      and store: "system_store (system_common sys') = system_store (system_common sys)"
      and sipeq: "system_sip sys' = sip_after" by blast
    from finalizer_step_shape[OF fin] pos
    have rec: "empty_repo_gen < reported
               \<and> system_store (system_common sys) (Index_generation_blob reported) = Some (Repository_data_blob new_data)"
      by (auto simp: finalize_view_def)
    from sip_step_finalize_done_copy[OF sip] obtain before entry after where
      entries: "entries (system_sip sys) = before @ entry # after" "snapshot entry = snapshot_id"
      and safe: "safe_generation sip_after = reported"
      and copy': "repository_shard_generations sip_after =
         (\<lambda>key. case shards entry key of
                  Some (Shard_Snapshot_Status.Shard_success success) \<Rightarrow> success
                | _ \<Rightarrow> repository_shard_generations (system_sip sys) key)" by blast
    from existing_at_safe[OF old_data register settled pos] at
    have existing_eq: "existing = data_before" by simp
    from link_finalize_data_await[OF data pos]
    have "finalize_data_from_entry (system_sip sys) snapshot_id existing new_data" .
    then obtain entry0 where entry0: "entry0 \<in> set (entries (system_sip sys))" "snapshot entry0 = snapshot_id"
      "\<forall>key. delete_done_shard_generations new_data key =
         (case shards entry0 key of
            Some (Shard_Snapshot_Status.Shard_success success) \<Rightarrow> success
          | _ \<Rightarrow> delete_done_shard_generations existing key)"
      by (auto simp: finalize_data_from_entry_def)
    from entries entry0 have "entry0 = entry"
      using distinct_snapshots_same[OF distinct entry0(1)] by auto
    from at' store sipeq safe rec have data_eq: "data' = new_data" by (simp add: repository_data_at_def)
    have e3: "delete_done_shard_generations new_data key =
        (case shards entry key of
           Some (Shard_Snapshot_Status.Shard_success success) \<Rightarrow> success
         | _ \<Rightarrow> delete_done_shard_generations existing key)"
      using spec[OF entry0(3), of key] \<open>entry0 = entry\<close> by simp
    from copy' sipeq have c3: "repository_shard_generations (system_sip sys') key =
        (case shards entry key of
           Some (Shard_Snapshot_Status.Shard_success success) \<Rightarrow> success
         | _ \<Rightarrow> repository_shard_generations (system_sip sys) key)" by simp
    show ?thesis
    proof (cases "\<exists>success. shards entry key = Some (Shard_Snapshot_Status.Shard_success success)")
      case True
      then obtain success where "shards entry key = Some (Shard_Snapshot_Status.Shard_success success)" by blast
      with c3 e3 data_eq differs' show ?thesis by simp
    next
      case False
      have notsucc: "\<And>fallback. (case shards entry key of
           Some (Shard_Snapshot_Status.Shard_success success) \<Rightarrow> success | _ \<Rightarrow> (fallback :: shard_generation)) = fallback"
        using False by (auto split: option.splits Shard_Snapshot_Status.shard_snapshot_status.splits)
      from c3 notsucc have k1: "repository_shard_generations (system_sip sys') key
          = repository_shard_generations (system_sip sys) key" by metis
      from e3 notsucc have k2: "delete_done_shard_generations new_data key
          = delete_done_shard_generations data_before key" using existing_eq by metis
      from differs' k1 k2 data_eq have differs: "repository_shard_generations (system_sip sys) key
                                                   \<noteq> delete_done_shard_generations data_before key" by simp
      from hand_key differs have e: "generation_extends
                                         (system_store (system_common sys))
                                         key
                                         (delete_done_shard_generations data_before key)
                                         (repository_shard_generations (system_sip sys) key)"
        and u: "unheld_generation
                    (system_sip sys)
                    key
                    (delete_done_shard_generations data_before key)" by simp_all
      from e store k1 k2 data_eq
      have "generation_extends
                (system_store (system_common sys'))
                key
                (delete_done_shard_generations data' key)
                (repository_shard_generations (system_sip sys') key)" by simp
      moreover from unheld_generation_step[OF guarantee step u disjI2[OF used_old]] differs' k2 data_eq
      have "unheld_generation (system_sip sys') key (delete_done_shard_generations data' key)" by simp
      ultimately show ?thesis by blast
    qed
  next
    assume "\<exists>reported run rewrite_map new_data sip_after.
               sip_step
                   (system_sip sys)
                   (Some (Receive_delete_published reported (delete_done_shard_generations new_data)))
                   sip_after
               \<and> system_delete sys = Some (Delete_Snapshots_Contract.Await_publication
                                               run
                                               rewrite_map
                                               new_data)
               \<and> \<not> root_failing_operation (root_operation (system_root sys))
               \<and> empty_repo_gen < reported
               \<and> system_store (system_common sys) (Index_generation_blob reported) = Some (Repository_data_blob new_data)
               \<and> system_store (system_common sys') = system_store (system_common sys)
               \<and> system_sip sys' = sip_after"
    then obtain reported run rewrite_map new_data sip_after where
      sip: "sip_step
                (system_sip sys)
                (Some (Receive_delete_published reported (delete_done_shard_generations new_data)))
                sip_after"
      and settled: "\<not> root_failing_operation (root_operation (system_root sys))"
      and above: "empty_repo_gen < reported"
      and blob: "system_store (system_common sys) (Index_generation_blob reported) = Some (Repository_data_blob new_data)"
      and store: "system_store (system_common sys') = system_store (system_common sys)"
      and sipeq: "system_sip sys' = sip_after" by blast
    from sip_step_delete_published_copy[OF sip] sipeq
    have copy': "repository_shard_generations (system_sip sys') = delete_done_shard_generations new_data"
      and safe: "safe_generation (system_sip sys') = reported" by simp_all
    from at' store safe blob above have "data' = new_data" by (simp add: repository_data_at_def)
    with differs' copy' show ?thesis by simp
  next
    assume "\<exists>snapshot_id sip_after.
               sip_step
                   (system_sip sys)
                   (Some (Receive_finalize_response (Finalize_failed snapshot_id)))
                   sip_after
               \<and> (\<exists>position. system_finalize sys = Some position
                             \<and> \<not> finalize_position_emitting position)
               \<and> system_sip sys' = sip_after
               \<and> system_handed sys' = system_handed sys \<union> failed_finalize_handed (system_sip sys) snapshot_id"
    then obtain snapshot_id sip_after where
      sip: "sip_step
                (system_sip sys)
                (Some (Receive_finalize_response (Finalize_failed snapshot_id)))
                sip_after"
      and sipeq: "system_sip sys' = sip_after" by blast
    from sip_step_finalize_failed_copy[OF sip] obtain before entry after where
      entries: "entries (system_sip sys) = before @ entry # after" "snapshot entry = snapshot_id"
      and safe: "safe_generation sip_after = safe_generation (system_sip sys)"
      and copy': "repository_shard_generations sip_after =
         (\<lambda>key. case shards entry key of
                  Some (Shard_Snapshot_Status.Shard_success success) \<Rightarrow> success
                | _ \<Rightarrow> repository_shard_generations (system_sip sys) key)" by blast
    from safe_data_same[OF guarantee roots step at] safe sipeq at'
    have data_eq: "data' = data_before" by simp
    from copy' sipeq have c3: "repository_shard_generations (system_sip sys') key =
        (case shards entry key of
           Some (Shard_Snapshot_Status.Shard_success success) \<Rightarrow> success
         | _ \<Rightarrow> repository_shard_generations (system_sip sys) key)" by simp
    have member: "entry \<in> set (entries (system_sip sys))" using entries(1) by simp
    show ?thesis
    proof (cases "\<exists>success. shards entry key = Some (Shard_Snapshot_Status.Shard_success success)")
      case True
      then obtain success where success: "shards entry key = Some (Shard_Snapshot_Status.Shard_success success)" by blast
      with c3 have k1: "repository_shard_generations (system_sip sys') key = success" by simp
      with differs' data_eq have differs_success: "success \<noteq> delete_done_shard_generations data_before key" by simp
      from chain_entry_extends[OF chain held_ok member success]
      have e_copy: "generation_extends
                        (system_store (system_common sys))
                        key
                        (repository_shard_generations (system_sip sys) key)
                        success"
        and present_copy: "generation_entries
                               (system_store (system_common sys))
                               key
                               (repository_shard_generations (system_sip sys) key) \<noteq> None" by simp_all
      have success_held: "shard_held (system_sip sys) key success"
        unfolding shard_held_def using member success by (intro disjI2 bexI[of _ entry]) simp_all
      from shard_held_present[OF held_ok success_held]
      have present_success:
        "generation_entries (system_store (system_common sys)) key success \<noteq> None" .
      note stays_success = generation_stays_present[OF guarantee step present_success]
      have e_old: "generation_extends
                       (system_store (system_common sys))
                       key
                       (delete_done_shard_generations data_before key)
                       success"
      proof (cases "repository_shard_generations (system_sip sys) key = delete_done_shard_generations data_before key")
        case True
        with e_copy show ?thesis by simp
      next
        case False
        from hand_key False have "generation_extends
                                      (system_store (system_common sys))
                                      key
                                      (delete_done_shard_generations data_before key)
                                      (repository_shard_generations (system_sip sys) key)"
          by simp
        from generation_extends_trans[OF this e_copy present_copy]
        show ?thesis .
      qed
      from extends_transfer[OF e_old stays_old stays_success] k1 data_eq
      have extends': "generation_extends
                          (system_store (system_common sys'))
                          key
                          (delete_done_shard_generations data' key)
                          (repository_shard_generations (system_sip sys') key)"
        by simp
      have unheld': "unheld_generation
                         (system_sip sys')
                         key
                         (delete_done_shard_generations data' key)"
      proof (cases "repository_shard_generations (system_sip sys) key = delete_done_shard_generations data_before key")
        case True
        from sip_failed_finalize_no_old_generation[OF queueing ordered distinct sip member entries(2) success]
          differs_success True
        show ?thesis using sipeq data_eq by (simp add: unheld_generation_def)
      next
        case False
        from hand_key False have u: "unheld_generation
                                         (system_sip sys)
                                         key
                                         (delete_done_shard_generations data_before key)"
          by simp
        from unheld_generation_step[OF guarantee step u disjI2[OF used_old]] differs' data_eq
        show ?thesis by simp
      qed
      from extends' unheld' show ?thesis by blast
    next
      case False
      have notsucc: "\<And>fallback. (case shards entry key of
           Some (Shard_Snapshot_Status.Shard_success success) \<Rightarrow> success | _ \<Rightarrow> (fallback :: shard_generation)) = fallback"
        using False by (auto split: option.splits Shard_Snapshot_Status.shard_snapshot_status.splits)
      from c3 notsucc have k1: "repository_shard_generations (system_sip sys') key
          = repository_shard_generations (system_sip sys) key" by metis
      from differs' k1 data_eq have differs: "repository_shard_generations (system_sip sys) key
                                                \<noteq> delete_done_shard_generations data_before key" by simp
      from hand_key differs have e: "generation_extends
                                         (system_store (system_common sys))
                                         key
                                         (delete_done_shard_generations data_before key)
                                         (repository_shard_generations (system_sip sys) key)"
        and u: "unheld_generation
                    (system_sip sys)
                    key
                    (delete_done_shard_generations data_before key)" by simp_all
      from extends_transfer[OF e stays_old stays_copy] k1 data_eq
      have "generation_extends
                (system_store (system_common sys'))
                key
                (delete_done_shard_generations data' key)
                (repository_shard_generations (system_sip sys') key)" by simp
      moreover from unheld_generation_step[OF guarantee step u disjI2[OF used_old]] differs' data_eq
      have "unheld_generation (system_sip sys') key (delete_done_shard_generations data' key)" by simp
      ultimately show ?thesis by blast
    qed
  next
    assume "\<exists>candidate repository_data root_after shared_after sip_after.
               root_fault_step
                   (system_root sys)
                   (root_view (system_common sys))
                   (Some (Root_resolved candidate repository_data))
                   root_after
                   shared_after
               \<and> sip_step (system_sip sys) (Some (Receive_root_resolved candidate)) sip_after
               \<and> system_sip sys' = sip_after
               \<and> system_root sys' = root_after
               \<and> system_common sys' = root_inject shared_after (system_common sys)
               \<and> system_store (system_common sys') = system_store (system_common sys)
               \<and> system_handed sys' = system_handed sys \<union> adopted_handed (system_sip sys) repository_data"
    then obtain candidate adopted root_after shared_after sip_after where
      rstep: "root_fault_step
                  (system_root sys)
                  (root_view (system_common sys))
                  (Some (Root_resolved candidate adopted))
                  root_after
                  shared_after"
      and sip: "sip_step (system_sip sys) (Some (Receive_root_resolved candidate)) sip_after"
      and sipeq: "system_sip sys' = sip_after"
      and common: "system_common sys' = root_inject shared_after (system_common sys)" by blast
    from handed_resolve_case[OF guarantee handed chosen register unresolved unresolved_copy step at at' rstep _ common] sip sipeq
    show ?thesis by simp
  qed
      qed
      then show ?thesis by (auto simp: copy_related_def)
    qed
  qed
  qed
qed

end
