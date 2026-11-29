theory System_Success_Blobs
  imports System_Shard_History
begin

section \<open>The shard-level blob of a reported shard snapshot is present while the master holds the entry\<close>

definition link_success_blobs :: "system \<Rightarrow> bool"
  where "link_success_blobs sys =
    (\<forall>entry \<in> set (entries (system_sip sys)). \<forall>index shard shard_gen.
       shards entry (index, shard) = Some (Shard_Snapshot_Status.Shard_success shard_gen)
       \<longrightarrow> (\<exists>files. system_store (system_common sys) (Shard_snapshot_blob index shard (snapshot entry))
                    = Some (Shard_snapshot_content files)))"

lemma link_success_blobs_initial:
  assumes "system_initial sys"
  shows "link_success_blobs sys"
  using assms by (simp add: link_success_blobs_def system_initial_def sip_initial_def initial_sip_state_def)

lemma success_origin:
  assumes guarantee: "system_guarantee sys" and init: "link_records_init sys" and held_ok: "link_held_ok sys"
    and chain: "link_shard_chain sys"
    and step: "system_step participants sys sys'"
    and member': "entry' \<in> set (entries (system_sip sys'))"
    and success: "shards entry' key = Some (Shard_Snapshot_Status.Shard_success shard_gen)"
  shows "\<exists>entry \<in> set (entries (system_sip sys)). snapshot entry = snapshot entry'
                                                  \<and> ((\<exists>old_gen. shards entry key = Some (Shard_Snapshot_Status.Shard_success old_gen))
                                                     \<or> (\<exists>index shard new history. key = (index, shard)
                                                                                  \<and> system_shard sys key = Some (Report_result
                                                                                                                     (snapshot entry)
                                                                                                                     index
                                                                                                                     shard
                                                                                                                     new
                                                                                                                     history)))"
proof -
  let ?store = "system_store (system_common sys)"
  from guarantee have sip_g: "sip_guarantee (system_sip sys) ()" by (simp add: system_guarantee_def)
  then have queued: "executing_queued (system_sip sys)" by (simp add: sip_guarantee_def)
  from chain have chain_key: "\<And>key. shard_chain_ok ?store key (repository_shard_generations (system_sip sys) key) (entries (system_sip sys))"
    unfolding link_shard_chain_def by metis
  have held_present: "\<And>key shard_gen. shard_held (system_sip sys) key shard_gen
                        \<Longrightarrow> generation_entries ?store key shard_gen \<noteq> None"
    by (rule shard_held_present[OF held_ok])
  from system_step_shard_sip[OF step] show ?thesis
  proof (elim disjE)
    assume "system_shard sys' = system_shard sys
            \<and> (system_sip sys' = system_sip sys
               \<or> (\<exists>event. sip_step (system_sip sys) event (system_sip sys')
                          \<and> (\<forall>result. event \<noteq> Some (Receive_shard_result result))))"
    then show ?thesis
    proof (elim conjE disjE)
      assume "system_sip sys' = system_sip sys"
      with member' success show ?thesis by auto
    next
      assume "\<exists>event. sip_step (system_sip sys) event (system_sip sys')
                      \<and> (\<forall>result. event \<noteq> Some (Receive_shard_result result))"
      then obtain event where "sip_step (system_sip sys) event (system_sip sys')"
        and "\<forall>result. event \<noteq> Some (Receive_shard_result result)" by blast
      from sip_step_chain[OF this allI[OF chain_key] allI[OF allI[OF impI[OF held_present]]] queued]
      have facts: "chain_facts ?store (system_sip sys) (system_sip sys')" .
      from facts member' success show ?thesis unfolding chain_facts_def by blast
    qed
  next
    assume "\<exists>event shard_after shared_after.
              shard_snapshotter_step
                  (system_shard sys)
                  (shard_view (system_common sys))
                  event
                  shard_after
                  shared_after
              \<and> system_shard sys' = shard_after
              \<and> ((event = None \<and> system_sip sys' = system_sip sys)
                 \<or> (\<exists>result. event = Some result
                             \<and> sip_step
                                   (system_sip sys)
                                   (Some (Receive_shard_result result))
                                   (system_sip sys')))"
    then obtain event shard_after shared_after where
      sstep: "shard_snapshotter_step
                  (system_shard sys)
                  (shard_view (system_common sys))
                  event
                  shard_after
                  shared_after"
      and rest: "(event = None \<and> system_sip sys' = system_sip sys)
                 \<or> (\<exists>result. event = Some result
                             \<and> sip_step
                                   (system_sip sys)
                                   (Some (Receive_shard_result result))
                                   (system_sip sys'))"
      by blast
    from rest show ?thesis
    proof
      assume "event = None \<and> system_sip sys' = system_sip sys"
      with member' success show ?thesis by auto
    next
      assume "\<exists>result. event = Some result
                       \<and> sip_step
                             (system_sip sys)
                             (Some (Receive_shard_result result))
                             (system_sip sys')"
      then obtain result where event: "event = Some result"
        and sstep_sip: "sip_step
                            (system_sip sys)
                            (Some (Receive_shard_result result))
                            (system_sip sys')" by blast
      from sstep event have "shard_snapshotter_step
                                 (system_shard sys)
                                 (shard_view (system_common sys))
                                 (Some result)
                                 shard_after
                                 shared_after"
        by simp
      from shard_result_report[OF this] obtain snapshot_id index shard new history where
        result: "result = Shard_snapshot_result
                              snapshot_id
                              index
                              shard
                              (Shard_snapshot_success (Shard_generation new))"
        and reported: "system_shard sys (index, shard) = Some (Report_result
                                                                   snapshot_id
                                                                   index
                                                                   shard
                                                                   new
                                                                   history)" by auto
      from sstep_sip result have sstep_sip': "sip_step
                                                  (system_sip sys)
                                                  (Some (Receive_shard_result (Shard_snapshot_result
                                                                                   snapshot_id
                                                                                   index
                                                                                   shard
                                                                                   (Shard_snapshot_success (Shard_generation new)))))
                                                  (system_sip sys')" by simp
      from sstep_sip' show ?thesis
      proof (cases rule: sip_step.cases)
        case (update_shard_snapshot_status before entry after previous)
        have new_entries: "entries (system_sip sys') = before @ entry\<lparr>shards := (shards entry)((index, shard) \<mapsto> Shard_Snapshot_Status.Shard_success (Shard_generation new))\<rparr>
                       # hand_over_shard (index, shard) (Shard_generation new) after"
          using update_shard_snapshot_status by simp
        have entries_eq: "entries (system_sip sys) = before @ entry # after"
          and entry_snapshot: "snapshot entry = snapshot_id" using update_shard_snapshot_status by simp_all
        from member' new_entries consider (before_entry) "entry' \<in> set before"
          | (the_entry) "entry' = entry\<lparr>shards := (shards entry)((index, shard) \<mapsto> Shard_Snapshot_Status.Shard_success (Shard_generation new))\<rparr>"
          | (after_entry) "entry' \<in> set (hand_over_shard (index, shard) (Shard_generation new) after)" by auto
        then show ?thesis
        proof cases
          case before_entry
          with entries_eq success show ?thesis by (intro bexI[of _ entry']) auto
        next
          case after_entry
          from hand_over_shard_origin[OF after_entry success]
          obtain old where
            "old \<in> set after" "snapshot old = snapshot entry'" "shards old key = Some (Shard_Snapshot_Status.Shard_success shard_gen)" by blast
          with entries_eq show ?thesis by (intro bexI[of _ old]) auto
        next
          case the_entry
          show ?thesis
          proof (cases "key = (index, shard)")
            case True
            with the_entry entry_snapshot reported entries_eq
            show ?thesis
              by (intro bexI[of _ entry]) auto
          next
            case False
            with the_entry success entries_eq show ?thesis by (intro bexI[of _ entry]) auto
          qed
        qed
      qed
    qed
  qed
qed

lemma link_success_blobs_step:
  assumes guarantee: "system_guarantee sys" and init: "link_records_init sys" and held_ok: "link_held_ok sys"
    and chain: "link_shard_chain sys" and fresh: "live_fresh_snapshots sys"
    and success_blobs: "link_success_blobs sys"
    and step: "system_step participants sys sys'"
  shows "link_success_blobs sys'"
  unfolding link_success_blobs_def
proof (intro ballI allI impI)
  fix entry' index shard shard_gen
  assume member': "entry' \<in> set (entries (system_sip sys'))"
    and success: "shards entry' (index, shard) = Some (Shard_Snapshot_Status.Shard_success shard_gen)"
  let ?name = "Shard_snapshot_blob index shard (snapshot entry')"
  from success_origin[OF guarantee init held_ok chain step member' success]
  obtain entry where
    member: "entry \<in> set (entries (system_sip sys))" and named: "snapshot entry = snapshot entry'"
    and origin: "(\<exists>old_gen. shards entry (index, shard) = Some (Shard_Snapshot_Status.Shard_success old_gen))
                 \<or> (\<exists>index' shard' new history. (index, shard) = (index', shard')
                                                \<and> system_shard sys (index, shard) = Some (Report_result
                                                                                              (snapshot entry)
                                                                                              index'
                                                                                              shard'
                                                                                              new
                                                                                              history))"
    by blast
  have present: "\<exists>files. system_store (system_common sys) ?name = Some (Shard_snapshot_content files)"
    using origin
  proof
    assume "\<exists>old_gen. shards entry (index, shard) = Some (Shard_Snapshot_Status.Shard_success old_gen)"
    then show ?thesis
      using success_blobs[unfolded link_success_blobs_def] member named by (auto simp: named[symmetric])
  next
    assume "\<exists>index' shard' new history. (index, shard) = (index', shard')
                                        \<and> system_shard sys (index, shard) = Some (Report_result
                                                                                      (snapshot entry)
                                                                                      index'
                                                                                      shard'
                                                                                      new
                                                                                      history)"
    then obtain new history where reported: "system_shard sys (index, shard) = Some (Report_result
                                                                                         (snapshot entry)
                                                                                         index
                                                                                         shard
                                                                                         new
                                                                                         history)"
      by auto
    from guarantee have shard_g: "shard_guarantee (system_shard sys) (shard_view (system_common sys))"
      by (simp add: system_guarantee_def)
    from shard_guarantee_sound[OF shard_g reported]
    have "record_entries_agree (system_store (system_common sys)) (Report_result
                                                                       (snapshot entry)
                                                                       index
                                                                       shard
                                                                       new
                                                                       history)"
      by (simp add: shard_record_sound_def shard_view_def)
    then show ?thesis using named by auto
  qed
  then obtain files where old: "system_store (system_common sys) ?name = Some (Shard_snapshot_content files)" by blast
  from system_step_store_removed[OF guarantee step]
  show "\<exists>files. system_store (system_common sys') ?name = Some (Shard_snapshot_content files)"
  proof
    assume "store_extends (system_store (system_common sys)) (system_store (system_common sys'))"
    with old show ?thesis by (auto simp: store_extends_def)
  next
    assume "\<exists>removed key removal_entry.
               removal_records (system_removal sys) key = Some removal_entry
               \<and> removed \<in> removal_blobs_left removal_entry
               \<and> removed \<notin> system_protected (removal_shared_of sys)
               \<and> system_store (system_common sys') = (system_store (system_common sys))(removed := None)"
    then obtain removed key removal_entry where in_records: "removal_records (system_removal sys) key = Some removal_entry"
      and left: "removed \<in> removal_blobs_left removal_entry"
      and store': "system_store (system_common sys') = (system_store (system_common sys))(removed := None)" by blast
    have "removed \<noteq> ?name"
    proof
      assume same: "removed = ?name"
      from in_records have in_ran: "removal_entry \<in> ran (removal_records (system_removal sys))" by (auto simp: ran_def)
      from left have "removed \<in> removal_record_blobs removal_entry" by (simp add: removal_record_blobs_def)
      with fresh[unfolded live_fresh_snapshots_def, rule_format, OF in_ran]
      have "snapshot entry \<notin> entry_snapshots (system_sip sys)"
        using same named by (auto simp: blob_derived_snapshot_def)
      with member show False by (auto simp: entry_snapshots_def)
    qed
    with store' old show ?thesis by simp
  qed
qed

subsection \<open>The live set\<close>

text \<open>
  The live set: the clauses of the live set before the shard chain (@{const live_set_held}), the
  chain of the shard generations along the master's entries and the presence of the shard-level
  blobs of the successes of the entries.
\<close>

definition live_set :: "system \<Rightarrow> bool"
  where "live_set sys = (live_set_held sys \<and> link_shard_chain sys \<and> link_success_blobs sys)"

lemma live_set_initial:
  assumes "system_initial sys"
  shows "live_set sys"
  using assms
  by (simp add: live_set_def live_set_held_initial link_shard_chain_initial link_success_blobs_initial)

end
