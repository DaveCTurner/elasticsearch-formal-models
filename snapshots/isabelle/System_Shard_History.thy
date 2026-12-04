theory System_Shard_History
  imports System_Shard_Chain_Master
begin

section \<open>The chain across a step of the system\<close>

text \<open>
  The chain of the shard generations under a step of the system (link_shard_chain_step), and what the chain gives a finalize: the shard-level blob lists only files of the generation they name.
\<close>

lemma generation_stays_present:
  assumes guarantee: "system_guarantee sys" and step: "system_step participants sys sys'"
    and present: "generation_entries (system_store (system_common sys)) key shard_gen \<noteq> None"
  shows "generation_stays
             (system_store (system_common sys))
             (system_store (system_common sys'))
             key
             shard_gen"
proof (cases shard_gen)
  case New_shard_generation
  then show ?thesis by (simp add: generation_stays_def generation_entries_def)
next
  case (Shard_generation uuid)
  let ?name = "Shard_generation_blob (fst key) (snd key) uuid"
  from present Shard_generation obtain listing_old where
    old: "system_store (system_common sys) ?name = Some (Shard_generation_content listing_old)"
    by (auto simp: generation_entries_def split: option.splits blob_content.splits)
  from system_step_store(1)[OF guarantee step] old
  have "system_store (system_common sys') ?name = Some (Shard_generation_content listing_old)
        \<or> system_store (system_common sys') ?name = None" by auto
  then show ?thesis using old Shard_generation by (auto simp: generation_stays_def generation_entries_def)
qed

lemma chain_transfer:
  assumes guarantee: "system_guarantee sys" and step: "system_step participants sys sys'"
    and ok: "shard_chain_ok (system_store (system_common sys)) key current entry_list"
    and current_present: "generation_entries (system_store (system_common sys)) key current \<noteq> None"
    and gens: "\<And>entry shard_gen. entry \<in> set entry_list
                 \<Longrightarrow> shards entry key = Some (Shard_Snapshot_Status.Shard_success shard_gen)
                 \<Longrightarrow> generation_entries (system_store (system_common sys)) key shard_gen \<noteq> None
                   \<and> snapshot_blob_stays
                         (system_store (system_common sys))
                         (system_store (system_common sys'))
                         key
                         entry"
  shows "shard_chain_ok (system_store (system_common sys')) key current entry_list"
  by (rule shard_chain_ok_mono[OF ok generation_stays_present[OF guarantee step current_present]])
     (use gens generation_stays_present[OF guarantee step] in blast)

lemma shard_held_present:
  assumes "link_held_ok sys" and "shard_held (system_sip sys) key shard_gen"
  shows "generation_entries (system_store (system_common sys)) key shard_gen \<noteq> None"
proof (cases shard_gen)
  case New_shard_generation
  then show ?thesis by (simp add: generation_entries_def)
next
  case (Shard_generation uuid)
  obtain index shard where key: "key = (index, shard)" by (cases key)
  from assms Shard_generation key have "shard_generation_blob_ok
                                            (system_store (system_common sys))
                                            index
                                            shard
                                            uuid"
    by (auto simp: link_held_ok_def held_generation_def)
  then show ?thesis using Shard_generation key
    by (auto simp: shard_generation_blob_ok_def generation_entries_def)
qed

lemma shard_result_report:
  assumes "shard_snapshotter_step records shared (Some result) records' shared'"
    and "\<forall>snapshot_id index shard. result \<noteq> Shard_snapshot_result
                                                snapshot_id
                                                index
                                                shard
                                                Shard_snapshot_failure"
  shows "\<exists>snapshot_id index shard new history.
           result = Shard_snapshot_result
                        snapshot_id
                        index
                        shard
                        (Shard_snapshot_success (Shard_generation new))
           \<and> records (index, shard) = Some (Report_result snapshot_id index shard new history)
           \<and> shard_store shared' = shard_store shared"
  using assms
  unfolding shard_snapshotter_step_def report_shard_result_def
  by (auto simp: start_shard_snapshot_def read_shard_generation_blob_def write_generation_blob_def
        upload_data_blob_def write_shard_level_snapshot_blob_def)

lemma link_shard_chain_step:
  assumes guarantee: "system_guarantee sys" and init: "link_records_init sys" and held_ok: "link_held_ok sys"
    and chain: "link_shard_chain sys"
    and step: "system_step participants sys sys'"
  shows "link_shard_chain sys'"
proof -
  let ?store = "system_store (system_common sys)"
  from guarantee have sip_g: "sip_guarantee (system_sip sys) ()" by (simp add: system_guarantee_def)
  then have queued: "executing_queued (system_sip sys)" by (simp add: sip_guarantee_def)
  from chain have chain_key: "\<And>key. shard_chain_ok ?store key (repository_shard_generations (system_sip sys) key) (entries (system_sip sys))"
    using chain unfolding link_shard_chain_def by metis
  have held_present: "\<And>key shard_gen. shard_held (system_sip sys) key shard_gen
                        \<Longrightarrow> generation_entries ?store key shard_gen \<noteq> None"
    by (rule shard_held_present[OF held_ok])
  have blob_stays: "\<And>old key shard_gen (entry :: snapshot_entry). old \<in> set (entries (system_sip sys))
      \<Longrightarrow> shards old key = Some (Shard_Snapshot_Status.Shard_success shard_gen)
      \<Longrightarrow> snapshot entry = snapshot old
      \<Longrightarrow> snapshot_blob_stays ?store (system_store (system_common sys')) key entry"
  proof -
    fix old key shard_gen and entry :: snapshot_entry
    assume "old \<in> set (entries (system_sip sys))" and "shards old key = Some (Shard_Snapshot_Status.Shard_success shard_gen)"
      and same: "snapshot entry = snapshot old"
    obtain index shard where key: "key = (index, shard)" by (cases key)
    from system_step_snapshot_blob_stays[OF guarantee init step \<open>old \<in> _\<close>] \<open>shards old key = _\<close> key
    have "snapshot_blob_stays ?store (system_store (system_common sys')) key old" by simp
    with same show "snapshot_blob_stays ?store (system_store (system_common sys')) key entry"
      by (simp add: snapshot_blob_stays_def)
  qed
  have held_of: "\<And>old key shard_gen. old \<in> set (entries (system_sip sys))
      \<Longrightarrow> shards old key = Some (Shard_Snapshot_Status.Shard_success shard_gen)
      \<Longrightarrow> shard_held (system_sip sys) key shard_gen"
    unfolding shard_held_def by (intro disjI2 bexI) simp_all
  have held_cur: "\<And>key. shard_held
                            (system_sip sys)
                            key
                            (repository_shard_generations (system_sip sys) key)"
    by (simp add: shard_held_def)
  have unchanged_sip: "same_except_slot (system_sip sys) (system_sip sys') \<Longrightarrow> link_shard_chain sys'"
    unfolding link_shard_chain_def
  proof (intro allI)
    fix key
    assume same: "same_except_slot (system_sip sys) (system_sip sys')"
    then have same_entries: "entries (system_sip sys') = entries (system_sip sys)"
      and same_generations: "repository_shard_generations (system_sip sys') = repository_shard_generations (system_sip sys)"
      by (simp_all add: same_except_slot_def)
    show "shard_chain_ok
              (system_store (system_common sys'))
              key
              (repository_shard_generations (system_sip sys') key)
              (entries (system_sip sys'))"
      unfolding same_entries same_generations
    proof (rule chain_transfer[OF guarantee step chain_key])
      show "generation_entries ?store key (repository_shard_generations (system_sip sys) key) \<noteq> None"
        by (rule held_present[OF held_cur])
    next
      fix entry shard_gen
      assume member: "entry \<in> set (entries (system_sip sys))"
        and success: "shards entry key = Some (Shard_Snapshot_Status.Shard_success shard_gen)"
      show "generation_entries ?store key shard_gen \<noteq> None
            \<and> snapshot_blob_stays ?store (system_store (system_common sys')) key entry"
        using held_present[OF held_of[OF member success]] blob_stays[OF member success refl] by simp
    qed
  qed
  have by_facts: "\<And>state'. chain_facts ?store (system_sip sys) state'
      \<Longrightarrow> system_sip sys' = state'
      \<Longrightarrow> link_shard_chain sys'"
  proof -
    fix state'
    assume facts: "chain_facts ?store (system_sip sys) state'" and same: "system_sip sys' = state'"
    from facts show "link_shard_chain sys'"
      unfolding chain_facts_def link_shard_chain_def same
    proof
      assume "\<forall>entry \<in> set (entries state'). \<forall>key shard_gen.
                 shards entry key \<noteq> Some (Shard_Snapshot_Status.Shard_success shard_gen)"
      then show "\<forall>key. shard_chain_ok
                           (system_store (system_common sys'))
                           key
                           (repository_shard_generations state' key)
                           (entries state')"
        by (auto intro: shard_chain_ok_no_success)
    next
      assume "(\<forall>key. shard_chain_ok ?store key (repository_shard_generations state' key) (entries state'))
              \<and> (\<forall>entry key shard_gen. entry \<in> set (entries state')
                   \<longrightarrow> shards entry key = Some (Shard_Snapshot_Status.Shard_success shard_gen)
                   \<longrightarrow> (\<exists>old \<in> set (entries (system_sip sys)). snapshot old = snapshot entry
                                                             \<and> (\<exists>old_gen. shards old key = Some (Shard_Snapshot_Status.Shard_success old_gen)))
                     \<and> shard_held (system_sip sys) key shard_gen)
              \<and> (\<forall>key. shard_held (system_sip sys) key (repository_shard_generations state' key))"
      then obtain ok origin held where ok: "\<forall>key. shard_chain_ok ?store key (repository_shard_generations state' key) (entries state')"
        and origin: "\<forall>entry key shard_gen. entry \<in> set (entries state')
                   \<longrightarrow> shards entry key = Some (Shard_Snapshot_Status.Shard_success shard_gen)
                   \<longrightarrow> (\<exists>old \<in> set (entries (system_sip sys)). snapshot old = snapshot entry
                                                             \<and> (\<exists>old_gen. shards old key = Some (Shard_Snapshot_Status.Shard_success old_gen)))
                     \<and> shard_held (system_sip sys) key shard_gen"
        and held: "\<forall>key. shard_held (system_sip sys) key (repository_shard_generations state' key)" by blast
      show "\<forall>key. shard_chain_ok
                      (system_store (system_common sys'))
                      key
                      (repository_shard_generations state' key)
                      (entries state')"
      proof
        fix key
        show "shard_chain_ok
                  (system_store (system_common sys'))
                  key
                  (repository_shard_generations state' key)
                  (entries state')"
        proof (rule chain_transfer[OF guarantee step ok[rule_format] held_present[OF held[rule_format]]])
          fix entry shard_gen
          assume member: "entry \<in> set (entries state')"
            and success: "shards entry key = Some (Shard_Snapshot_Status.Shard_success shard_gen)"
          from origin[rule_format, OF member success]
          obtain old old_gen where
            old: "old \<in> set (entries (system_sip sys))" "snapshot old = snapshot entry"
            "shards old key = Some (Shard_Snapshot_Status.Shard_success old_gen)"
            and held_gen: "shard_held (system_sip sys) key shard_gen" by blast
          show "generation_entries ?store key shard_gen \<noteq> None
                \<and> snapshot_blob_stays ?store (system_store (system_common sys')) key entry"
            using held_present[OF held_gen] blob_stays[OF old(1) old(3) old(2)[symmetric]] by simp
        qed
      qed
    qed
  qed
  from system_step_shard_sip[OF step] show ?thesis
  proof (elim disjE)
    assume "system_restart sys sys' \<and> system_shard sys' = system_shard sys"
    then show ?thesis by (simp add: link_shard_chain_def)
  next
    assume "system_shard sys' = system_shard sys
            \<and> (same_except_slot (system_sip sys) (system_sip sys')
               \<or> (\<exists>event. sip_step (system_sip sys) event (system_sip sys')
                          \<and> (\<forall>result. event \<noteq> Some (Receive_shard_result result))))"
    then show ?thesis
    proof (elim conjE disjE)
      assume "same_except_slot (system_sip sys) (system_sip sys')"
      then show ?thesis by (rule unchanged_sip)
    next
      assume "\<exists>event. sip_step (system_sip sys) event (system_sip sys')
                      \<and> (\<forall>result. event \<noteq> Some (Receive_shard_result result))"
      then obtain event where step_event: "sip_step (system_sip sys) event (system_sip sys')"
        and not_result: "\<forall>result. event \<noteq> Some (Receive_shard_result result)" by blast
      have not_success: "\<forall>snapshot_id index shard generation. event \<noteq> Some (Receive_shard_result
          (Shard_snapshot_result snapshot_id index shard (Shard_snapshot_success generation)))"
        using not_result by blast
      from sip_step_chain[OF step_event not_success allI[OF chain_key] allI[OF allI[OF impI[OF held_present]]] queued]
      have facts: "chain_facts ?store (system_sip sys) (system_sip sys')" .
      show ?thesis by (rule by_facts[OF facts refl])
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
      then show ?thesis by (auto intro: unchanged_sip)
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
      from sstep event have sstep_some: "shard_snapshotter_step
                                             (system_shard sys)
                                             (shard_view (system_common sys))
                                             (Some result)
                                             shard_after
                                             shared_after"
        by simp
      show ?thesis
      proof (cases "\<exists>snapshot_id index shard. result = Shard_snapshot_result
                                                           snapshot_id
                                                           index
                                                           shard
                                                           Shard_snapshot_failure")
      case True
      then obtain failed_snapshot failed_index failed_shard where
        failure: "result = Shard_snapshot_result
                               failed_snapshot
                               failed_index
                               failed_shard
                               Shard_snapshot_failure" by blast
      have not_success: "\<forall>snapshot_id index shard generation. Some (Receive_shard_result result) \<noteq> Some (Receive_shard_result
          (Shard_snapshot_result snapshot_id index shard (Shard_snapshot_success generation)))"
        using failure by simp
      from sip_step_chain[OF sstep_sip not_success allI[OF chain_key] allI[OF allI[OF impI[OF held_present]]] queued]
      have facts: "chain_facts ?store (system_sip sys) (system_sip sys')" .
      show ?thesis by (rule by_facts[OF facts refl])
      next
      case False
      then have nonfailure: "\<forall>snapshot_id index shard. result \<noteq> Shard_snapshot_result
                                                                    snapshot_id
                                                                    index
                                                                    shard
                                                                    Shard_snapshot_failure"
        by blast
      from shard_result_report[OF sstep_some nonfailure]
      obtain snapshot_id index shard new history where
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
      from shard_chain_ok_report[OF guarantee init chain reported sstep_sip']
      have ok: "\<forall>key. shard_chain_ok ?store key (repository_shard_generations (system_sip sys') key) (entries (system_sip sys'))" .
      from guarantee have shard_g: "shard_guarantee (system_shard sys) (shard_view (system_common sys))"
        by (simp add: system_guarantee_def)
      from shard_guarantee_sound[OF shard_g reported]
      have "record_entries_agree ?store (Report_result snapshot_id index shard new history)"
        by (simp add: shard_record_sound_def shard_view_def)
      then obtain listing files where
        generation: "?store (Shard_generation_blob index shard new) = Some (Shard_generation_content listing)"
        and snap_blob: "?store (Shard_snapshot_blob index shard snapshot_id) = Some (Shard_snapshot_content files)" by auto
      from sstep_sip' show ?thesis
      proof (cases rule: sip_step.cases)
        case (update_shard_snapshot_status before entry after previous)
        have new_entries: "entries (system_sip sys') = before @ entry\<lparr>shards := (shards entry)((index, shard) \<mapsto> Shard_Snapshot_Status.Shard_success (Shard_generation new))\<rparr>
                       # hand_over_shard (index, shard) (Shard_generation new) after"
          using update_shard_snapshot_status by simp
        have copy: "repository_shard_generations (system_sip sys') = repository_shard_generations (system_sip sys)"
          using update_shard_snapshot_status by simp
        have entries_eq: "entries (system_sip sys) = before @ entry # after"
          and entry_snapshot: "snapshot entry = snapshot_id" using update_shard_snapshot_status by simp_all
        show ?thesis unfolding link_shard_chain_def
        proof
          fix key
          show "shard_chain_ok
                    (system_store (system_common sys'))
                    key
                    (repository_shard_generations (system_sip sys') key)
                    (entries (system_sip sys'))"
          proof (rule chain_transfer[OF guarantee step ok[rule_format]])
            show "generation_entries ?store key (repository_shard_generations (system_sip sys') key) \<noteq> None"
              by (rule held_present) (simp add: copy shard_held_def)
          next
            fix entry' shard_gen
            assume member: "entry' \<in> set (entries (system_sip sys'))"
              and success: "shards entry' key = Some (Shard_Snapshot_Status.Shard_success shard_gen)"
            from member new_entries consider (before_entry) "entry' \<in> set before"
              | (the_entry) "entry' = entry\<lparr>shards := (shards entry)((index, shard) \<mapsto> Shard_Snapshot_Status.Shard_success (Shard_generation new))\<rparr>"
              | (after_entry) "entry' \<in> set (hand_over_shard
                                                 (index, shard)
                                                 (Shard_generation new)
                                                 after)" by auto
            then show "generation_entries ?store key shard_gen \<noteq> None
                       \<and> snapshot_blob_stays ?store (system_store (system_common sys')) key entry'"
            proof cases
              case before_entry
              with entries_eq have old: "entry' \<in> set (entries (system_sip sys))" by simp
              have "shard_held (system_sip sys) key shard_gen" using old success unfolding shard_held_def by blast
              with held_present blob_stays[OF old success]
              show ?thesis by simp
            next
              case after_entry
              from hand_over_shard_origin[OF after_entry success]
              obtain old where
                "old \<in> set after" "snapshot old = snapshot entry'" "shards old key = Some (Shard_Snapshot_Status.Shard_success shard_gen)" by blast
              with entries_eq have old_member: "old \<in> set (entries (system_sip sys))" by simp
              have "shard_held (system_sip sys) key shard_gen"
                using old_member \<open>shards old key = _\<close> unfolding shard_held_def by blast
              with held_present blob_stays[OF old_member \<open>shards old key = _\<close> \<open>snapshot old = _\<close>[symmetric]]
              show ?thesis by simp
            next
              case the_entry
              show ?thesis
              proof (cases "key = (index, shard)")
                case True
                with the_entry success have gen: "shard_gen = Shard_generation new" by simp
                from the_entry entry_snapshot have named: "snapshot entry' = snapshot_id" by simp
                have present: "generation_entries ?store key shard_gen \<noteq> None"
                  using gen True generation by (simp add: generation_entries_def)
                have "snapshot_blob_stays ?store (system_store (system_common sys')) key entry'"
                  unfolding snapshot_blob_stays_def
                proof (intro allI impI)
                  fix files'
                  assume "system_store (system_common sys') (Shard_snapshot_blob
                                                                 (fst key)
                                                                 (snd key)
                                                                 (snapshot entry'))
                          =
                           Some (Shard_snapshot_content files')"
                  with True named have new_present: "system_store (system_common sys') (Shard_snapshot_blob
                                                                                            index
                                                                                            shard
                                                                                            snapshot_id)
                                                     =
                                                      Some (Shard_snapshot_content files')" by simp
                  from system_step_store(1)[OF guarantee step] snap_blob
                  have "system_store (system_common sys') (Shard_snapshot_blob
                                                               index
                                                               shard
                                                               snapshot_id)
                        =
                         Some (Shard_snapshot_content files)
                        \<or> system_store (system_common sys') (Shard_snapshot_blob
                                                                 index
                                                                 shard
                                                                 snapshot_id)
                          =
                           None" by auto
                  with new_present snap_blob True named
                  show "?store (Shard_snapshot_blob (fst key) (snd key) (snapshot entry'))
                            = Some (Shard_snapshot_content files')" by auto
                qed
                with present show ?thesis by simp
              next
                case False
                with the_entry success have old_success: "shards entry key = Some (Shard_Snapshot_Status.Shard_success shard_gen)" by simp
                from entries_eq have old: "entry \<in> set (entries (system_sip sys))" by simp
                have "shard_held (system_sip sys) key shard_gen" using old old_success unfolding shard_held_def by blast
                with held_present blob_stays[OF old old_success] the_entry
                show ?thesis by simp
              qed
            qed
          qed
        qed
      qed
      qed
    qed
  qed
qed

lemma link_shard_chain_initial:
  assumes "system_initial sys"
  shows "link_shard_chain sys"
  using assms by (simp add: link_shard_chain_def system_initial_def sip_initial_def initial_sip_state_def)

subsection \<open>What the chain gives a finalize: the shard-level blob lists only files of the generation it names\<close>

lemma shard_chain_ok_member:
  assumes "shard_chain_ok store key current entry_list" and "entry \<in> set entry_list"
    and "shards entry key = Some (Shard_Snapshot_Status.Shard_success shard_gen)"
  shows "success_files store key entry shard_gen"
  using assms
  by (induction entry_list arbitrary: current)
     (auto split: option.splits Shard_Snapshot_Status.shard_snapshot_status.splits)

text \<open>
  The results of a completed entry are covered: the data blobs of the shard-level
  @{text "snap-"} blob of each are among those of the shard generation blob it names. So the start of a
  finalize needs no guard for it: it follows from
  the chain (the files of the snapshot are included in its entry of the generation blob) and from
  K1 (the generation blob is present).
\<close>

lemma chain_covered:
  assumes chain: "link_shard_chain sys" and held_ok: "link_held_ok sys"
    and member: "entry \<in> set (entries (system_sip sys))"
  shows "finalize_results_covered
             (system_store (system_common sys))
             (snapshot entry)
             (entry_shard_results entry)"
  unfolding finalize_results_covered_def
proof (intro allI impI)
  fix index shard generation
  assume result: "entry_shard_results entry (index, shard) = Some generation"
  then have success: "shards entry (index, shard) = Some (Shard_Snapshot_Status.Shard_success generation)"
    by (auto simp: entry_shard_results_def split: option.splits Shard_Snapshot_Status.shard_snapshot_status.splits)
  have ok: "shard_chain_ok
                (system_store (system_common sys))
                (index, shard)
                (repository_shard_generations (system_sip sys) (index, shard))
                (entries (system_sip sys))"
    using chain unfolding link_shard_chain_def by metis
  from shard_chain_ok_member[OF ok member success]
  have files_ok: "success_files (system_store (system_common sys)) (index, shard) entry generation" .
  then obtain uuid where named: "generation = Shard_generation uuid" unfolding success_files_def by blast
  have held: "shard_held (system_sip sys) (index, shard) generation"
    unfolding shard_held_def using member success by (intro disjI2 bexI[of _ entry]) simp_all
  from held_ok held named have "shard_generation_blob_ok
                                    (system_store (system_common sys))
                                    index
                                    shard
                                    uuid"
    by (auto simp: link_held_ok_def held_generation_def)
  then obtain listing where blob: "system_store (system_common sys) (Shard_generation_blob
                                                                         index
                                                                         shard
                                                                         uuid)
                                   =
                                    Some (Shard_generation_content listing)"
    by (auto simp: shard_generation_blob_ok_def)
  show "\<exists>uuid. generation = Shard_generation uuid
               \<and> blob_children (system_store (system_common sys)) (Shard_snapshot_blob
                                                                       index
                                                                       shard
                                                                       (snapshot entry))
                   \<subseteq> blob_children (system_store (system_common sys)) (Shard_generation_blob
                                                                           index
                                                                           shard
                                                                           uuid)"
  proof (intro exI conjI)
    show "generation = Shard_generation uuid" by (rule named)
    show "blob_children (system_store (system_common sys)) (Shard_snapshot_blob
                                                                index
                                                                shard
                                                                (snapshot entry))
          \<subseteq> blob_children (system_store (system_common sys)) (Shard_generation_blob index shard uuid)"
    proof (cases "system_store (system_common sys) (Shard_snapshot_blob index shard (snapshot entry))")
      case None
      then show ?thesis by (simp add: blob_children_def)
    next
      case (Some content)
      show ?thesis
      proof (cases content)
        case (Shard_snapshot_content files)
        with Some files_ok blob named have "entry_includes
                                                listing
                                                (snapshot_name_of (snapshot entry))
                                                files"
          unfolding success_files_def by (simp add: generation_entries_def)
        then have "files \<subseteq> listed_files listing" by (rule entry_includes_listed)
        with Some Shard_snapshot_content blob show ?thesis
          by (auto simp: blob_children_def stored_data_blobs_def)
      qed (use Some blob in \<open>simp_all add: blob_children_def\<close>)
    qed
  qed
qed

end
