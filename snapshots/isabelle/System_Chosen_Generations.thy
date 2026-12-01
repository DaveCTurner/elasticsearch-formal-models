theory System_Chosen_Generations
  imports System_Chosen_Generations_Flight
begin

section \<open>The link\<close>

text \<open>
  The link that every generation of the data, the finalize and the delete has a chosen uuid holds under every step, and the live set.
\<close>

text \<open>
  The generations the entries, the master's copy, the stored data, the finalize and the delete
  hold are used generations, and the successes of each shard are in the order that makes a
  generation reported afresh differ from all of them. The clause on the entries and the master's
  copy is @{const generations_fresh} for the used generations.
\<close>

definition link_generations_chosen :: "system \<Rightarrow> bool"
  where "link_generations_chosen sys =
    (generations_fresh (used_generations sys) (system_sip sys)
     \<and> news_distinct sys
     \<and> (\<forall>root_generation data. repository_data_at (system_store (system_common sys)) root_generation = Some data
          \<longrightarrow> data_generations_used (used_generations sys) data)
     \<and> finalize_generations_used (used_generations sys) (system_finalize sys)
     \<and> delete_generations_used (used_generations sys) (system_delete sys)
     \<and> (\<forall>root_generation data. (root_generation, data) \<in> root_inflight (system_root sys)
          \<longrightarrow> data_generations_used (used_generations sys) data))"

lemma link_generations_chosen_initial:
  assumes "system_initial sys"
  shows "link_generations_chosen sys"
proof -
  from assms have sip: "system_sip sys = initial_sip_state" and records: "system_shard sys = Map.empty"
    and store: "system_store (system_common sys) = Map.empty"
    and "system_finalize sys = None" "system_delete sys = None" "root_inflight (system_root sys) = {}"
    by (simp_all add: system_initial_def sip_initial_def shard_initial_def shard_view_def finalizer_initial_def
        delete_initial_def root_initial_def)
  then show ?thesis
    by (simp add: link_generations_chosen_def generations_fresh_def success_chain_ordered_def generations_used_def
        news_distinct_def news_of_def initial_sip_state_def used_generations_def finalize_generations_used_def
        delete_generations_used_def repository_data_at_def data_generations_used_empty)
qed

text \<open>
  After a restart there is no entry, and the master's copy of a shard's generation is the copy it had
  or a success of the entries it had, so it is among the used generations.
\<close>

lemma restart_copy_used:
  assumes "generations_used used state"
  shows "restart_copy state key \<in> used"
proof -
  from assms[unfolded generations_used_def] have copy: "repository_shard_generations state key \<in> used"
    and successes: "\<And>generation. Shard_Snapshot_Status.Shard_success generation \<in> set (chain key (entries state)) \<Longrightarrow> generation \<in> used"
    by blast+
  have "restart_copy state key = repository_shard_generations state key
         \<or> (\<exists>generation. Shard_Snapshot_Status.Shard_success generation \<in> set (chain key (entries state))
                         \<and> restart_copy state key = generation)"
    using latest_generation_cases[of "repository_shard_generations state key" "chain key (entries state)"]
    by (simp add: restart_copy_def inflight_generation_def)
  then show ?thesis
  proof (elim disjE exE conjE)
    assume "restart_copy state key = repository_shard_generations state key"
    with copy show ?thesis by simp
  next
    fix generation
    assume "Shard_Snapshot_Status.Shard_success generation \<in> set (chain key (entries state))"
      and "restart_copy state key = generation"
    with successes[of generation] show ?thesis by simp
  qed
qed

lemma generations_fresh_restart:
  assumes "generations_fresh used state" and "used \<subseteq> used'" and "entries state' = []"
    and "repository_shard_generations state' = restart_copy state"
  shows "generations_fresh used' state'"
proof -
  from assms(1) have used: "generations_used used state" by (simp add: generations_fresh_def)
  from restart_copy_used[OF used] assms(2,3,4)
  show ?thesis
    by (auto simp: generations_fresh_def success_chain_ordered_def generations_used_def)
qed

lemma link_generations_chosen_step:
  assumes guarantee: "system_guarantee sys" and link: "link_generations_chosen sys"
    and root_data: "link_root_data sys" and step: "system_step participants sys sys'"
  shows "link_generations_chosen sys'"
proof -
  from link have fresh: "generations_fresh (used_generations sys) (system_sip sys)"
    and distinct: "news_distinct sys"
    and stored: "\<forall>root_generation data. repository_data_at (system_store (system_common sys)) root_generation
                    = Some data \<longrightarrow> data_generations_used (used_generations sys) data"
    and finalize: "finalize_generations_used (used_generations sys) (system_finalize sys)"
    and delete: "delete_generations_used (used_generations sys) (system_delete sys)"
    and flight: "\<forall>root_generation data. (root_generation, data) \<in> root_inflight (system_root sys)
                   \<longrightarrow> data_generations_used (used_generations sys) data"
    by (simp_all add: link_generations_chosen_def)
  note grow = used_generations_grow[OF guarantee distinct step]
  note news = system_step_news[OF guarantee distinct step]
  have stored': "\<forall>root_generation data. repository_data_at (system_store (system_common sys)) root_generation
                    = Some data \<longrightarrow> data_generations_used (used_generations sys') data"
    using stored grow data_generations_used_mono by blast
  have sip': "generations_fresh (used_generations sys') (system_sip sys')"
  proof (cases "restarted sys sys'")
    case True
    from restarted_effects[OF True] grow fresh show ?thesis
      by (intro generations_fresh_restart[OF fresh]) simp_all
  next
    case False
    then have not_restart: "\<not> restarted sys sys'" by simp
  show ?thesis
  proof (cases "same_except_slot (system_sip sys) (system_sip sys')")
    case True
    then have "entries (system_sip sys') = entries (system_sip sys)"
      "repository_shard_generations (system_sip sys') = repository_shard_generations (system_sip sys)"
      by (simp_all add: same_except_slot_def)
    from generations_fresh_same[OF fresh this grow]
    show ?thesis by simp
  next
    case False
    from system_step_sip_generations[OF step False not_restart]
    obtain event where sip_step: "sip_step (system_sip sys) event (system_sip sys')"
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
                                                                           history)
                             \<and> system_shard sys' = (system_shard sys)((index, shard) := None)
                             \<and> chosen_uuids (system_common sys') = chosen_uuids (system_common sys))"
      and deleted: "\<forall>generation new_shard_generations.
           event = Some (Receive_delete_published generation new_shard_generations)
           \<longrightarrow> (\<exists>run rewrite_map new_data.
                  system_delete sys = Some (Delete_Snapshots_Contract.Await_publication
                                                run
                                                rewrite_map
                                                new_data)
                  \<and> new_shard_generations = delete_done_shard_generations new_data)"
      by blast
    from guarantee have "queueing (system_sip sys)" "executing_queued (system_sip sys)"
      by (simp_all add: system_guarantee_def sip_guarantee_def)
    moreover have "\<And>snapshot_id index shard generation.
        event = Some (Receive_shard_result
                        (Shard_snapshot_result
                             snapshot_id
                             index
                             shard
                             (Shard_snapshot_success generation)))
        \<Longrightarrow> generation \<notin> used_generations sys \<and> generation \<in> used_generations sys'"
    proof -
      fix snapshot_id index shard generation
      assume event: "event = Some (Receive_shard_result
                        (Shard_snapshot_result
                             snapshot_id
                             index
                             shard
                             (Shard_snapshot_success generation)))"
      from reported event obtain uuid history where generation_eq: "generation = Shard_generation uuid"
        and shard_record: "system_shard sys (index, shard) = Some (Report_result
                                                                       snapshot_id
                                                                       index
                                                                       shard
                                                                       uuid
                                                                       history)"
        and records': "system_shard sys' = (system_shard sys)((index, shard) := None)"
        and chosen': "chosen_uuids (system_common sys') = chosen_uuids (system_common sys)" by blast
      have in_news: "uuid \<in> news_of (system_shard sys (index, shard))" by (simp add: shard_record news_of_def)
      then have chosen: "uuid \<in> chosen_uuids (system_common sys)" by (rule news_chosen[OF guarantee])
      have "generation \<notin> used_generations sys"
        using generation_eq in_news by (auto simp: used_generations_def record_news_def)
      moreover have "uuid \<notin> record_news (system_shard sys')"
      proof
        assume "uuid \<in> record_news (system_shard sys')"
        then obtain key where "uuid \<in> news_of (system_shard sys' key)" unfolding record_news_def by blast
        note key_news = this
        show False
        proof (cases "key = (index, shard)")
          case True
          with key_news records' show ?thesis by (simp add: news_of_def)
        next
          case False
          with key_news records' have "uuid \<in> news_of (system_shard sys key)" by simp
          with in_news distinct False show ?thesis unfolding news_distinct_def by blast
        qed
      qed
      ultimately show "generation \<notin> used_generations sys \<and> generation \<in> used_generations sys'"
        using generation_eq chosen chosen' by (auto simp: used_generations_def)
    qed
    moreover have "\<And>generation new_shard_generations. event = Some (Receive_delete_published generation new_shard_generations)
        \<Longrightarrow> \<forall>key. new_shard_generations key \<in> used_generations sys'"
    proof -
      fix generation new_shard_generations
      assume "event = Some (Receive_delete_published generation new_shard_generations)"
      with deleted obtain run rewrite_map new_data where
        "system_delete sys = Some (Delete_Snapshots_Contract.Await_publication
                                       run
                                       rewrite_map
                                       new_data)"
        and "new_shard_generations = delete_done_shard_generations new_data" by blast
      with delete have "data_generations_used (used_generations sys) new_data"
        by (simp add: delete_generations_used_def)
      from data_generations_used_mono[OF this grow]
      show "\<forall>key. new_shard_generations key \<in> used_generations sys'"
        using \<open>new_shard_generations = delete_done_shard_generations new_data\<close>
        by (auto simp: delete_done_shard_generations_def data_generations_used_def used_generations_def
            split: option.splits)
    qed
    ultimately show ?thesis
      using generations_fresh_step[OF sip_step _ _ fresh grow] by blast
  qed
  qed
  have finalize': "finalize_generations_used (used_generations sys') (system_finalize sys')"
    using system_step_finalizer[OF step]
  proof (elim disjE)
    assume "system_finalize sys' = system_finalize sys"
    with finalize_generations_used_mono[OF finalize grow]
    show ?thesis by simp
  next
    assume "\<exists>event shared'.
              finalizer_step
                  (system_finalize sys)
                  (finalize_view (system_common sys))
                  event
                  (system_finalize sys')
                  shared'
              \<and> (\<forall>snapshot_id expected request_results.
                   event = Some (Finalize_requested (Finalize_start
                                                         snapshot_id
                                                         expected
                                                         request_results))
                   \<longrightarrow> (\<exists>entry \<in> set (entries (system_sip sys)). snapshot entry = snapshot_id
                                                               \<and> request_results = entry_shard_results entry))"
    then obtain event shared' where fstep: "finalizer_step
                                                (system_finalize sys)
                                                (finalize_view (system_common sys))
                                                event
                                                (system_finalize sys')
                                                shared'"
      and start: "\<forall>snapshot_id expected request_results.
                   event = Some (Finalize_requested (Finalize_start
                                                         snapshot_id
                                                         expected
                                                         request_results))
                   \<longrightarrow> (\<exists>entry \<in> set (entries (system_sip sys)). snapshot entry = snapshot_id
                                                               \<and> request_results = entry_shard_results entry)"
      by blast
    from fresh have successes: "\<forall>key generation. Shard_Snapshot_Status.Shard_success generation \<in> set (chain key (entries (system_sip sys)))
                                  \<longrightarrow> generation \<in> used_generations sys"
      by (simp add: generations_fresh_def generations_used_def)
    have "\<forall>snapshot_id expected request_results.
            event = Some (Finalize_requested (Finalize_start snapshot_id expected request_results))
            \<longrightarrow> results_used (used_generations sys') request_results"
    proof (intro allI impI)
      fix snapshot_id expected request_results
      assume "event = Some (Finalize_requested (Finalize_start snapshot_id expected request_results))"
      with start obtain entry where entry: "entry \<in> set (entries (system_sip sys))"
        and results: "request_results = entry_shard_results entry" by blast
      show "results_used (used_generations sys') request_results"
        unfolding results_used_def
      proof (intro allI impI)
        fix key generation
        assume "request_results key = Some generation"
        with results have success: "shards entry key = Some (Shard_Snapshot_Status.Shard_success generation)"
          by (cases "shards entry key") (auto simp: entry_shard_results_def split: Shard_Snapshot_Status.shard_snapshot_status.splits)
        with entry have "Shard_Snapshot_Status.Shard_success generation \<in> set (chain key (entries (system_sip sys)))"
          unfolding chain_members by (intro bexI[of _ entry] exI[of _ "Shard_Snapshot_Status.Shard_success generation"]) simp_all
        with successes grow show "generation \<in> used_generations sys'" by blast
      qed
    qed
    from finalizer_step_generations_used[OF fstep finalize_generations_used_mono[OF finalize grow] _ this]
      stored'
    show ?thesis by (simp add: finalize_view_def)
  next
    assume "system_finalize sys' = None"
    then show ?thesis by (simp add: finalize_generations_used_def)
  qed
  have delete': "delete_generations_used (used_generations sys') (system_delete sys')"
    using system_step_delete_generations[OF step]
  proof (elim disjE)
    assume "system_delete sys' = system_delete sys"
    with delete_generations_used_mono[OF delete grow]
    show ?thesis by simp
  next
    assume "\<exists>event shared'.
              delete_step
                  (system_delete sys)
                  (delete_view (system_common sys))
                  event
                  (system_delete sys')
                  shared'
              \<and> (\<forall>uuid. uuid \<in> chosen_uuids shared' \<longrightarrow> uuid \<notin> chosen_uuids (system_common sys)
                       \<longrightarrow> uuid \<in> chosen_uuids (system_common sys'))
              \<and> system_shard sys' = system_shard sys"
    then obtain event shared' where dstep: "delete_step
                                                (system_delete sys)
                                                (delete_view (system_common sys))
                                                event
                                                (system_delete sys')
                                                shared'"
      and new: "\<forall>uuid. uuid \<in> chosen_uuids shared' \<longrightarrow> uuid \<notin> chosen_uuids (system_common sys)
                       \<longrightarrow> uuid \<in> chosen_uuids (system_common sys')"
      and shard: "system_shard sys' = system_shard sys" by blast
    have "\<And>uuid. uuid \<notin> chosen_uuids (delete_view (system_common sys)) \<Longrightarrow> uuid \<in> chosen_uuids shared'
            \<Longrightarrow> Shard_generation uuid \<in> used_generations sys'"
    proof -
      fix uuid
      assume "uuid \<notin> chosen_uuids (delete_view (system_common sys))" "uuid \<in> chosen_uuids shared'"
      then have "uuid \<in> chosen_uuids (system_common sys')" "uuid \<notin> chosen_uuids (system_common sys)"
        using new by (auto simp: delete_view_def)
      moreover have "uuid \<notin> record_news (system_shard sys')"
        using shard \<open>uuid \<notin> chosen_uuids (system_common sys)\<close> distinct
        unfolding record_news_def by (auto dest: news_chosen[OF guarantee])
      ultimately show "Shard_generation uuid \<in> used_generations sys'" by (auto simp: used_generations_def)
    qed
    from delete_step_generations_used[OF dstep delete_generations_used_mono[OF delete grow] _ this]
      stored'
    show ?thesis by (simp add: delete_view_def)
  next
    assume "system_delete sys' = None"
    then show ?thesis by (simp add: delete_generations_used_def)
  qed
  have store': "\<forall>root_generation data. repository_data_at (system_store (system_common sys')) root_generation
                    = Some data \<longrightarrow> data_generations_used (used_generations sys') data"
  proof (intro allI impI)
    fix root_generation data
    assume at: "repository_data_at (system_store (system_common sys')) root_generation = Some data"
    show "data_generations_used (used_generations sys') data"
    proof (cases "root_generation = empty_repo_gen")
      case True
      with at show ?thesis by (simp add: repository_data_at_def data_generations_used_empty)
    next
      case False
      with at have blob': "system_store (system_common sys') (Index_generation_blob root_generation)
                           = Some (Repository_data_blob data)"
        by (auto simp: repository_data_at_def split: option.splits blob_content.splits)
      show ?thesis
      proof (cases "system_store (system_common sys) (Index_generation_blob root_generation)")
        case None
        have first: "(\<exists>operation data'. root_operation (system_root sys) = Some operation
                                        \<and> root_write_data operation = Some data'
                                        \<and> Repository_data_blob data = Repository_data_blob data') \<Longrightarrow> data_generations_used (used_generations sys') data"
        proof -
          assume "\<exists>operation data'. root_operation (system_root sys) = Some operation
                                    \<and> root_write_data operation = Some data'
                                    \<and> Repository_data_blob data = Repository_data_blob data'"
          then obtain operation data' where operation: "root_operation (system_root sys) = Some operation"
            and written: "root_write_data operation = Some data'" and same: "data = data'" by auto
          from root_data[unfolded link_root_data_def, rule_format, OF operation written]
          show ?thesis
          proof
            assume "\<exists>snapshot_id expected existing.
                      system_finalize sys = Some (Finalizer_Contract.Await_publication
                                                      snapshot_id
                                                      expected
                                                      existing
                                                      data')"
            with finalize have "data_generations_used (used_generations sys) data'"
              by (auto simp: finalize_generations_used_def)
            from data_generations_used_mono[OF this grow] same
            show ?thesis by simp
          next
            assume "\<exists>run rewrite_map.
                      system_delete sys = Some (Delete_Snapshots_Contract.Await_publication
                                                    run
                                                    rewrite_map
                                                    data')"
            with delete have "data_generations_used (used_generations sys) data'"
              by (auto simp: delete_generations_used_def)
            from data_generations_used_mono[OF this grow] same
            show ?thesis by simp
          qed
        qed
        from system_step_root_blob_written[OF guarantee step None blob']
        show ?thesis
        proof (elim disjE)
          assume "\<exists>operation data'. root_operation (system_root sys) = Some operation
                                    \<and> root_write_data operation = Some data'
                                    \<and> Repository_data_blob data = Repository_data_blob data'"
          then show ?thesis by (rule first)
        next
          assume "\<exists>data'. Repository_data_blob data = Repository_data_blob data'
                          \<and> repository_data_at (system_store (system_common sys))
                              (generation (system_metadata (system_common sys))) = Some data'"
          then show ?thesis using stored' by auto
        next
          assume "\<exists>data'. Repository_data_blob data = Repository_data_blob data'
                          \<and> (root_generation, data') \<in> root_inflight (system_root sys)"
          then obtain data' where "data = data'" "(root_generation, data') \<in> root_inflight (system_root sys)"
            by auto
          with flight data_generations_used_mono[OF _ grow]
          show ?thesis by blast
        qed
      next
        case (Some old)
        from system_step_store(1)[OF guarantee step, rule_format, of "Index_generation_blob root_generation"] Some blob'
        have "system_store (system_common sys) (Index_generation_blob root_generation)
                = Some (Repository_data_blob data)" by auto
        with False have "repository_data_at (system_store (system_common sys)) root_generation = Some data"
          by (simp add: repository_data_at_def)
        with stored' show ?thesis by blast
      qed
    qed
  qed
  have flight': "\<forall>root_generation data. (root_generation, data) \<in> root_inflight (system_root sys')
                   \<longrightarrow> data_generations_used (used_generations sys') data"
  proof (intro allI impI)
    fix root_generation data
    assume "(root_generation, data) \<in> root_inflight (system_root sys')"
    from system_step_inflight[OF guarantee step this]
    show "data_generations_used (used_generations sys') data"
    proof (elim disjE)
      assume "(root_generation, data) \<in> root_inflight (system_root sys)"
      with flight data_generations_used_mono[OF _ grow]
      show ?thesis by blast
    next
      assume "\<exists>operation. root_operation (system_root sys) = Some operation
                          \<and> root_write_data operation = Some data"
      then obtain operation where operation: "root_operation (system_root sys) = Some operation"
        and written: "root_write_data operation = Some data" by blast
      from root_data[unfolded link_root_data_def, rule_format, OF operation written]
      show ?thesis
      proof
        assume "\<exists>snapshot_id expected existing.
                  system_finalize sys = Some (Finalizer_Contract.Await_publication
                                                  snapshot_id
                                                  expected
                                                  existing
                                                  data)"
        with finalize have "data_generations_used (used_generations sys) data"
          by (auto simp: finalize_generations_used_def)
        from data_generations_used_mono[OF this grow]
        show ?thesis .
      next
        assume "\<exists>run rewrite_map.
                  system_delete sys = Some (Delete_Snapshots_Contract.Await_publication
                                                run
                                                rewrite_map
                                                data)"
        with delete have "data_generations_used (used_generations sys) data"
          by (auto simp: delete_generations_used_def)
        from data_generations_used_mono[OF this grow]
        show ?thesis .
      qed
    next
      assume "repository_data_at (system_store (system_common sys))
                (generation (system_metadata (system_common sys))) = Some data"
      with stored' show ?thesis by blast
    qed
  qed
  from sip' news(1) store' finalize' delete' flight'
  show ?thesis by (simp add: link_generations_chosen_def)
qed

subsection \<open>The live set\<close>

text \<open>
  When the master's copy of a shard's generation differs from the generation of the repository data at
  the safe generation (after a failed finalize handed its generations over), the copy extends the
  data's generation (the history only grows) and no entry names the data's generation, so the data's
  generation is the one a later commit replaces and its blobs can be removed.
\<close>

text \<open>
  The generation @{term New_shard_generation} has no blob, so no removal list names it: it counts as
  unheld whatever an entry reports.
\<close>

definition unheld_generation :: "sip_state \<Rightarrow> shard_key \<Rightarrow> shard_generation \<Rightarrow> bool"
  where "unheld_generation sip key shard_gen = (shard_gen = New_shard_generation
                                                \<or> \<not> shard_held sip key shard_gen)"

text \<open>
  Entries none of which has a success of the shard.
\<close>

definition no_success :: "shard_key \<Rightarrow> snapshot_entry list \<Rightarrow> bool"
  where "no_success key entry_list =
    (\<forall>entry \<in> set entry_list. \<forall>shard_gen.
       shards entry key \<noteq> Some (Shard_Snapshot_Status.Shard_success shard_gen))"

lemma no_success_Nil [simp]: "no_success key []"
  by (simp add: no_success_def)

lemma no_success_append [simp]:
  "no_success key (xs @ ys) \<longleftrightarrow> no_success key xs \<and> no_success key ys"
  by (auto simp: no_success_def)

lemma no_success_Cons [simp]:
  "no_success key (entry # xs) \<longleftrightarrow>
     (\<forall>shard_gen. shards entry key \<noteq> Some (Shard_Snapshot_Status.Shard_success shard_gen))
     \<and> no_success key xs"
  by (auto simp: no_success_def)

lemma no_success_map:
  assumes "no_success key xs"
    and "\<And>entry shard_gen. entry \<in> set xs
           \<Longrightarrow> shards (f entry) key = Some (Shard_Snapshot_Status.Shard_success shard_gen)
           \<Longrightarrow> \<exists>other_gen. shards entry key = Some (Shard_Snapshot_Status.Shard_success other_gen)"
  shows "no_success key (map f xs)"
  using assms unfolding no_success_def by fastforce

text \<open>
  A completed entry that holds a shard's success and that no earlier entry has a success of: the
  generation it names is the one the repository data of its finalization names for the shard, so
  while the entry exists the data's generation need not be the master's copy.
\<close>

definition completed_holder :: "sip_state \<Rightarrow> shard_key \<Rightarrow> shard_generation \<Rightarrow> bool"
  where "completed_holder sip key shard_gen =
    (\<exists>earlier_entries holder_entry later_entries.
       entries sip = earlier_entries @ holder_entry # later_entries
       \<and> completed holder_entry
       \<and> shards holder_entry key = Some (Shard_Snapshot_Status.Shard_success shard_gen)
       \<and> no_success key earlier_entries)"

lemma completed_holder_intro:
  "entries sip = earlier_entries @ holder_entry # later_entries \<Longrightarrow> completed holder_entry \<Longrightarrow>
   shards holder_entry key = Some (Shard_Snapshot_Status.Shard_success shard_gen) \<Longrightarrow>
   no_success key earlier_entries \<Longrightarrow> completed_holder sip key shard_gen"
  unfolding completed_holder_def by blast

text \<open>
  The relation a generation of the repository data has to the master's copy of the shard's generation:
  they are equal, or the copy extends the generation and no entry names it, or a completed entry
  holds it.
\<close>

definition copy_related :: "system \<Rightarrow> shard_key \<Rightarrow> shard_generation \<Rightarrow> bool"
  where "copy_related sys key shard_gen =
    (repository_shard_generations (system_sip sys) key = shard_gen
     \<or> (generation_extends
            (system_store (system_common sys))
            key
            shard_gen
            (repository_shard_generations (system_sip sys) key)
        \<and> unheld_generation (system_sip sys) key shard_gen)
     \<or> completed_holder (system_sip sys) key shard_gen)"

lemma completed_holder_not_executing:
  assumes "executing_queued state" and "completed_holder state key shard_gen"
  shows "\<not> executing_deletion (deletions state)"
  using assms unfolding executing_queued_def completed_holder_def by fastforce

text \<open>
  While a delete executes no completed entry holds a success, so the relation is the one without it.
\<close>

lemma copy_related_executing:
  assumes "system_guarantee sys" and "executing_deletion (deletions (system_sip sys))"
    and "copy_related sys key shard_gen"
  shows "repository_shard_generations (system_sip sys) key = shard_gen
         \<or> (generation_extends
                (system_store (system_common sys))
                key
                shard_gen
                (repository_shard_generations (system_sip sys) key)
            \<and> unheld_generation (system_sip sys) key shard_gen)"
proof -
  from assms(1) have "executing_queued (system_sip sys)" by (simp add: system_guarantee_def sip_guarantee_def)
  have "\<not> completed_holder (system_sip sys) key shard_gen"
    using completed_holder_not_executing[OF \<open>executing_queued (system_sip sys)\<close>, of key shard_gen] assms(2) by blast
  with assms(3) show ?thesis by (auto simp: copy_related_def)
qed

lemma split_two:
  assumes "xs @ x # ys = zs @ z # ws"
  shows "(\<exists>middle. zs = xs @ x # middle \<and> ys = middle @ z # ws)
         \<or> (x = z \<and> xs = zs \<and> ys = ws)
         \<or> (\<exists>middle. xs = zs @ z # middle \<and> ws = middle @ x # ys)"
proof -
  from assms have "xs @ (x # ys) = zs @ (z # ws)" by simp
  then obtain tail
    where alt: "(xs = zs @ tail \<and> tail @ x # ys = z # ws)
                \<or> (zs = xs @ tail \<and> x # ys = tail @ z # ws)"
    by (auto simp: append_eq_append_conv2)
  from alt show ?thesis
  proof
    assume "xs = zs @ tail \<and> tail @ x # ys = z # ws"
    then have xs: "xs = zs @ tail" and eq: "tail @ x # ys = z # ws" by simp_all
    show ?thesis
    proof (cases tail)
      case Nil
      with eq xs show ?thesis by simp
    next
      case (Cons first middle)
      with eq have "first = z" "middle @ x # ys = ws" by simp_all
      with xs Cons show ?thesis by auto
    qed
  next
    assume "zs = xs @ tail \<and> x # ys = tail @ z # ws"
    then have zs: "zs = xs @ tail" and eq: "x # ys = tail @ z # ws" by simp_all
    show ?thesis
    proof (cases tail)
      case Nil
      with eq zs show ?thesis by simp
    next
      case (Cons first middle)
      with eq have "first = x" "ys = middle @ z # ws" by simp_all
      with zs Cons show ?thesis by auto
    qed
  qed
qed

lemma queueing_init_before:
  assumes "queueing state" and "entries state = earlier_entries @ init_entry # later_entries"
    and "shards init_entry key = Some (Shard_Snapshot_Status.Shard_init init_gen)"
    and "later_entry \<in> set later_entries"
    and "shards later_entry key = Some (Shard_Snapshot_Status.Shard_success later_gen)"
  shows False
proof -
  from queueing_sorted[OF assms(1), of key] assms(2,3)
  have sorted: "sorted_wrt chain_before (chain key earlier_entries
                  @ Shard_Snapshot_Status.Shard_init init_gen # chain key later_entries)"
    by (simp add: chain_append)
  from chain_around_init(2)[OF sorted] have only: "set (chain key later_entries) \<subseteq> {Shard_Snapshot_Status.Shard_queued}" .
  from assms(4,5) have "Shard_Snapshot_Status.Shard_success later_gen \<in> set (chain key later_entries)"
    by (auto simp: chain_members)
  with only show False by blast
qed

lemma hand_over_shard_split:
  assumes "completed holder_entry" and "no_success key earlier_entries"
  shows "\<exists>earlier' later'. hand_over_shard
                               other
                               shard_gen
                               (earlier_entries @ holder_entry # later_entries)
                           =
                            earlier' @ holder_entry # later'
                           \<and> no_success key earlier'"
  using assms(2)
proof (induction earlier_entries)
  case Nil
  from assms(1) have not_queued: "shards holder_entry other \<noteq> Some Shard_Snapshot_Status.Shard_queued"
    using completed_terminal by (fastforce simp: terminal_status_def)
  have eq: "hand_over_shard other shard_gen ([] @ holder_entry # later_entries)
            = [] @ holder_entry # hand_over_shard other shard_gen later_entries" using not_queued by simp
  show ?case
    by (rule exI[of _ "[]"], rule exI[of _ "hand_over_shard other shard_gen later_entries"], rule conjI[OF eq])
       (simp add: no_success_def)
next
  case (Cons entry rest)
  from Cons.prems have head: "\<forall>shard_gen'. shards entry key \<noteq> Some (Shard_Snapshot_Status.Shard_success shard_gen')"
    and tail: "no_success key rest" by simp_all
  show ?case
  proof (cases "shards entry other = Some Shard_Snapshot_Status.Shard_queued")
    case True
    with head show ?thesis
      by (intro exI[of _ "entry\<lparr>shards := (shards entry)(other \<mapsto> Shard_Snapshot_Status.Shard_init shard_gen)\<rparr> # rest"]
                exI[of _ "later_entries"]) (auto simp: tail)
  next
    case False
    from Cons.IH[OF tail] obtain earlier' later' where "hand_over_shard
                                                            other
                                                            shard_gen
                                                            (rest @ holder_entry # later_entries)
                                                        =
                                                         earlier' @ holder_entry # later'" "no_success key earlier'" by blast
    with False head show ?thesis by (intro exI[of _ "entry # earlier'"] exI[of _ later']) simp
  qed
qed

lemma start_queued_shards_split:
  assumes "completed holder_entry" and "no_success key earlier_entries"
  shows "\<exists>earlier' holder' later'. start_queued_shards
                                       start_gen
                                       started
                                       (earlier_entries @ holder_entry # later_entries)
                                   =
                                    earlier' @ holder' # later'
                                   \<and> shards holder' = shards holder_entry
                                   \<and> no_success key earlier'"
  using assms(2)
proof (induction earlier_entries arbitrary: started)
  case Nil
  from assms(1) have not_queued: "\<forall>other. shards holder_entry other \<noteq> Some Shard_Snapshot_Status.Shard_queued"
    using completed_terminal by (fastforce simp: terminal_status_def)
  let ?holder' = "holder_entry\<lparr>shards := \<lambda>key. if shards holder_entry key = Some Shard_Snapshot_Status.Shard_queued
                                                  \<and> key \<notin> started
                         then Some (Shard_Snapshot_Status.Shard_init (start_gen key)) else shards holder_entry key\<rparr>"
  have same: "shards ?holder' = shards holder_entry" using not_queued by (auto simp: fun_eq_iff)
  have eq: "start_queued_shards start_gen started ([] @ holder_entry # later_entries)
            = [] @ ?holder' # start_queued_shards
                                  start_gen
                                  (started \<union> {key. shards holder_entry key = Some Shard_Snapshot_Status.Shard_queued
                                              \<and> key \<notin> started})
                                  later_entries"
    by (simp add: Let_def)
  show ?case
    by (rule exI[of _ "[]"], rule exI[of _ ?holder'], rule exI[of _ "start_queued_shards
                                                                         start_gen
                                                                         (started \<union> {key.
                                                                                         shards
                                                                                         holder_entry
                                                                                         key
                                                                                     =
                                                                                      Some Shard_Snapshot_Status.Shard_queued
                                                                                     \<and> key \<notin> started})
                                                                         later_entries"],
        intro conjI eq same)
       (simp add: no_success_def)
next
  case (Cons entry rest)
  from Cons.prems have head: "\<forall>shard_gen'. shards entry key \<noteq> Some (Shard_Snapshot_Status.Shard_success shard_gen')"
    and tail: "no_success key rest" by simp_all
  from Cons.IH[OF tail, of "started \<union> {other. shards entry other = Some Shard_Snapshot_Status.Shard_queued
                                       \<and> other \<notin> started}"]
  obtain earlier' holder' later' where rec: "start_queued_shards
                                                 start_gen
                                                 (started \<union> {other. shards entry other = Some Shard_Snapshot_Status.Shard_queued
                                                             \<and> other \<notin> started})
                                                 (rest @ holder_entry # later_entries)
                                             =
                                              earlier' @ holder' # later'"
    "shards holder' = shards holder_entry" "no_success key earlier'" by blast
  show ?case
    by (intro exI[of _ "entry\<lparr>shards := \<lambda>other. if other \<in> {other. shards entry other = Some Shard_Snapshot_Status.Shard_queued
                                                            \<and> other \<notin> started}
                           then Some (Shard_Snapshot_Status.Shard_init (start_gen other)) else shards entry other\<rparr> # earlier'"]
              exI[of _ holder'] exI[of _ later'])
       (use rec head in \<open>auto simp: Let_def\<close>)
qed

lemma abort_entries_no_success:
  assumes "no_success key entry_list"
  shows "no_success key (abort_entries targets entry_list)"
  using assms
  by (induction entry_list)
     (auto simp: abort_entries_def abort_entry_def abort_status_def split: if_splits option.splits)

lemma abort_entries_holder:
  assumes "completed holder_entry"
  shows "abort_entries targets (earlier_entries @ holder_entry # later_entries)
         = abort_entries targets earlier_entries @ holder_entry # abort_entries targets later_entries"
  using assms by (simp add: abort_entries_def abort_removes_def abort_entry_def)

lemma rebase_entries_no_success:
  assumes "no_success key entry_list"
  shows "no_success key (rebase_entries old_gen new_gen entry_list)"
  using assms by (auto simp: rebase_entries_def no_success_def split: if_splits)

lemma rewrite_generations_no_success:
  assumes "no_success key entry_list"
  shows "no_success key (map (rewrite_generations finished) entry_list)"
proof (rule no_success_map[OF assms])
  fix entry shard_gen
  assume "shards (rewrite_generations finished entry) key = Some (Shard_Snapshot_Status.Shard_success shard_gen)"
  then show "\<exists>other_gen. shards entry key = Some (Shard_Snapshot_Status.Shard_success other_gen)"
    by (cases "shards entry key")
       (auto simp: rewrite_generations_def split: option.splits Shard_Snapshot_Status.shard_snapshot_status.splits)
qed

lemma rebase_entries_split:
  "\<exists>entry'. rebase_entries old_gen new_gen (xs @ entry # ys)
            = rebase_entries old_gen new_gen xs @ entry' # rebase_entries old_gen new_gen ys
            \<and> shards entry' = shards entry"
  unfolding rebase_entries_def
  by (intro exI[of _ "if repository_state_id entry = old_gen then entry\<lparr>repository_state_id := new_gen\<rparr> else entry"]) simp

text \<open>
  The commit of a finalized snapshot that rewrites an earlier entry's success (a generation that is
  not the repository's) leaves no entry holding that generation, and the finalized snapshot's
  generation differs from it.
\<close>

lemma commit_leaves_no_rewritten_generation:
  assumes queueing: "queueing state" and ordered: "success_chain_ordered state"
    and split: "entries state = before @ finished # after"
    and finished: "shards finished key = Some (Shard_Snapshot_Status.Shard_success new_generation)"
    and earlier: "earlier_entry \<in> set before"
    and success: "shards earlier_entry key = Some (Shard_Snapshot_Status.Shard_success shard_gen)"
    and differs: "shard_gen \<noteq> repository_shard_generations state key"
    and member: "entry \<in> set (map (rewrite_generations finished) before @ after)"
    and held: "shards entry key = Some (Shard_Snapshot_Status.Shard_init held_generation)
               \<or> shards entry key = Some (Shard_Snapshot_Status.Shard_success held_generation)"
  shows "held_generation \<noteq> shard_gen \<and> new_generation \<noteq> shard_gen"
proof -
  let ?old = "repository_shard_generations state key"
  have sorted: "sorted_wrt chain_before (chain key (entries state))" using queueing by (rule queueing_sorted)
  have chain_split: "chain key (entries state) = chain key before @ Shard_Snapshot_Status.Shard_success new_generation # chain key after"
    using split finished by (simp add: chain_append)
  from earlier success have "Shard_Snapshot_Status.Shard_success shard_gen \<in> set (chain key before)" by (auto simp: chain_members)
  then obtain pre_chain mid_chain where before_chain: "chain key before = pre_chain @ Shard_Snapshot_Status.Shard_success shard_gen # mid_chain"
    by (auto simp: in_set_conv_decomp)
  have whole: "chain key (entries state) = pre_chain @ Shard_Snapshot_Status.Shard_success shard_gen
                 # mid_chain @ Shard_Snapshot_Status.Shard_success new_generation # chain key after"
    using chain_split before_chain by simp
  from success_chain_ordered_pair[OF ordered whole] differs
  have new_differs: "new_generation \<noteq> shard_gen" by auto
  have "held_generation \<noteq> shard_gen"
  proof -
    from member consider (original) original where "original \<in> set before" "entry = rewrite_generations finished original"
      | (later) "entry \<in> set after" by auto
    then show ?thesis
    proof cases
      case original
      from held original(2) shards_rewrite_generations[of finished original key]
      have "(\<exists>status. shards original key = Some status
                      \<and> rewrite_status finished key status = Shard_Snapshot_Status.Shard_init held_generation)
            \<or> (\<exists>status. shards original key = Some status
                        \<and> rewrite_status finished key status = Shard_Snapshot_Status.Shard_success held_generation)"
        by (auto split: option.splits)
      then show ?thesis
      proof (elim disjE exE conjE)
        fix status
        assume orig: "shards original key = Some status"
          and rew: "rewrite_status finished key status = Shard_Snapshot_Status.Shard_init held_generation"
        from rew finished have status: "status = Shard_Snapshot_Status.Shard_init held_generation"
          by (cases status) (auto simp: rewrite_status_def)
        with orig original(1) have "Shard_Snapshot_Status.Shard_init held_generation \<in> set (chain key before)"
          by (auto simp: chain_members)
        moreover from sorted chain_split
        have "\<forall>status \<in> set (chain key before). chain_before status (Shard_Snapshot_Status.Shard_success new_generation)"
          by (auto simp: sorted_wrt_append)
        ultimately show ?thesis by (auto simp: chain_before_def)
      next
        fix status
        assume rew: "rewrite_status finished key status = Shard_Snapshot_Status.Shard_success held_generation"
        from rew finished have "held_generation = new_generation"
          by (cases status) (auto simp: rewrite_status_def)
        with new_differs show ?thesis by simp
      qed
    next
      case later
      from held consider (init) "shards entry key = Some (Shard_Snapshot_Status.Shard_init held_generation)"
        | (success) "shards entry key = Some (Shard_Snapshot_Status.Shard_success held_generation)" by blast
      then show ?thesis
      proof cases
        case success
        with later have "Shard_Snapshot_Status.Shard_success held_generation \<in> set (chain key after)" by (auto simp: chain_members)
        then obtain middle rest where after_chain: "chain key after = middle @ Shard_Snapshot_Status.Shard_success held_generation # rest"
          by (auto simp: in_set_conv_decomp)
        with whole have "chain key (entries state) = pre_chain @ Shard_Snapshot_Status.Shard_success shard_gen
                           # (mid_chain @ Shard_Snapshot_Status.Shard_success new_generation # middle) @ Shard_Snapshot_Status.Shard_success held_generation # rest"
          by simp
        from success_chain_ordered_pair[OF ordered this] differs
        show ?thesis by auto
      next
        case init
        with later have "Shard_Snapshot_Status.Shard_init held_generation \<in> set (chain key after)" by (auto simp: chain_members)
        then obtain middle rest where after_chain: "chain key after = middle @ Shard_Snapshot_Status.Shard_init held_generation # rest"
          by (auto simp: in_set_conv_decomp)
        have whole_init: "chain key (entries state)
                     = (chain key before @ Shard_Snapshot_Status.Shard_success new_generation # middle) @ Shard_Snapshot_Status.Shard_init held_generation # rest"
          using chain_split after_chain by simp
        from queueing_hand_over[OF queueing whole_init]
        have generation: "held_generation = latest_generation ?old (chain key before @ Shard_Snapshot_Status.Shard_success new_generation # middle)" .
        have "latest_generation ?old (chain key before @ Shard_Snapshot_Status.Shard_success new_generation # middle)
              = latest_generation new_generation middle"
          by (simp add: latest_generation_append)
        with generation have held_eq: "held_generation = latest_generation new_generation middle" by simp
        from latest_generation_cases[of new_generation middle] held_eq
        show ?thesis
        proof (elim disjE exE conjE)
          assume "latest_generation new_generation middle = new_generation"
          with held_eq new_differs show ?thesis by simp
        next
          fix generation
          assume in_middle: "Shard_Snapshot_Status.Shard_success generation \<in> set middle"
            and latest: "latest_generation new_generation middle = generation"
          from in_middle obtain middle_before middle_after
            where "middle = middle_before @ Shard_Snapshot_Status.Shard_success generation # middle_after"
            by (auto simp: in_set_conv_decomp)
          with after_chain whole have "chain key (entries state) = pre_chain @ Shard_Snapshot_Status.Shard_success shard_gen
                             # (mid_chain @ Shard_Snapshot_Status.Shard_success new_generation # middle_before)
                               @ Shard_Snapshot_Status.Shard_success generation # (middle_after @ Shard_Snapshot_Status.Shard_init held_generation # rest)"
            by simp
          from success_chain_ordered_pair[OF ordered this] differs held_eq latest
          show ?thesis by auto
        qed
      qed
    qed
  qed
  with new_differs show ?thesis by blast
qed

lemma finalize_state_not_held:
  assumes queueing: "queueing state" and ordered: "success_chain_ordered state"
    and split: "entries state = before @ finished # after"
    and finished: "shards finished key = Some (Shard_Snapshot_Status.Shard_success new_generation)"
    and earlier: "earlier_entry \<in> set before"
    and success: "shards earlier_entry key = Some (Shard_Snapshot_Status.Shard_success shard_gen)"
    and differs: "shard_gen \<noteq> repository_shard_generations state key"
  shows "\<not> shard_held (finalize_snapshot_state state before finished after new_gen) key shard_gen"
proof
  let ?state' = "finalize_snapshot_state state before finished after new_gen"
  assume held: "shard_held ?state' key shard_gen"
  from commit_leaves_no_rewritten_generation[OF queueing ordered split finished earlier success differs]
  have no_old: "\<And>entry held_generation.
      entry \<in> set (map (rewrite_generations finished) before @ after) \<Longrightarrow>
      shards entry key = Some (Shard_Snapshot_Status.Shard_init held_generation)
      \<or> shards entry key = Some (Shard_Snapshot_Status.Shard_success held_generation)
      \<Longrightarrow> held_generation \<noteq> shard_gen \<and> new_generation \<noteq> shard_gen" by blast
  from held consider (repository) "repository_shard_generations ?state' key = shard_gen"
    | (held_entry) other where "other \<in> set (entries ?state')"
        "shards other key = Some (Shard_Snapshot_Status.Shard_init shard_gen)
         \<or> shards other key = Some (Shard_Snapshot_Status.Shard_success shard_gen)"
    by (auto simp: shard_held_def)
  then show False
  proof cases
    case repository
    have mem: "rewrite_generations finished earlier_entry \<in> set (map (rewrite_generations finished) before @ after)"
      using earlier by simp
    have rewritten: "shards (rewrite_generations finished earlier_entry) key
                     = Some (Shard_Snapshot_Status.Shard_success new_generation)"
      using success finished by (simp add: rewrite_generations_def)
    from no_old[OF mem] rewritten have "new_generation \<noteq> shard_gen" by blast
    with repository finished show False by (simp add: finalize_snapshot_state_def Let_def)
  next
    case held_entry
    from held_entry(1) have "other \<in> set (rebase_entries
                                              (safe_generation state)
                                              new_gen
                                              (map (rewrite_generations finished) before @ after))"
      by (simp add: finalize_snapshot_state_def Let_def)
    from rebase_entries_held[OF this] obtain mid where
      mid: "mid \<in> set (map (rewrite_generations finished) before @ after)" and eq: "shards mid = shards other" by blast
    from held_entry(2) eq have "shards mid key = Some (Shard_Snapshot_Status.Shard_init shard_gen)
                                \<or> shards mid key = Some (Shard_Snapshot_Status.Shard_success shard_gen)" by metis
    from no_old[OF mid this] show False by simp
  qed
qed

text \<open>
  A completed holder survives every SIP step except the finalize response (which removes the entry
  or rewrites it) and the publication of a delete (which executes only while every entry is queued):
  the entries before it never gain a success of the shard, because a shard with a success after it is
  not started or queued before it (@{const queueing}).
\<close>

lemma sip_step_completed_holder:
  assumes step: "sip_step state event state'" and queueing: "queueing state"
    and holder: "completed_holder state key shard_gen"
    and no_finalize: "\<forall>snapshot_id reported. event \<noteq> Some (Receive_finalize_response (Finalize_done snapshot_id reported))"
    and no_failed: "\<forall>snapshot_id. event \<noteq> Some (Receive_finalize_response (Finalize_failed snapshot_id))"
    and no_publish: "\<forall>reported shards. event \<noteq> Some (Receive_delete_published reported shards)"
  shows "completed_holder state' key shard_gen"
proof -
  from holder obtain earlier_entries holder_entry later_entries
    where split: "entries state = earlier_entries @ holder_entry # later_entries"
      and completed: "completed holder_entry"
      and success: "shards holder_entry key = Some (Shard_Snapshot_Status.Shard_success shard_gen)"
      and none: "no_success key earlier_entries"
    unfolding completed_holder_def by blast
  have unchanged: "entries state' = entries state \<Longrightarrow> completed_holder state' key shard_gen"
    using split completed success none by (intro completed_holder_intro[of _ earlier_entries holder_entry later_entries]) simp_all
  from step show ?thesis
  proof (cases rule: sip_step.cases)
    case (create_snapshot snapshot_id source keys)
    then show ?thesis
      using split completed success none
      by (intro completed_holder_intro[of _ earlier_entries holder_entry "later_entries @ _"]) simp_all
  next
    case (update_shard_snapshot_status snapshot_id index shard generation before entry0 after previous)
    from split update_shard_snapshot_status(4) have "earlier_entries @ holder_entry # later_entries = before @ entry0 # after"
      by simp
    from split_two[OF this] show ?thesis
    proof (elim disjE exE conjE)
      fix middle
      assume "before = earlier_entries @ holder_entry # middle" "later_entries = middle @ entry0 # after"
      with update_shard_snapshot_status completed success none
      show ?thesis
        by (intro completed_holder_intro[of _ earlier_entries holder_entry
              "middle @ entry0\<lparr>shards := (shards entry0)((index, shard) \<mapsto> Shard_Snapshot_Status.Shard_success generation)\<rparr>
               # hand_over_shard (index, shard) generation after"]) simp_all
    next
      assume "holder_entry = entry0" "earlier_entries = before" "later_entries = after"
      with completed update_shard_snapshot_status(7)
      show ?thesis using completed_not_init[of entry0 "(index, shard)" previous]
        by simp
    next
      fix middle
      assume eq: "earlier_entries = before @ entry0 # middle" "after = middle @ holder_entry # later_entries"
      from none eq have none_before: "no_success key before" and none_middle: "no_success key middle"
        and entry0_none: "\<forall>shard_gen'. shards entry0 key \<noteq> Some (Shard_Snapshot_Status.Shard_success shard_gen')" by simp_all
      from hand_over_shard_split[OF completed none_middle, of "(index, shard)" generation later_entries]
      obtain middle' later' where handed: "hand_over_shard
                                               (index, shard)
                                               generation
                                               (middle @ holder_entry # later_entries)
                                           =
                                            middle' @ holder_entry # later'" "no_success key middle'" by blast
      have "key \<noteq> (index, shard)"
      proof
        assume key: "key = (index, shard)"
        have ent: "entries state = before @ entry0 # (middle @ holder_entry # later_entries)"
          using update_shard_snapshot_status(4) eq(2) by simp
        have init0: "shards entry0 (index, shard) = Some (Shard_Snapshot_Status.Shard_init previous)"
          using update_shard_snapshot_status(7) .
        from queueing_init_before[OF queueing ent, of key previous holder_entry shard_gen] init0 key success
        show False by simp
      qed
      with entry0_none have new_none: "\<forall>shard_gen'. shards (entry0\<lparr>shards := (shards entry0)((index, shard) \<mapsto>
            Shard_Snapshot_Status.Shard_success generation)\<rparr>) key \<noteq> Some (Shard_Snapshot_Status.Shard_success shard_gen')"
        by simp
      from update_shard_snapshot_status eq handed show ?thesis
        using completed success none_before new_none
        by (intro completed_holder_intro[of _ "before @ entry0\<lparr>shards := (shards entry0)((index, shard) \<mapsto>
              Shard_Snapshot_Status.Shard_success generation)\<rparr> # middle'" holder_entry later'])
           (simp_all add: none_before)
    qed
  next
    case (update_shard_snapshot_failed snapshot_id index shard before entry0 after previous)
    from split update_shard_snapshot_failed(4) have "earlier_entries @ holder_entry # later_entries = before @ entry0 # after"
      by simp
    from split_two[OF this] show ?thesis
    proof (elim disjE exE conjE)
      fix middle
      assume "before = earlier_entries @ holder_entry # middle" "later_entries = middle @ entry0 # after"
      with update_shard_snapshot_failed completed success none
      show ?thesis
        by (intro completed_holder_intro[of _ earlier_entries holder_entry
              "middle @ entry0\<lparr>shards := (shards entry0)((index, shard) \<mapsto> Shard_Snapshot_Status.Shard_failed)\<rparr>
               # hand_over_shard (index, shard) previous after"]) simp_all
    next
      assume "holder_entry = entry0" "earlier_entries = before" "later_entries = after"
      with completed update_shard_snapshot_failed(7)
      show ?thesis using completed_not_init[of entry0 "(index, shard)" previous]
        by simp
    next
      fix middle
      assume eq: "earlier_entries = before @ entry0 # middle" "after = middle @ holder_entry # later_entries"
      from none eq have none_before: "no_success key before" and none_middle: "no_success key middle"
        and entry0_none: "\<forall>shard_gen'. shards entry0 key \<noteq> Some (Shard_Snapshot_Status.Shard_success shard_gen')" by simp_all
      from hand_over_shard_split[OF completed none_middle, of "(index, shard)" previous later_entries]
      obtain middle' later' where handed: "hand_over_shard
                                               (index, shard)
                                               previous
                                               (middle @ holder_entry # later_entries)
                                           =
                                            middle' @ holder_entry # later'" "no_success key middle'" by blast
      from entry0_none have new_none: "\<forall>shard_gen'. shards (entry0\<lparr>shards := (shards entry0)((index, shard) \<mapsto>
            Shard_Snapshot_Status.Shard_failed)\<rparr>) key \<noteq> Some (Shard_Snapshot_Status.Shard_success shard_gen')"
        by simp
      from update_shard_snapshot_failed eq handed show ?thesis
        using completed success none_before new_none
        by (intro completed_holder_intro[of _ "before @ entry0\<lparr>shards := (shards entry0)((index, shard) \<mapsto>
              Shard_Snapshot_Status.Shard_failed)\<rparr> # middle'" holder_entry later'])
           (simp_all add: none_before)
    qed
  next
    case (mark_shard_missing before entry0 after index shard)
    from split mark_shard_missing(3) have "earlier_entries @ holder_entry # later_entries = before @ entry0 # after"
      by simp
    from split_two[OF this] show ?thesis
    proof (elim disjE exE conjE)
      fix middle
      assume "before = earlier_entries @ holder_entry # middle" "later_entries = middle @ entry0 # after"
      with mark_shard_missing completed success none
      show ?thesis
        by (intro completed_holder_intro[of _ earlier_entries holder_entry
              "middle @ entry0\<lparr>shards := (shards entry0)((index, shard) \<mapsto> Shard_Snapshot_Status.Shard_missing)\<rparr> # after"])
           simp_all
    next
      assume "holder_entry = entry0" "earlier_entries = before" "later_entries = after"
      with completed mark_shard_missing(4) show ?thesis
        using completed_terminal[of entry0 "(index, shard)" Shard_Snapshot_Status.Shard_queued]
        by (simp add: terminal_status_def)
    next
      fix middle
      assume eq: "earlier_entries = before @ entry0 # middle" "after = middle @ holder_entry # later_entries"
      from none eq have none_before: "no_success key before" and none_middle: "no_success key middle"
        and entry0_none: "\<forall>shard_gen'. shards entry0 key \<noteq> Some (Shard_Snapshot_Status.Shard_success shard_gen')" by simp_all
      from entry0_none have new_none: "\<forall>shard_gen'. shards (entry0\<lparr>shards := (shards entry0)((index, shard) \<mapsto>
            Shard_Snapshot_Status.Shard_missing)\<rparr>) key \<noteq> Some (Shard_Snapshot_Status.Shard_success shard_gen')"
        by simp
      from mark_shard_missing eq show ?thesis
        using completed success none_before none_middle new_none
        by (intro completed_holder_intro[of _ "before @ entry0\<lparr>shards := (shards entry0)((index, shard) \<mapsto>
              Shard_Snapshot_Status.Shard_missing)\<rparr> # middle" holder_entry later_entries])
           simp_all
    qed
  next
    case (delete_snapshots_add_to_waiting targets before deletion after)
    with split completed success none show ?thesis
      by (intro completed_holder_intro[of _ "abort_entries targets earlier_entries" holder_entry
            "abort_entries targets later_entries"])
         (simp_all add: abort_entries_holder abort_entries_no_success)
  next
    case (delete_snapshots_new_entry targets)
    with split completed success none show ?thesis
      by (intro completed_holder_intro[of _ "abort_entries targets earlier_entries" holder_entry
            "abort_entries targets later_entries"])
         (simp_all add: abort_entries_holder abort_entries_no_success)
  next
    case (delete_snapshots_aborted_only targets)
    with split completed success none show ?thesis
      by (intro completed_holder_intro[of _ "abort_entries targets earlier_entries" holder_entry
            "abort_entries targets later_entries"])
         (simp_all add: abort_entries_holder abort_entries_no_success)
  next
    case delete_snapshots_covered
    with holder show ?thesis by simp
  next
    case begin_delete_snapshots
    then show ?thesis by (intro unchanged) simp
  next
    case begin_finalize_snapshot
    then show ?thesis by (intro unchanged) simp
  next
    case end_repository_data_write_task
    then show ?thesis by (intro unchanged) simp
  next
    case (finalize_snapshot_done snapshot_id generation before entry0 after)
    with no_finalize show ?thesis by blast
  next
    case (publish_delete_snapshots generation new_shard_generations)
    with no_publish show ?thesis by blast
  next
    case (finish_delete_snapshots generation before deletion after)
    from start_queued_shards_split[OF completed none, of "inflight_generation (repository_shard_generations state)
                                                           (entries state)" "{}" later_entries]
    obtain earlier' holder' later' where "start_queued_shards
                                              (inflight_generation (repository_shard_generations state)
(entries state))
                                              {}
                                              (earlier_entries @ holder_entry # later_entries)
                                          =
                                           earlier' @ holder' # later'""shards holder' = shards holder_entry""no_success key earlier'"by blast
                                                                                                                                             with
                                                                                                                                             finish_delete_snapshots
                                                                                                                                             split
                                                                                                                                             completed
                                                                                                                                             success
                                                                                                                                             show ?thesis
      by (intro completed_holder_intro[of _ earlier' holder' later'])
         (simp_all add: finish_delete_state_def Let_def completed_def)
  next
    case (finalize_snapshot_failed snapshot_id expected before entry0 after)
    with no_failed show ?thesis by blast
  next
    case (finish_delete_failed expected before deletion after)
    from start_queued_shards_split[OF completed none, of "inflight_generation (repository_shard_generations state)
                                                           (entries state)""{}"later_entries]
    obtain earlier' holder' later' where "start_queued_shards
                                              (inflight_generation (repository_shard_generations state)
(entries state))
                                              {}
                                              (earlier_entries @ holder_entry # later_entries)
                                          =
                                           earlier' @ holder' # later'""shards holder' = shards holder_entry""no_success key earlier'"by blast
                                                                                                                                             with
                                                                                                                                             finish_delete_failed
                                                                                                                                             split
                                                                                                                                             completed
                                                                                                                                             success
                                                                                                                                             show ?thesis
      by (intro completed_holder_intro[of _ earlier' holder' later'])
         (simp_all add: fail_delete_state_def Let_def completed_def)
  next
    case (resolve_safe_generation generation)
    from rebase_entries_split[of "safe_generation state"generation earlier_entries holder_entry later_entries]
    obtain holder' where rebased: "rebase_entries (safe_generation state) generation (entries state)
        = rebase_entries (safe_generation state) generation earlier_entries @ holder'
          # rebase_entries (safe_generation state) generation later_entries""shards holder' = shards holder_entry"using split by auto
                                                                                                                                     with
                                                                                                                                     resolve_safe_generation
                                                                                                                                     completed
                                                                                                                                     success
                                                                                                                                     none
                                                                                                                                     show ?thesis
      by (intro completed_holder_intro[of _ "rebase_entries
                                                 (safe_generation state)
                                                 generation
                                                 earlier_entries"holder' "rebase_entries (safe_generation state) generation later_entries"])
         (simp_all add: completed_def rebase_entries_no_success)
  next
    case start_repository_cleanup
    then show ?thesis by (intro unchanged) simp
  next
    case finish_repository_cleanup
    then show ?thesis by (intro unchanged) simp
  next
    case start_restore
    then show ?thesis by (intro unchanged) simp
  next
    case finish_restore
    then show ?thesis by (intro unchanged) simp
  qed
qed

text \<open>
  A finalize commit removes the finalized entry, rewrites the successes of the entries before it to the
  finalized entry's where they have one, and leaves the entries after it: a completed holder that is
  not the finalized entry still holds its success after the commit, or (after the finalized entry
  with a success of the shard) the finalized entry's generation takes its place, or the finalized entry
  names the generation itself (it is the holder, or it is after it with the same generation).
\<close>

lemma finalize_state_holder:
  assumes split: "entries state = before @ finished # after"
    and holder: "completed_holder state key shard_gen"
  shows "shards finished key = Some (Shard_Snapshot_Status.Shard_success shard_gen)
         \<or> completed_holder
               (finalize_snapshot_state state before finished after new_gen)
               key
               shard_gen
         \<or> (\<exists>new earlier_holder. earlier_holder \<in> set before
                                 \<and> shards earlier_holder key = Some (Shard_Snapshot_Status.Shard_success shard_gen)
                                 \<and> shards finished key = Some (Shard_Snapshot_Status.Shard_success new)
                                 \<and> completed_holder
                                       (finalize_snapshot_state state before finished after new_gen)
                                       key
                                       new)"
proof -
  from holder obtain earlier_entries holder_entry later_entries
    where split_holder: "entries state = earlier_entries @ holder_entry # later_entries"
      and completed: "completed holder_entry"
      and success: "shards holder_entry key = Some (Shard_Snapshot_Status.Shard_success shard_gen)"
      and none: "no_success key earlier_entries"
    unfolding completed_holder_def by blast
  let ?state' = "finalize_snapshot_state state before finished after new_gen"
  have entries': "entries ?state' = rebase_entries
                                        (safe_generation state)
                                        new_gen
                                        (map (rewrite_generations finished) before @ after)"
    by (simp add: finalize_snapshot_state_def Let_def)
  from split split_holder have "earlier_entries @ holder_entry # later_entries = before @ finished # after" by simp
  from split_two[OF this] show ?thesis
  proof (elim disjE exE conjE)
    fix middle
    assume eq: "before = earlier_entries @ holder_entry # middle" "later_entries = middle @ finished # after"
    have list: "map (rewrite_generations finished) before @ after
          = map (rewrite_generations finished) earlier_entries @ rewrite_generations finished holder_entry
            # (map (rewrite_generations finished) middle @ after)" using eq by simp
    from rebase_entries_split[of "safe_generation state" new_gen "map (rewrite_generations finished) earlier_entries"
          "rewrite_generations finished holder_entry" "map (rewrite_generations finished) middle @ after"]
    obtain holder' where rebased: "entries ?state' = rebase_entries
                                                         (safe_generation state)
                                                         new_gen
                                                         (map (rewrite_generations finished) earlier_entries) @ holder'
            # rebase_entries
                  (safe_generation state)
                  new_gen
                  (map (rewrite_generations finished) middle @ after)"
      and shards': "shards holder' = shards (rewrite_generations finished holder_entry)"
      using entries' list by auto
    have completed': "completed holder'"
    proof -
      from completed have "completed (rewrite_generations finished holder_entry)"
        by (simp add: rewrite_generations_completed)
      then show ?thesis using shards' unfolding completed_def by simp
    qed
    have none': "no_success key (rebase_entries
                                     (safe_generation state)
                                     new_gen
                                     (map (rewrite_generations finished) earlier_entries))"
      by (rule rebase_entries_no_success[OF rewrite_generations_no_success[OF none]])
    show ?thesis
    proof (cases "\<exists>new. shards finished key = Some (Shard_Snapshot_Status.Shard_success new)")
      case True
      then obtain new where new: "shards finished key = Some (Shard_Snapshot_Status.Shard_success new)" by blast
      have "completed_holder ?state' key new"
        using rebased completed' none' new success shards'
        by (intro completed_holder_intro[of _ _ holder']) (simp_all add: rewrite_generations_def)
      moreover have "holder_entry \<in> set before" using eq by simp
      ultimately show ?thesis using success new by blast
    next
      case False
      then have no_new: "\<forall>new. shards finished key \<noteq> Some (Shard_Snapshot_Status.Shard_success new)" by blast
      have "completed_holder ?state' key shard_gen"
        using rebased completed' none' no_new success shards'
        by (intro completed_holder_intro[of _ _ holder'])
           (auto simp: rewrite_generations_def split: option.splits Shard_Snapshot_Status.shard_snapshot_status.splits)
      then show ?thesis by blast
    qed
  next
    assume "holder_entry = finished" "earlier_entries = before" "later_entries = after"
    with success show ?thesis by simp
  next
    fix middle
    assume eq: "earlier_entries = before @ finished # middle" "after = middle @ holder_entry # later_entries"
    from none eq have none_before: "no_success key before" and none_middle: "no_success key middle" by simp_all
    have list: "map (rewrite_generations finished) before @ after
          = (map (rewrite_generations finished) before @ middle) @ holder_entry # later_entries" using eq by simp
    from rebase_entries_split[of "safe_generation state" new_gen "map (rewrite_generations finished) before @ middle"
          holder_entry later_entries]
    obtain holder' where rebased: "entries ?state' = rebase_entries
                                                         (safe_generation state)
                                                         new_gen
                                                         (map (rewrite_generations finished) before @ middle) @ holder'
            # rebase_entries (safe_generation state) new_gen later_entries"
      and shards': "shards holder' = shards holder_entry"
      using entries' list by auto
    have "no_success key (rebase_entries
                              (safe_generation state)
                              new_gen
                              (map (rewrite_generations finished) before @ middle))"
      by (rule rebase_entries_no_success) (simp add: rewrite_generations_no_success[OF none_before] none_middle)
    then have "completed_holder ?state' key shard_gen"
      using rebased completed success shards'
      by (intro completed_holder_intro[of _ _ holder']) (simp_all add: completed_def)
    then show ?thesis by blast
  qed
qed

definition link_handed_copy :: "system \<Rightarrow> bool"
  where "link_handed_copy sys =
    (\<forall>repository_data key.
       repository_data_at (system_store (system_common sys)) (safe_generation (system_sip sys))
         = Some repository_data
       \<longrightarrow> copy_related sys key (delete_done_shard_generations repository_data key))"

lemma link_handed_copy_initial:
  assumes "system_initial sys"
  shows "link_handed_copy sys"
  using assms
  by (simp add: link_handed_copy_def copy_related_def system_initial_def sip_initial_def initial_sip_state_def
      repository_data_at_def empty_repository_data_def delete_done_shard_generations_def)

text \<open>
  The data of a failed write that the resolution may adopt has the same relation to the master's copy:
  its generations are used, and where the copy differs from one of them, the copy extends it and no
  entry names it.
\<close>

definition link_unresolved_copy :: "system \<Rightarrow> bool"
  where "link_unresolved_copy sys =
    (\<forall>repository_data. repository_data \<in> system_unresolved sys
       \<longrightarrow> data_generations_used (used_generations sys) repository_data
         \<and> (\<forall>key. copy_related sys key (delete_done_shard_generations repository_data key)))"

lemma link_unresolved_copy_initial:
  assumes "system_initial sys"
  shows "link_unresolved_copy sys"
  using assms by (simp add: link_unresolved_copy_def system_initial_def)

text \<open>
  A delete that has rewritten its shards (and waits for the publication) has, for each rewritten shard,
  the old generation of the data and, when the rewrite wrote a new generation blob, the new generation
  used; the listing of the new generation is what the delete retains, which the old generation's
  listing includes.
\<close>

definition link_delete_retained :: "system \<Rightarrow> bool"
  where "link_delete_retained sys =
    (\<forall>run rewrite_map new_data key update retained blobs.
       system_delete sys = Some (Delete_Snapshots_Contract.Await_publication
                                     run
                                     rewrite_map
                                     new_data)
       \<longrightarrow> rewrite_map key = Some (Shard_rewritten update retained blobs)
       \<longrightarrow> delete_done_shard_generations (run_old run) key \<in> used_generations sys
         \<and> (\<forall>listing. generation_entries
                          (system_store (system_common sys))
                          key
                          (delete_done_shard_generations (run_old run) key)
                      =
                       Some listing
                        \<longrightarrow> retained \<subseteq>\<^sub>m listing)
         \<and> (\<forall>uuid. update = Updated_shard_generation uuid
                \<longrightarrow> Shard_generation uuid \<in> used_generations sys
                  \<and> (\<forall>listing. generation_entries
                                   (system_store (system_common sys))
                                   key
                                   (Shard_generation uuid)
                               =
                                Some listing
                                 \<longrightarrow> listing = retained)))"

lemma link_delete_retained_initial:
  assumes "system_initial sys"
  shows "link_delete_retained sys"
  using assms by (simp add: link_delete_retained_def system_initial_def delete_initial_def)


text \<open>
  The fresh generation of a rewritten shard is named by no entry and is not the master's copy while
  the delete runs: nothing but the delete's own publication can make it the copy.
\<close>

definition link_delete_unheld :: "system \<Rightarrow> bool"
  where "link_delete_unheld sys =
    (\<forall>run rewrite_map key retained blobs uuid.
       (system_delete sys = Some (Rewrite_shards run rewrite_map)
        \<or> (\<exists>new_data. system_delete sys
                       = Some (Delete_Snapshots_Contract.Await_publication run rewrite_map new_data)))
       \<longrightarrow> rewrite_map key = Some (Shard_rewritten (Updated_shard_generation uuid) retained blobs)
       \<longrightarrow> \<not> shard_held (system_sip sys) key (Shard_generation uuid))"

lemma link_delete_unheld_initial:
  assumes "system_initial sys"
  shows "link_delete_unheld sys"
  using assms by (simp add: link_delete_unheld_def system_initial_def delete_initial_def)

definition live_set_base :: "system \<Rightarrow> bool"
  where "live_set_base sys =
    (live_used_uuids sys
     \<and> live_fresh_snapshots sys
     \<and> dropping_containers sys
     \<and> live_root_blobs sys
     \<and> live_publications sys
     \<and> snapshot_links sys
     \<and> live_delete_listed sys
     \<and> container_links sys
     \<and> link_records_active sys
     \<and> live_minted sys
     \<and> link_store_minted sys
     \<and> link_runs_minted sys
     \<and> link_restores sys
     \<and> link_delete_targets sys
     \<and> link_old_data sys
     \<and> link_restore_rows sys
     \<and> link_shard_blobs sys
     \<and> link_snapshot_status_unique sys
     \<and> link_finalize_results sys
     \<and> link_finalize_data sys
     \<and> link_shard_copy sys
     \<and> link_data_wellformed sys
     \<and> link_generations_chosen sys
     \<and> link_store_typed sys
     \<and> link_handed_copy sys)"

lemma live_set_base_initial:
  assumes "system_initial sys"
  shows "live_set_base sys"
proof -
  from assms have "removal_records (system_removal sys) = Map.empty"
    by (simp add: system_initial_def system_removal.removal_initial_def)
  then show ?thesis
    by (simp add: live_set_base_def live_used_uuids_def live_fresh_snapshots_def
        live_root_blobs_def snapshot_links_initial[OF assms] live_delete_listed_initial[OF assms]
        live_publications_initial[OF assms] container_links_initial[OF assms]
        dropping_containers_initial[OF assms] link_records_active_initial[OF assms]
        live_minted_initial[OF assms] link_store_minted_initial[OF assms]
        link_runs_minted_initial[OF assms] link_restores_initial[OF assms]
        link_delete_targets_initial[OF assms] link_old_data_initial[OF assms]
        link_restore_rows_initial[OF assms] link_shard_blobs_initial[OF assms] link_snapshot_status_unique_initial[OF assms]
        link_finalize_results_initial[OF assms] link_finalize_data_initial[OF assms]
        link_shard_copy_initial[OF assms] link_data_wellformed_initial[OF assms]
        link_generations_chosen_initial[OF assms] link_store_typed_initial[OF assms]
        link_handed_copy_initial[OF assms])
qed

end
