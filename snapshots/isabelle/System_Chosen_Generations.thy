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
  proof (cases "same_except_slot (system_sip sys) (system_sip sys')")
    case True
    then have "entries (system_sip sys') = entries (system_sip sys)"
      "repository_shard_generations (system_sip sys') = repository_shard_generations (system_sip sys)"
      by (simp_all add: same_except_slot_def)
    from generations_fresh_same[OF fresh this grow]
    show ?thesis by simp
  next
    case False
    from system_step_sip_generations[OF step False]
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
  A completed entry (every shard reported) that holds a shard's success: the generation it names is
  the one the repository data of its finalization names for the shard, so while the entry exists the
  data's generation need not be the master's copy.
\<close>

definition completed_holder :: "sip_state \<Rightarrow> shard_key \<Rightarrow> shard_generation \<Rightarrow> bool"
  where "completed_holder sip key shard_gen =
    (\<exists>entry \<in> set (entries sip). completed entry
       \<and> shards entry key = Some (Shard_Snapshot_Status.Shard_success shard_gen))"

text \<open>
  The relation a generation of the repository data has to the master's copy of the shard's generation:
  they are equal, or the copy extends the generation and no entry names it, or a completed entry
  holds it.
\<close>

definition copy_related :: "system \<Rightarrow> shard_key \<Rightarrow> shard_generation \<Rightarrow> bool"
  where "copy_related sys key shard_gen =
    (repository_shard_generations (system_sip sys) key = shard_gen
     \<or> (generation_extends (system_store (system_common sys)) key shard_gen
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
         \<or> (generation_extends (system_store (system_common sys)) key shard_gen
               (repository_shard_generations (system_sip sys) key)
            \<and> unheld_generation (system_sip sys) key shard_gen)"
proof -
  from assms(1) have "executing_queued (system_sip sys)" by (simp add: system_guarantee_def sip_guarantee_def)
  have "\<not> completed_holder (system_sip sys) key shard_gen"
    using completed_holder_not_executing[OF \<open>executing_queued (system_sip sys)\<close>, of key shard_gen] assms(2) by blast
  with assms(3) show ?thesis by (auto simp: copy_related_def)
qed

lemma hand_over_shard_keeps:
  "entry \<in> set entry_list \<Longrightarrow> \<forall>key. shards entry key \<noteq> Some Shard_Snapshot_Status.Shard_queued
   \<Longrightarrow> entry \<in> set (hand_over_shard other shard_gen entry_list)"
proof (induction entry_list)
  case Nil
  then show ?case by simp
next
  case (Cons head rest)
  from Cons.prems(2) have "shards entry other \<noteq> Some Shard_Snapshot_Status.Shard_queued" by blast
  with Cons show ?case by (auto simp: hand_over_shard_def)
qed

lemma rebase_entries_keeps:
  assumes "entry \<in> set entry_list"
  shows "\<exists>kept \<in> set (rebase_entries old_gen new_gen entry_list). shards kept = shards entry"
proof (cases "repository_state_id entry = old_gen")
  case True
  then show ?thesis
    using assms by (auto simp: rebase_entries_def image_iff intro!: bexI[of _ "entry\<lparr>repository_state_id := new_gen\<rparr>"])
next
  case False
  then show ?thesis
    using assms by (auto simp: rebase_entries_def image_iff intro!: bexI[of _ entry])
qed

lemma abort_entries_keeps_completed:
  assumes "entry \<in> set entry_list" and "completed entry"
  shows "entry \<in> set (abort_entries targets entry_list)"
  using assms
  by (induction entry_list) (auto simp: abort_entries_def abort_removes_def abort_entry_def)

lemma start_queued_shards_keeps:
  assumes "entry \<in> set entry_list" and "completed entry"
  shows "\<exists>kept \<in> set (start_queued_shards start_gen started entry_list). shards kept = shards entry"
  using assms
proof (induction entry_list arbitrary: started)
  case Nil
  then show ?case by simp
next
  case (Cons head rest)
  from Cons.prems(1) have "entry = head \<or> entry \<in> set rest" by simp
  then show ?case
  proof
    assume "entry = head"
    with Cons.prems(2) have "\<forall>key. shards head key \<noteq> Some Shard_Snapshot_Status.Shard_queued"
      using completed_terminal by (fastforce simp: terminal_status_def)
    then have "{key. shards head key = Some Shard_Snapshot_Status.Shard_queued \<and> key \<notin> started} = {}" by blast
    with \<open>entry = head\<close> show ?thesis by (auto simp: Let_def)
  next
    assume "entry \<in> set rest"
    from Cons.IH[OF this Cons.prems(2)] show ?thesis by (auto simp: Let_def)
  qed
qed

text \<open>
  A finalize commit removes the finalized entry, rewrites the successes of the entries before it to the
  finalized entry's where it has one, and leaves the entries after it: a completed entry holding a
  success is the finalized entry, or still holds it after the commit, or (before the finalized entry)
  holds the finalized entry's success.
\<close>

lemma finalize_state_holder:
  assumes split: "entries state = before @ finished # after"
    and member: "entry \<in> set (entries state)" and completed: "completed entry"
    and success: "shards entry key = Some (Shard_Snapshot_Status.Shard_success shard_gen)"
  shows "entry = finished
         \<or> (entry \<in> set after \<and> completed_holder (finalize_snapshot_state state before finished after new_gen) key shard_gen)
         \<or> (entry \<in> set before \<and> (\<forall>new. shards finished key \<noteq> Some (Shard_Snapshot_Status.Shard_success new))
            \<and> completed_holder (finalize_snapshot_state state before finished after new_gen) key shard_gen)
         \<or> (entry \<in> set before
            \<and> (\<exists>new. shards finished key = Some (Shard_Snapshot_Status.Shard_success new)
                      \<and> completed_holder (finalize_snapshot_state state before finished after new_gen) key new))"
proof -
  let ?state' = "finalize_snapshot_state state before finished after new_gen"
  have entries': "entries ?state' = rebase_entries (safe_generation state) new_gen
                                       (map (rewrite_generations finished) before @ after)"
    by (simp add: finalize_snapshot_state_def Let_def)
  from member split have "entry \<in> set before \<or> entry = finished \<or> entry \<in> set after" by auto
  then show ?thesis
  proof (elim disjE)
    assume "entry = finished"
    then show ?thesis by blast
  next
    assume in_after: "entry \<in> set after"
    then have "entry \<in> set (map (rewrite_generations finished) before @ after)" by simp
    from rebase_entries_keeps[OF this, of "safe_generation state" new_gen] entries'
    obtain kept where kept: "kept \<in> set (entries ?state')" "shards kept = shards entry" by auto
    from kept(2) completed success have "completed kept"
      "shards kept key = Some (Shard_Snapshot_Status.Shard_success shard_gen)" by (simp_all add: completed_def)
    with kept(1) in_after show ?thesis unfolding completed_holder_def by blast
  next
    assume in_before: "entry \<in> set before"
    then have rew: "rewrite_generations finished entry \<in> set (map (rewrite_generations finished) before @ after)" by simp
    from rebase_entries_keeps[OF rew, of "safe_generation state" new_gen] entries'
    obtain kept where kept: "kept \<in> set (entries ?state')" "shards kept = shards (rewrite_generations finished entry)"
      by auto
    from completed have comp_rew: "completed (rewrite_generations finished entry)"
      by (simp add: rewrite_generations_completed)
    from kept(2) comp_rew have comp_kept: "completed kept" by (simp add: completed_def)
    show ?thesis
    proof (cases "\<exists>new. shards finished key = Some (Shard_Snapshot_Status.Shard_success new)")
      case True
      then obtain new where new: "shards finished key = Some (Shard_Snapshot_Status.Shard_success new)" by blast
      from kept(2) success new have "shards kept key = Some (Shard_Snapshot_Status.Shard_success new)"
        by (simp add: rewrite_generations_def)
      with comp_kept kept(1) in_before new show ?thesis unfolding completed_holder_def by blast
    next
      case False
      from False have "\<forall>new. shards finished key \<noteq> Some (Shard_Snapshot_Status.Shard_success new)" by blast
      moreover have "shards kept key = Some (Shard_Snapshot_Status.Shard_success shard_gen)"
        using kept(2) success False
        by (auto simp: rewrite_generations_def split: option.splits Shard_Snapshot_Status.shard_snapshot_status.splits)
      ultimately show ?thesis using comp_kept kept(1) in_before unfolding completed_holder_def by blast
    qed
  qed
qed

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

text \<open>
  A completed entry's success of a shard survives every SIP step except the finalize response (which
  removes the entry or rewrites it) and the publication of a delete (which executes only while every
  entry is queued).
\<close>

lemma sip_step_completed_holder:
  assumes step: "sip_step state event state'"
    and member: "entry \<in> set (entries state)" and completed: "completed entry"
    and success: "shards entry key = Some (Shard_Snapshot_Status.Shard_success shard_gen)"
    and no_finalize: "\<forall>snapshot_id reported. event \<noteq> Some (Receive_finalize_response (Finalize_done snapshot_id reported))"
    and no_failed: "\<forall>snapshot_id. event \<noteq> Some (Receive_finalize_response (Finalize_failed snapshot_id))"
    and no_publish: "\<forall>reported shards. event \<noteq> Some (Receive_delete_published reported shards)"
  shows "completed_holder state' key shard_gen"
  using step
proof (cases rule: sip_step.cases)
  case (update_shard_snapshot_status snapshot_id index shard generation before entry0 after previous)
  from member update_shard_snapshot_status have "entry \<in> set before \<or> entry = entry0 \<or> entry \<in> set after"
    by auto
  then show ?thesis
  proof (elim disjE)
    assume "entry \<in> set before"
    with update_shard_snapshot_status completed success show ?thesis
      unfolding completed_holder_def by (intro bexI[of _ entry]) auto
  next
    assume "entry = entry0"
    with completed update_shard_snapshot_status show ?thesis
      using completed_not_init[of entry0 "(index, shard)" previous] by auto
  next
    assume "entry \<in> set after"
    from hand_over_shard_keeps[OF this, of "(index, shard)" generation] completed
    have "entry \<in> set (hand_over_shard (index, shard) generation after)"
      using completed_terminal by (fastforce simp: terminal_status_def)
    with update_shard_snapshot_status completed success show ?thesis
      unfolding completed_holder_def by (intro bexI[of _ entry]) auto
  qed
next
  case (update_shard_snapshot_failed snapshot_id index shard before entry0 after previous)
  from member update_shard_snapshot_failed have "entry \<in> set before \<or> entry = entry0 \<or> entry \<in> set after"
    by auto
  then show ?thesis
  proof (elim disjE)
    assume "entry \<in> set before"
    with update_shard_snapshot_failed completed success show ?thesis
      unfolding completed_holder_def by (intro bexI[of _ entry]) auto
  next
    assume "entry = entry0"
    with completed update_shard_snapshot_failed show ?thesis
      using completed_not_init[of entry0 "(index, shard)" previous] by auto
  next
    assume "entry \<in> set after"
    from hand_over_shard_keeps[OF this, of "(index, shard)" previous] completed
    have "entry \<in> set (hand_over_shard (index, shard) previous after)"
      using completed_terminal by (fastforce simp: terminal_status_def)
    with update_shard_snapshot_failed completed success show ?thesis
      unfolding completed_holder_def by (intro bexI[of _ entry]) auto
  qed
next
  case (mark_shard_missing before entry0 after index shard)
  from member mark_shard_missing have "entry \<in> set before \<or> entry = entry0 \<or> entry \<in> set after"
    by auto
  then show ?thesis
  proof (elim disjE)
    assume "entry \<in> set before"
    with mark_shard_missing completed success show ?thesis
      unfolding completed_holder_def by (intro bexI[of _ entry]) auto
  next
    assume "entry = entry0"
    with completed mark_shard_missing show ?thesis
      using completed_terminal[of entry0 "(index, shard)" Shard_queued] by (auto simp: terminal_status_def)
  next
    assume "entry \<in> set after"
    with mark_shard_missing completed success show ?thesis
      unfolding completed_holder_def by (intro bexI[of _ entry]) auto
  qed
next
  case (delete_snapshots_add_to_waiting targets before deletion after)
  from abort_entries_keeps_completed[OF member completed, of targets] completed success
  show ?thesis using delete_snapshots_add_to_waiting unfolding completed_holder_def by (auto intro!: bexI[of _ entry])
next
  case (delete_snapshots_new_entry targets)
  from abort_entries_keeps_completed[OF member completed, of targets] completed success
  show ?thesis using delete_snapshots_new_entry unfolding completed_holder_def by (auto intro!: bexI[of _ entry])
next
  case (delete_snapshots_aborted_only targets)
  from abort_entries_keeps_completed[OF member completed, of targets] completed success
  show ?thesis using delete_snapshots_aborted_only unfolding completed_holder_def by (auto intro!: bexI[of _ entry])
next
  case (finalize_snapshot_done snapshot_id generation before entry0 after)
  with no_finalize show ?thesis by blast
next
  case (publish_delete_snapshots generation new_shard_generations)
  with no_publish show ?thesis by blast
next
  case (finalize_snapshot_failed snapshot_id expected before entry0 after)
  with no_failed show ?thesis by blast
next
  case (finish_delete_snapshots generation before deletion after)
  from start_queued_shards_keeps[OF member completed, of "inflight_generation (repository_shard_generations state)
                                                           (entries state)" "{}"]
  obtain kept where kept: "kept \<in> set (start_queued_shards
                                 (inflight_generation (repository_shard_generations state) (entries state))
                                 {} (entries state))"
    "shards kept = shards entry" by blast
  from kept(2) completed success have "completed kept" "shards kept key = Some (Shard_Snapshot_Status.Shard_success shard_gen)"
    by (simp_all add: completed_def)
  with kept(1) show ?thesis using finish_delete_snapshots
    unfolding completed_holder_def finish_delete_state_def Let_def by auto
next
  case (finish_delete_failed expected before deletion after)
  from start_queued_shards_keeps[OF member completed, of "inflight_generation (repository_shard_generations state)
                                                           (entries state)" "{}"]
  obtain kept where kept: "kept \<in> set (start_queued_shards
                                 (inflight_generation (repository_shard_generations state) (entries state))
                                 {} (entries state))"
    "shards kept = shards entry" by blast
  from kept(2) completed success have "completed kept" "shards kept key = Some (Shard_Snapshot_Status.Shard_success shard_gen)"
    by (simp_all add: completed_def)
  with kept(1) show ?thesis using finish_delete_failed
    unfolding completed_holder_def fail_delete_state_def Let_def by auto
next
  case (resolve_safe_generation generation)
  from rebase_entries_keeps[OF member, of "safe_generation state" generation]
  obtain kept where kept: "kept \<in> set (rebase_entries (safe_generation state) generation (entries state))"
    "shards kept = shards entry" by blast
  from kept(2) completed success have "completed kept" "shards kept key = Some (Shard_Snapshot_Status.Shard_success shard_gen)"
    by (simp_all add: completed_def)
  with kept(1) show ?thesis using resolve_safe_generation unfolding completed_holder_def by auto
qed (use member completed success in \<open>auto simp: completed_holder_def\<close>)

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
