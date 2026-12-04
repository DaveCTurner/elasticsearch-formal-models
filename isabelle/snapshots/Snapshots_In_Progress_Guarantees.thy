theory Snapshots_In_Progress_Guarantees
  imports Snapshots_In_Progress_Write_Slot
begin

section \<open>The guarantees of the snapshots-in-progress machine\<close>

text \<open>
  The guarantee of the machine is the conjunction of the queueing clauses (SIP-G1, SIP-G2,
  @{text Snapshots_In_Progress_Queueing}), the exclusion clauses (SIP-G3, SIP-G4, SIP-G5, SIP-G7,
  @{text Snapshots_In_Progress_Exclusion}) and the uniqueness of the snapshots in progress, which
  SIP-G10 reads off. It mentions only the machine's own state. The three obligations of the
  framework are proved below, and @{text sip.guarantee_holds} gives the guarantee in every
  reachable state. Each named guarantee is then stated for a reachable state.

  Not stated as clauses of the machine: SIP-G6 (a late or duplicate result) and SIP-G8 (failed,
  aborted or missing shards, node loss, abort), whose rules are steps of the machine and whose
  effects are covered by the queueing and exclusion clauses, and SIP-G9 (names are unique across the
  repository data, which needs the blobs, although the entries' own names are distinct here).

  The machine is its own contract at this layer, so there is no separate contract machine to
  refine: the guarantee is stated on the machine, over the events that cross its boundary.
\<close>

definition distinct_snapshots :: "sip_state \<Rightarrow> bool"
  where "distinct_snapshots state \<longleftrightarrow> distinct (map snapshot (entries state))"

text \<open>
  While a delete is executing, every shard of every entry is queued. A delete starts only when no entry
  is writing to the repository, and then no entry has a queued shard (a queued shard has an active one
  before it) and none has a completed one (it would be writing), so there is no entry. The entries that
  are created while the delete executes have every shard queued, and nothing starts them before the
  delete ends. So no shard snapshot of an entry has written a blob while a delete executes.
\<close>

definition executing_queued :: "sip_state \<Rightarrow> bool"
  where "executing_queued state \<longleftrightarrow>
    (executing_deletion (deletions state) \<longrightarrow>
      (\<forall>entry \<in> set (entries state). \<forall>key status. shards entry key = Some status \<longrightarrow> status = Shard_queued))"

definition sip_guarantee :: "sip_state \<Rightarrow> unit \<Rightarrow> bool"
  where "sip_guarantee state shared \<longleftrightarrow>
    queueing state \<and> exclusion state \<and> distinct_snapshots state \<and> executing_queued state"

subsection \<open>Facts used for the distinct snapshots\<close>

lemma map_snapshot_hand_over: "map snapshot (hand_over_shard key generation entry_list) = map snapshot entry_list"
  by (induction entry_list) auto

lemma map_snapshot_start_queued_shards:
  "map snapshot (start_queued_shards start_generation started_keys entry_list) = map snapshot entry_list"
proof (induction entry_list arbitrary: started_keys)
  case Nil
  then show ?case by simp
next
  case (Cons first rest)
  then show ?case by (simp add: Let_def)
qed

lemma map_snapshot_rebase_entries:
  "map snapshot (rebase_entries old_generation new_generation entry_list) = map snapshot entry_list"
  by (induction entry_list) (auto simp: rebase_entries_def)

lemma snapshot_rewrite_generations [simp]: "snapshot (rewrite_generations finished entry) = snapshot entry"
  by (simp add: rewrite_generations_def)

lemma distinct_snapshots_initial: "distinct_snapshots initial_sip_state"
  by (simp add: distinct_snapshots_def initial_sip_state_def)

lemma distinct_snapshots_preserved:
  assumes "distinct_snapshots state" and "sip_step state event state'"
  shows "distinct_snapshots state'"
proof -
  from assms(1) have distinct: "distinct (map snapshot (entries state))" by (simp add: distinct_snapshots_def)
  from assms(2) show ?thesis
  proof (cases rule: sip_step.cases)
    case (create_snapshot snapshot_id source keys)
    then have "snapshot_id \<notin> snapshot ` set (entries state)"
      by (auto simp: image_iff)
    with create_snapshot distinct show ?thesis by (simp add: distinct_snapshots_def)
  next
    case (update_shard_snapshot_status snapshot_id index shard generation before entry after previous)
    with distinct show ?thesis by (simp add: distinct_snapshots_def map_snapshot_hand_over)
    next
    case (update_shard_snapshot_failed snapshot_id index shard before entry after previous)
    with distinct show ?thesis by (simp add: distinct_snapshots_def map_snapshot_hand_over)
  next
    case (mark_shard_missing before entry after index shard)
    with distinct show ?thesis by (simp add: distinct_snapshots_def map_snapshot_hand_over)
  next
    case (delete_snapshots_add_to_waiting targets before deletion after)
    with distinct show ?thesis by (simp add: distinct_snapshots_def abort_entries_distinct)
  next
    case (delete_snapshots_new_entry targets)
    with distinct show ?thesis by (simp add: distinct_snapshots_def abort_entries_distinct)
  next
    case (delete_snapshots_aborted_only targets)
    with distinct show ?thesis by (simp add: distinct_snapshots_def abort_entries_distinct)
  next
    case (delete_snapshots_covered targets)
    with distinct show ?thesis by (simp add: distinct_snapshots_def)
  next
    case (begin_delete_snapshots deletion)
    with distinct show ?thesis by (simp add: distinct_snapshots_def)
  next
    case (begin_finalize_snapshot before entry after)
    with distinct show ?thesis by (simp add: distinct_snapshots_def)
  next
    case end_repository_data_write_task
    with distinct show ?thesis by (simp add: distinct_snapshots_def)
  next
    case (finalize_snapshot_done snapshot_id generation before entry after)
    from distinct finalize_snapshot_done have "distinct (map snapshot before @ snapshot entry # map snapshot after)"
      by simp
    then have "distinct (map snapshot before @ map snapshot after)" by (auto simp: distinct_append)
    moreover from finalize_snapshot_done have "map snapshot (entries state') = map snapshot before @ map snapshot after"
      by (simp add: finalize_snapshot_state_def Let_def map_snapshot_rebase_entries o_def)
    ultimately show ?thesis by (simp add: distinct_snapshots_def)
    next
    case (finalize_snapshot_failed snapshot_id expected before entry after)
    from distinct finalize_snapshot_failed have "distinct (map snapshot before @ snapshot entry # map snapshot after)"
      by simp
    then have "distinct (map snapshot before @ map snapshot after)" by (auto simp: distinct_append)
    moreover from finalize_snapshot_failed have "map snapshot (entries state') = map snapshot before @ map snapshot after"
      by (simp add: finalize_snapshot_state_def Let_def map_snapshot_rebase_entries o_def)
    ultimately show ?thesis by (simp add: distinct_snapshots_def)
  next
    case (publish_delete_snapshots generation new_shard_generations)
    with distinct show ?thesis
      by (simp add: distinct_snapshots_def publish_delete_state_def Let_def map_snapshot_rebase_entries)
  next
    case (finish_delete_snapshots generation before deletion after)
    with distinct show ?thesis
      by (simp add: distinct_snapshots_def finish_delete_state_def Let_def map_snapshot_start_queued_shards)
    next
    case (finish_delete_failed expected before deletion after)
    with distinct show ?thesis
      by (simp add: distinct_snapshots_def fail_delete_state_def Let_def map_snapshot_start_queued_shards)
  next
    case (resolve_safe_generation generation)
    with distinct show ?thesis by (simp add: distinct_snapshots_def map_snapshot_rebase_entries)
  next
    case start_repository_cleanup
    with distinct show ?thesis by (simp add: distinct_snapshots_def)
  next
    case (finish_repository_cleanup generation expected)
    with distinct show ?thesis by (simp add: distinct_snapshots_def)
  next
    case (start_restore snapshot_id)
    with distinct show ?thesis by (simp add: distinct_snapshots_def)
  next
    case (finish_restore snapshot_id)
    with distinct show ?thesis by (simp add: distinct_snapshots_def)
  qed
qed

subsection \<open>The queueing clauses under every rule\<close>

lemma queueing_preserved:
  assumes "queueing state" and "exclusion state" and "sip_step state event state'"
  shows "queueing state'"
proof -
  from assms(2) have no_active: "executing_deletion (deletions state) \<Longrightarrow> \<forall>entry \<in> set (entries state). \<not> has_init entry"
    by (simp add: exclusion_def delete_excludes_work_def no_active_shard_while_executing_def)
  from assms(3) show ?thesis
  proof (cases rule: sip_step.cases)
    case (create_snapshot snapshot_id source keys)
    have "queueing (state\<lparr>entries := entries state @
        [\<lparr>
          snapshot            = snapshot_id,
          shards              = \<lambda>key. if key \<in> keys then Some (initial_shard_status state key) else None,
          repository_state_id = safe_generation state,
          aborted             = False,
          clone_source        = source
        \<rparr>]\<rparr>)"
      by (rule queueing_append_entry[OF assms(1)]) (auto split: if_splits)
    with create_snapshot show ?thesis by simp
  next
    case (update_shard_snapshot_status snapshot_id index shard generation before entry after previous)
    have eq: "entries state = before @ entry # after"
      and started: "shards entry (index, shard) = Some (Shard_init previous)"
      using update_shard_snapshot_status by simp_all
    from queueing_update_shard[OF assms(1) eq started, of generation]
    show ?thesis using update_shard_snapshot_status by simp
    next
    case (update_shard_snapshot_failed snapshot_id index shard before entry after previous)
    have eq: "entries state = before @ entry # after"
      and started: "shards entry (index, shard) = Some (Shard_init previous)"
      using update_shard_snapshot_failed by simp_all
    from queueing_update_failed[OF assms(1) eq started]
    show ?thesis using update_shard_snapshot_failed by simp
  next
    case (mark_shard_missing before entry after index shard)
    have eq: "entries state = before @ entry # after"
      and queued: "shards entry (index, shard) = Some Shard_queued"
      using mark_shard_missing by simp_all
    from queueing_update_missing[OF assms(1) eq queued]
    show ?thesis using mark_shard_missing by simp
  next
    case (delete_snapshots_add_to_waiting targets before deletion after)
    then show ?thesis
      by (intro queueing_drop_queued[OF assms(1)]) (auto simp: abort_entries_chain executing_deletion_def)
  next
    case (delete_snapshots_new_entry targets)
    then show ?thesis
      by (intro queueing_drop_queued[OF assms(1)]) (auto simp: abort_entries_chain executing_deletion_def)
  next
    case (delete_snapshots_aborted_only targets)
    then show ?thesis
      by (intro queueing_drop_queued[OF assms(1)]) (auto simp: abort_entries_chain)
  next
    case (delete_snapshots_covered targets)
    then show ?thesis using assms(1) by simp
  next
    case (begin_delete_snapshots deletion)
    then show ?thesis using queueing_same_entries[OF assms(1), of state'] by simp
  next
    case (begin_finalize_snapshot before entry after)
    then show ?thesis using queueing_same_entries[OF assms(1), of state'] by simp
  next
    case end_repository_data_write_task
    then show ?thesis using queueing_same_entries[OF assms(1), of state'] by simp
  next
    case (finalize_snapshot_done snapshot_id generation before entry after)
    have eq: "entries state = before @ entry # after" and finished: "completed entry"
      using finalize_snapshot_done by simp_all
    from queueing_finalize[OF assms(1) eq finished, of generation]
    show ?thesis using finalize_snapshot_done by simp
    next
    case (finalize_snapshot_failed snapshot_id expected before entry after)
    have eq: "entries state = before @ entry # after" and finished: "completed entry"
      using finalize_snapshot_failed by simp_all
    from queueing_finalize[OF assms(1) eq finished, of "safe_generation state"]
    show ?thesis using finalize_snapshot_failed by simp
  next
    case (publish_delete_snapshots generation new_shard_generations)
    have "no_active_shard_while_executing state"
      using no_active publish_delete_snapshots by (simp add: no_active_shard_while_executing_def)
    from queueing_publish_delete[OF assms(1) this, of generation new_shard_generations]
    show ?thesis using publish_delete_snapshots by simp
  next
    case (finish_delete_snapshots generation before deletion after)
    have executing: "executing_deletion (deletions state)"
      using finish_delete_snapshots by (auto simp: executing_deletion_def)
    have "no_active_shard_while_executing state"
      using no_active by (simp add: no_active_shard_while_executing_def)
    from queueing_finish_delete[OF assms(1) this executing, of before deletion after]
    show ?thesis using finish_delete_snapshots by simp
    next
    case (finish_delete_failed expected before deletion after)
    have executing: "executing_deletion (deletions state)"
      using finish_delete_failed by (auto simp: executing_deletion_def)
    have "no_active_shard_while_executing state"
      using no_active by (simp add: no_active_shard_while_executing_def)
    from queueing_fail_delete[OF assms(1) this executing, of before after]
    show ?thesis using finish_delete_failed by simp
  next
    case (resolve_safe_generation generation)
    then show ?thesis using assms(1) queueing_resolve[OF assms(1)] by simp
  next
    case start_repository_cleanup
    then show ?thesis using queueing_same_entries[OF assms(1), of state'] by simp
  next
    case (finish_repository_cleanup generation expected)
    then show ?thesis using queueing_same_entries[OF assms(1), of state'] by simp
  next
    case (start_restore snapshot_id)
    then show ?thesis using queueing_same_entries[OF assms(1), of state'] by simp
  next
    case (finish_restore snapshot_id)
    then show ?thesis using queueing_same_entries[OF assms(1), of state'] by simp
  qed
qed

subsection \<open>Entries while a delete executes\<close>

text \<open>
  A list of entries in which no entry is writing to the repository, and in which a queued shard has
  an active one in the list, is empty.
\<close>

lemma follow_after_abort:
  assumes "\<And>key. Shard_queued \<in> set (chain key entry_list)
             \<Longrightarrow> \<exists>generation. Shard_init generation \<in> set (chain key entry_list)"
  shows "Shard_queued \<in> set (chain key (abort_entries targets entry_list))
           \<Longrightarrow> \<exists>generation. Shard_init generation \<in> set (chain key (abort_entries targets entry_list))"
  using abort_entries_chain[of key entry_list targets] assms[of key] drops_queued_subset drops_queued_kept
  by blast

lemma no_writing_no_entries:
  assumes "\<And>key. Shard_queued \<in> set (chain key entry_list)
             \<Longrightarrow> \<exists>generation. Shard_init generation \<in> set (chain key entry_list)"
    and "\<forall>entry \<in> set entry_list. \<not> writing_to_repository entry"
  shows "entry_list = []"
proof (rule ccontr)
  assume "entry_list \<noteq> []"
  then obtain entry where member: "entry \<in> set entry_list" by (cases entry_list) auto
  with assms(2) have "\<not> completed entry" and no_init: "\<not> has_init entry"
    by (auto simp: writing_to_repository_def)
  then obtain key status where known: "shards entry key = Some status"
    and not_success: "\<not> terminal_status status"
    by (auto simp: completed_def)
  from no_init have no_init_key: "\<And>key generation. shards entry key \<noteq> Some (Shard_init generation)"
    unfolding has_init_def by blast
  from known not_success no_init_key[of key] have "status = Shard_queued"
    by (cases status) (auto simp: terminal_status_def)
  with known member have "Shard_queued \<in> set (chain key entry_list)"
    by (auto simp: chain_members)
  from assms(1)[OF this] obtain generation where "Shard_init generation \<in> set (chain key entry_list)"
    by blast
  then obtain other where "other \<in> set entry_list" "shards other key = Some (Shard_init generation)"
    by (auto simp: chain_members)
  then have "has_init other" unfolding has_init_def by (cases key) blast
  with assms(2) \<open>other \<in> set entry_list\<close> show False by (auto simp: writing_to_repository_def)
qed

lemma start_ready_executing:
  assumes "executing_deletion (start_ready_deletions entry_list deletion_list)"
  shows "executing_deletion deletion_list \<or> (\<forall>entry \<in> set entry_list. \<not> writing_to_repository entry)"
  using assms
  by (cases deletion_list)
     (auto simp: start_ready_deletions_def executing_deletion_def split: if_splits)

lemma executing_rebase_deletions:
  "executing_deletion (rebase_deletions old_gen new_gen deletion_list) = executing_deletion deletion_list"
  by (induct deletion_list) (auto simp: executing_deletion_def rebase_deletions_def)

lemma rebase_entries_held:
  assumes "entry \<in> set (rebase_entries old new es)"
  shows "\<exists>other \<in> set es. shards other = shards entry"
  using assms by (auto simp: rebase_entries_def split: if_splits)

lemma started_entries_writing:
  assumes "\<forall>entry \<in> set entry_list. \<forall>key status. shards entry key = Some status \<longrightarrow> status = Shard_queued"
    and "\<forall>entry \<in> set (start_queued_shards start_generation {} entry_list). \<not> writing_to_repository entry"
  shows "entry_list = []"
proof (cases entry_list)
  case Nil
  then show ?thesis by simp
next
  case (Cons first rest)
  show ?thesis
  proof (cases "\<exists>key. shards first key \<noteq> None")
    case True
    then obtain key where "shards first key \<noteq> None" by blast
    from assms(1) Cons have all: "\<And>key status. shards first key = Some status \<Longrightarrow> status = Shard_queued"
    proof -
      fix key status
      assume known: "shards first key = Some status"
      obtain first_part second_part where "key = (first_part, second_part)" by (cases key)
      with assms(1) Cons known show "status = Shard_queued" by auto
    qed
    from \<open>shards first key \<noteq> None\<close> all[of key] have queued: "shards first key = Some Shard_queued"
      by (cases "shards first key") auto
    let ?started = "first\<lparr>shards := \<lambda>key. if key \<in> {key. shards first key = Some Shard_queued
                                                    \<and> key \<notin> {}}
                                then Some (Shard_init (start_generation key)) else shards first key\<rparr>"
    have "has_init ?started"
      unfolding has_init_def
      by (rule exI[of _ key], rule exI[of _ "start_generation key"]) (simp add: queued)
    with Cons assms(2) show ?thesis by (auto simp: Let_def writing_to_repository_def)
  next
    case False
    then have none: "\<And>key. shards first key = None"
    proof -
      fix key
      assume "\<not> (\<exists>key. shards first key \<noteq> None)"
      then show "shards first key = None" by blast
    qed
    let ?started = "first\<lparr>shards := \<lambda>key. if key \<in> {key. shards first key = Some Shard_queued
                                                    \<and> key \<notin> {}}
                                then Some (Shard_init (start_generation key)) else shards first key\<rparr>"
    have "completed ?started" by (simp add: completed_def none)
    with Cons assms(2) show ?thesis by (auto simp: Let_def writing_to_repository_def)
  qed
qed

lemma rewrite_generations_active:
  "shards (rewrite_generations finished entry) key = Some Shard_queued \<longleftrightarrow> shards entry key = Some Shard_queued"
  "shards (rewrite_generations finished entry) key = Some (Shard_init generation)
     \<longleftrightarrow> shards entry key = Some (Shard_init generation)"
  by (cases "shards finished key"; cases "shards entry key";
      auto simp: rewrite_generations_def split: Shard_Snapshot_Status.shard_snapshot_status.splits option.splits)+

lemma finished_delete_not_executing:
  assumes "deletion_queue_shape deletion_list" and "deletion_list = before @ deletion # after"
    and "deletion_state deletion = Delete_started"
  shows "\<not> executing_deletion (deletions_without_snapshots deleted (before @ after))"
proof -
  have "\<forall>other \<in> set (before @ after). deletion_state other \<noteq> Delete_started"
    using assms
    by (cases before; cases after; cases deletion_list)
       (auto simp: deletion_queue_shape_def split: list.splits)
  then show ?thesis
    by (auto simp: executing_deletion_def deletions_without_snapshots_def)
qed

lemma failed_delete_not_executing:
  assumes "deletion_queue_shape deletion_list" and "deletion_list = before @ deletion # after"
    and "deletion_state deletion = Delete_started"
  shows "\<not> executing_deletion (before @ after)"
proof -
  have "\<forall>other \<in> set (before @ after). deletion_state other \<noteq> Delete_started"
    using assms
    by (cases before; cases after; cases deletion_list)
       (auto simp: deletion_queue_shape_def split: list.splits)
  then show ?thesis
    by (auto simp: executing_deletion_def)
qed

lemma executing_queued_preserved:
  assumes "queueing state" and "exclusion state" and "executing_queued state"
    and "sip_step state event state'"
  shows "executing_queued state'"
proof -
  from assms(1) have follow: "\<And>key. \<not> executing_deletion (deletions state) \<Longrightarrow>
      Shard_queued \<in> set (chain key (entries state))
        \<Longrightarrow> \<exists>generation. Shard_init generation \<in> set (chain key (entries state))"
  proof -
    fix key
    assume "\<not> executing_deletion (deletions state)" "Shard_queued \<in> set (chain key (entries state))"
    obtain first_part second_part where "key = (first_part, second_part)" by (cases key)
    with assms(1) show "\<exists>generation. Shard_init generation \<in> set (chain key (entries state))"
      using \<open>\<not> executing_deletion (deletions state)\<close> \<open>Shard_queued \<in> _\<close>
      by (auto simp: queueing_def queued_shards_follow_active_def)
  qed
  from assms(2) have not_finalizing: "executing_deletion (deletions state) \<Longrightarrow>
      \<forall>snapshot_id generation. write_task state \<noteq> Write_finalizing snapshot_id generation"
    by (simp add: exclusion_def delete_excludes_work_def)
  from assms(3) have executing: "executing_deletion (deletions state) \<Longrightarrow>
      \<forall>entry \<in> set (entries state). \<forall>key status. shards entry key = Some status \<longrightarrow> status = Shard_queued"
    by (simp add: executing_queued_def)
  from assms(4) show ?thesis
  proof (cases rule: sip_step.cases)
    case (create_snapshot snapshot_id source keys)
    show ?thesis
      using create_snapshot executing
      by (auto simp: executing_queued_def initial_shard_status_def split: if_splits)
  next
    case (update_shard_snapshot_status snapshot_id index shard generation before entry after previous)
    show ?thesis
    proof (cases "executing_deletion (deletions state)")
      case True
      from executing[OF True] update_shard_snapshot_status
      show ?thesis by auto
    next
      case False
      with update_shard_snapshot_status show ?thesis by (simp add: executing_queued_def)
    qed
    next
    case (update_shard_snapshot_failed snapshot_id index shard before entry after previous)
    show ?thesis
    proof (cases "executing_deletion (deletions state)")
      case True
      from executing[OF True] update_shard_snapshot_failed
      show ?thesis by auto
    next
      case False
      with update_shard_snapshot_failed show ?thesis by (simp add: executing_queued_def)
    qed
  next
    case (mark_shard_missing before entry after index shard)
    then show ?thesis by (simp add: executing_queued_def)
  next
    case (delete_snapshots_add_to_waiting targets before deletion after)
    then have before: "executing_deletion (deletions state') \<Longrightarrow> executing_deletion (deletions state)"
      by (auto simp: executing_deletion_def)
    show ?thesis
      unfolding executing_queued_def
    proof (intro impI)
      assume "executing_deletion (deletions state')"
      from abort_entries_queued[OF executing[OF before[OF this]]] delete_snapshots_add_to_waiting
      show "\<forall>entry \<in> set (entries state'). \<forall>key status. shards entry key = Some status \<longrightarrow> status = Shard_queued"
        by simp
    qed
  next
    case (delete_snapshots_aborted_only targets)
    then have same: "deletions state' = deletions state" by simp
    show ?thesis
      unfolding executing_queued_def
    proof (intro impI)
      assume "executing_deletion (deletions state')"
      with same have "executing_deletion (deletions state)" by simp
      from abort_entries_queued[OF executing[OF this]] delete_snapshots_aborted_only
      show "\<forall>entry \<in> set (entries state'). \<forall>key status. shards entry key = Some status \<longrightarrow> status = Shard_queued"
        by simp
    qed
  next
    case (delete_snapshots_new_entry targets)
    show ?thesis
    proof (cases "executing_deletion (deletions state)")
      case True
      then show ?thesis
        using delete_snapshots_new_entry executing[OF True] abort_entries_queued
        unfolding executing_queued_def by simp
    next
      case False
      show ?thesis
      proof (cases "\<forall>entry \<in> set (abort_entries targets (entries state)). \<not> writing_to_repository entry")
        case True
        from no_writing_no_entries[OF follow_after_abort[OF follow[OF False]] True]
        show ?thesis
          using delete_snapshots_new_entry by (simp add: executing_queued_def)
      next
        case not_all: False
        then show ?thesis
          using delete_snapshots_new_entry \<open>\<not> executing_deletion (deletions state)\<close>
          by (auto simp: executing_queued_def executing_deletion_def split: if_splits)
      qed
    qed
  next
    case (finalize_snapshot_done snapshot_id generation before entry after)
    show ?thesis
    proof (cases "executing_deletion (deletions state)")
      case True
      with not_finalizing finalize_snapshot_done show ?thesis
        by (auto simp: sip_rely_input.simps)
    next
      case False
      show ?thesis
      proof (cases "executing_deletion (deletions state')")
        case False
        then show ?thesis by (simp add: executing_queued_def)
      next
        case True
        with finalize_snapshot_done have "executing_deletion
            (start_ready_deletions (map (rewrite_generations entry) before @ after) (deletions state))"
          by (simp add: finalize_snapshot_state_def Let_def executing_rebase_deletions)
        from start_ready_executing[OF this] \<open>\<not> executing_deletion (deletions state)\<close>
        have no_writing: "\<forall>other_entry \<in> set (map (rewrite_generations entry) before @ after).
                            \<not> writing_to_repository other_entry" by blast
        have "map (rewrite_generations entry) before @ after = []"
        proof (rule no_writing_no_entries[OF _ no_writing])
          fix key
          assume "Shard_queued \<in> set (chain key (map (rewrite_generations entry) before @ after))"
          then obtain queued_entry where qe: "queued_entry \<in> set (map (rewrite_generations entry) before @ after)"
            and "shards queued_entry key = Some Shard_queued" by (auto simp: chain_members)
          then obtain old_entry where old: "old_entry \<in> set before \<union> set after"
            and "shards old_entry key = Some Shard_queued"
          proof -
            from qe have "queued_entry \<in> rewrite_generations entry ` set before
                          \<or> queued_entry \<in> set after"
              by auto
            then show ?thesis
            proof
              assume "queued_entry \<in> rewrite_generations entry ` set before"
              then obtain earlier_entry where "earlier_entry \<in> set before" "queued_entry = rewrite_generations entry earlier_entry" by blast
              with rewrite_generations_active(1)[of entry earlier_entry key] \<open>shards queued_entry key = _\<close>
              show ?thesis using that by auto
            next
              assume "queued_entry \<in> set after"
              with \<open>shards queued_entry key = _\<close> show ?thesis using that by auto
            qed
          qed
          with finalize_snapshot_done have "Shard_queued \<in> set (chain key (entries state))"
            by (auto simp: chain_members)
          from follow[OF False this] obtain generation where
            "Shard_init generation \<in> set (chain key (entries state))" by blast
          then obtain init_entry where init_member: "init_entry \<in> set (entries state)"
            and init_shard: "shards init_entry key = Some (Shard_init generation)"
            by (auto simp: chain_members)
          from finalize_snapshot_done have finished_completed: "completed entry" by simp
          have "init_entry \<noteq> entry"
          proof
            assume "init_entry = entry"
            with init_shard have "shards entry key = Some (Shard_init generation)" by simp
            with completed_not_init[OF finished_completed, of key generation]
            show False by simp
          qed
          with \<open>init_entry \<in> set (entries state)\<close> finalize_snapshot_done
          have "init_entry \<in> set before \<union> set after" by auto
          then show
            "\<exists>generation. Shard_init generation \<in> set (chain key (map (rewrite_generations entry) before @ after))"
          proof
            assume "init_entry \<in> set before"
            with init_shard rewrite_generations_active(2)[of entry init_entry key generation]
            show ?thesis
              by (auto simp: chain_members intro!: bexI[of _ "rewrite_generations entry init_entry"])
          next
            assume "init_entry \<in> set after"
            with init_shard show ?thesis by (auto simp: chain_members intro!: bexI[of _ init_entry])
          qed
        qed
        then show ?thesis
          using finalize_snapshot_done
          by (simp add: executing_queued_def finalize_snapshot_state_def Let_def rebase_entries_def)
      qed
    qed
    next
    case (finalize_snapshot_failed snapshot_id expected before entry after)
    show ?thesis
    proof (cases "executing_deletion (deletions state)")
      case True
      with not_finalizing finalize_snapshot_failed
      show ?thesis
        by (auto simp: sip_rely_input.simps)
    next
      case False
      show ?thesis
      proof (cases "executing_deletion (deletions state')")
        case False
        then show ?thesis by (simp add: executing_queued_def)
      next
        case True
        with finalize_snapshot_failed have "executing_deletion
            (start_ready_deletions (map (rewrite_generations entry) before @ after) (deletions state))"
          by (simp add: finalize_snapshot_state_def Let_def executing_rebase_deletions)
        from start_ready_executing[OF this] \<open>\<not> executing_deletion (deletions state)\<close>
        have no_writing: "\<forall>other_entry \<in> set (map (rewrite_generations entry) before @ after).
                            \<not> writing_to_repository other_entry" by blast
        have "map (rewrite_generations entry) before @ after = []"
        proof (rule no_writing_no_entries[OF _ no_writing])
          fix key
          assume "Shard_queued \<in> set (chain key (map (rewrite_generations entry) before @ after))"
          then obtain queued_entry where qe: "queued_entry \<in> set (map (rewrite_generations entry) before @ after)"
            and "shards queued_entry key = Some Shard_queued" by (auto simp: chain_members)
          then obtain old_entry where old: "old_entry \<in> set before \<union> set after"
            and "shards old_entry key = Some Shard_queued"
          proof -
            from qe have "queued_entry \<in> rewrite_generations entry ` set before
                          \<or> queued_entry \<in> set after"
              by auto
            then show ?thesis
            proof
              assume "queued_entry \<in> rewrite_generations entry ` set before"
              then obtain earlier_entry where "earlier_entry \<in> set before" "queued_entry = rewrite_generations entry earlier_entry" by blast
              with rewrite_generations_active(1)[of entry earlier_entry key] \<open>shards queued_entry key = _\<close>
              show ?thesis using that by auto
            next
              assume "queued_entry \<in> set after"
              with \<open>shards queued_entry key = _\<close> show ?thesis using that by auto
            qed
          qed
          with finalize_snapshot_failed have "Shard_queued \<in> set (chain key (entries state))"
            by (auto simp: chain_members)
          from follow[OF False this] obtain init_generation where
            "Shard_init init_generation \<in> set (chain key (entries state))" by blast
          then obtain init_entry where init_member: "init_entry \<in> set (entries state)"
            and init_shard: "shards init_entry key = Some (Shard_init init_generation)"
            by (auto simp: chain_members)
          from finalize_snapshot_failed have finished_completed: "completed entry" by simp
          have "init_entry \<noteq> entry"
          proof
            assume "init_entry = entry"
            with init_shard have "shards entry key = Some (Shard_init init_generation)" by simp
            with completed_not_init[OF finished_completed, of key init_generation]
            show False by simp
          qed
          with \<open>init_entry \<in> set (entries state)\<close> finalize_snapshot_failed
          have "init_entry \<in> set before \<union> set after" by auto
          then show
            "\<exists>init_generation. Shard_init init_generation \<in> set (chain key (map (rewrite_generations entry) before @ after))"
          proof
            assume "init_entry \<in> set before"
            with init_shard rewrite_generations_active(2)[of entry init_entry key init_generation]
            show ?thesis
              by (auto simp: chain_members intro!: bexI[of _ "rewrite_generations entry init_entry"])
          next
            assume "init_entry \<in> set after"
            with init_shard show ?thesis by (auto simp: chain_members intro!: bexI[of _ init_entry])
          qed
        qed
        then show ?thesis
          using finalize_snapshot_failed
          by (simp add: executing_queued_def finalize_snapshot_state_def Let_def rebase_entries_def)
      qed
    qed
  next
    case (publish_delete_snapshots generation new_shard_generations)
    show ?thesis
    proof (unfold executing_queued_def, intro impI ballI allI)
      fix entry key status
      assume "entry \<in> set (entries state')" and "shards entry key = Some status"
      with publish_delete_snapshots have "entry \<in> set (rebase_entries
                                                           (safe_generation state)
                                                           generation
                                                           (entries state))"
        by (simp add: publish_delete_state_def Let_def)
      from rebase_entries_held[OF this] obtain other where "other \<in> set (entries state)" "shards other = shards entry"
        by blast
      with publish_delete_snapshots assms(3) \<open>shards entry key = Some status\<close>
      show "status = Shard_queued"
        by (cases key) (force simp: executing_queued_def)
    qed
  next
    case (finish_delete_snapshots generation before deletion after)
    show ?thesis
    proof (cases "executing_deletion (deletions state')")
      case False
      then show ?thesis by (simp add: executing_queued_def)
    next
      case True
      from finish_delete_snapshots have exec_old: "executing_deletion (deletions state)"
        by (auto simp: executing_deletion_def)
      from True finish_delete_snapshots have "executing_deletion (start_ready_deletions
            (start_queued_shards
                 (inflight_generation (repository_shard_generations state) (entries state))
                 {}
                 (entries state))
            (deletions_without_snapshots (deletion_snapshots deletion) (before @ after)))"
        by (simp add: finish_delete_state_def Let_def)
      from start_ready_executing[OF this] show ?thesis
      proof
        assume "executing_deletion (deletions_without_snapshots (deletion_snapshots deletion) (before @ after))"
        moreover from assms(2) have "deletion_queue_shape (deletions state)"
          by (simp add: exclusion_def)
        moreover from finish_delete_snapshots have dl: "deletions state = before @ deletion # after"
          and st: "deletion_state deletion = Delete_started" by blast+
        ultimately have False
          using finished_delete_not_executing[OF _ dl st] by blast
        then show ?thesis by simp
      next
        assume "\<forall>other_entry \<in> set (start_queued_shards
                                        (inflight_generation (repository_shard_generations state) (entries state))
                                        {}
                                        (entries state)).
                  \<not> writing_to_repository other_entry"
        from started_entries_writing[OF executing[OF exec_old] this]
        show ?thesis using finish_delete_snapshots
          by (simp add: executing_queued_def finish_delete_state_def Let_def)
      qed
    qed
    next
    case (finish_delete_failed expected before deletion after)
    show ?thesis
    proof (cases "executing_deletion (deletions state')")
      case False
      then show ?thesis by (simp add: executing_queued_def)
    next
      case True
      from finish_delete_failed have exec_old: "executing_deletion (deletions state)"
        by (auto simp: executing_deletion_def)
      from True finish_delete_failed have "executing_deletion (start_ready_deletions
            (start_queued_shards
                 (inflight_generation (repository_shard_generations state) (entries state))
                 {}
                 (entries state))
            ((before @ after)))"
        by (simp add: fail_delete_state_def Let_def)
      from start_ready_executing[OF this] show ?thesis
      proof
        assume "executing_deletion ((before @ after))"
        moreover from assms(2) have "deletion_queue_shape (deletions state)"
          by (simp add: exclusion_def)
        moreover from finish_delete_failed have dl: "deletions state = before @ deletion # after"
          and st: "deletion_state deletion = Delete_started" by blast+
        ultimately have False
          using failed_delete_not_executing[OF _ dl st] by blast
        then show ?thesis by simp
      next
        assume "\<forall>other_entry \<in> set (start_queued_shards
                                        (inflight_generation (repository_shard_generations state) (entries state))
                                        {}
                                        (entries state)).
                  \<not> writing_to_repository other_entry"
        from started_entries_writing[OF executing[OF exec_old] this]
        show ?thesis using finish_delete_failed
          by (simp add: executing_queued_def fail_delete_state_def Let_def)
      qed
    qed
  next
    case (resolve_safe_generation generation)
    show ?thesis unfolding executing_queued_def
    proof (intro impI ballI allI)
      fix entry key status
      assume ex: "executing_deletion (deletions state')" and mem: "entry \<in> set (entries state')"
        and st: "shards entry key = Some status"
      from ex resolve_safe_generation have exec: "executing_deletion (deletions state)"
        by (simp add: executing_rebase_deletions_same)
      from mem resolve_safe_generation
      have "entry \<in> set (rebase_entries (safe_generation state) generation (entries state))" by simp
      from rebase_entries_held[OF this] obtain other where
        other: "other \<in> set (entries state)" "shards other = shards entry" by blast
      from assms(3) exec other(1)
      have allq: "\<forall>index shard status. shards other (index, shard) = Some status \<longrightarrow> status = Shard_queued"
        by (auto simp: executing_queued_def)
      obtain index shard where key: "key = (index, shard)" by (cases key)
      from st other(2) key have "shards other (index, shard) = Some status" by simp
      then show "status = Shard_queued" using allq by blast
    qed
  qed (use assms(3) in \<open>auto simp: executing_queued_def executing_deletion_def\<close>)
qed

subsection \<open>The three obligations\<close>

lemma executing_queued_initial: "executing_queued initial_sip_state"
  by (simp add: executing_queued_def initial_sip_state_def executing_deletion_def)

lemma sip_guarantee_initial: "sip.guarantee_initial sip_guarantee"
  by (auto simp: sip.guarantee_initial_def sip_initial_def sip_guarantee_def queueing_initial
      exclusion_initial distinct_snapshots_initial executing_queued_initial)

lemma sip_guarantee_local_step: "sip.guarantee_local_step sip_guarantee"
  unfolding sip.guarantee_local_step_def sip.local_step_def sip_labelled_step_def sip_guarantee_def
  using queueing_preserved exclusion_preserved distinct_snapshots_preserved executing_queued_preserved
  by blast

lemma sip_guarantee_environment_step: "sip.guarantee_environment_step sip_guarantee"
  by (simp add: sip.guarantee_environment_step_def sip_guarantee_def)

theorem sip_guarantee_holds: "sip.reachable_state state shared \<Longrightarrow> sip_guarantee state shared"
  using sip.guarantee_holds[OF sip_guarantee_initial sip_guarantee_local_step sip_guarantee_environment_step] .

subsection \<open>The named guarantees\<close>

text \<open>
  SIP-G1: at most one shard snapshot of a shard is active, and later ones are queued in start
  order. In every reachable state, each shard's statuses across the entries in start order have
  an active or queued status followed only by queued ones.
\<close>

theorem sip_g1_one_active_shard_snapshot:
  "sip.reachable_state state shared \<Longrightarrow>
    \<forall>key. sorted_wrt chain_before (chain key (entries state))"
  using sip_guarantee_holds by (simp add: sip_guarantee_def queueing_def shard_queueing_def)

text \<open>
  SIP-G2: the generation in a shard's started marker is the generation of the latest completed shard
  snapshot of that shard before it, or the repository's generation for the shard if there is none.
\<close>

theorem sip_g2_generation_hand_over:
  assumes "sip.reachable_state state shared"
    and "chain key (entries state) = before @ Shard_init generation # after"
  shows "generation = latest_generation (repository_shard_generations state key) before"
proof -
  from sip_guarantee_holds[OF assms(1)] have "generation_hand_over state"
    by (simp add: sip_guarantee_def queueing_def)
  with assms(2) show ?thesis unfolding generation_hand_over_def by blast
qed

text \<open>
  SIP-G3: while a delete is executing no shard snapshot is active (so a snapshot created then has
  every shard queued) and no finalization is running. A delete reaches the executing state only in
  @{text delete_snapshots_new_entry} and @{text start_ready_deletions}, which require that no entry
  is writing to the repository.
\<close>

theorem sip_g3_delete_excludes_work:
  assumes "sip.reachable_state state shared" and "executing_deletion (deletions state)"
  shows "\<forall>entry \<in> set (entries state). \<not> has_init entry"
    and "\<forall>snapshot_id generation. write_task state \<noteq> Write_finalizing snapshot_id generation"
  using sip_guarantee_holds[OF assms(1)] assms(2)
  by (auto simp: sip_guarantee_def exclusion_def delete_excludes_work_def no_active_shard_while_executing_def)

text \<open>
  SIP-G4: a repository cleanup runs only when there is no snapshot entry and no delete entry, and
  then no write holds the slot.
\<close>

theorem sip_g4_cleanup_excludes_everything:
  assumes "sip.reachable_state state shared" and "cleanup state = Some generation"
  shows "entries state = []" and "deletions state = []"
    and "write_task state = Write_idle \<or> write_task state = Write_choosing"
proof -
  from sip_guarantee_holds[OF assms(1)] have exclusion: "exclusion state" by (simp add: sip_guarantee_def)
  with assms(2) show "entries state = []" "deletions state = []"
    by (auto simp: exclusion_def cleanup_excludes_operations_def)
  from cleanup_not_with_write[OF exclusion assms(2)]
  show "write_task state = Write_idle \<or> write_task state = Write_choosing" .
qed

text \<open>
  SIP-G5: at most one write holds the slot (it has one value). The write in the slot expects a
  generation not above the safe generation, no cleanup runs with it, a finalization in the slot is of a completed entry that
  is still there, and a delete in the slot is the executing one. Every snapshot and delete entry
  expects the safe generation.
\<close>

theorem sip_g5_one_root_writer:
  assumes "sip.reachable_state state shared"
  shows "write_task state = Write_finalizing snapshot_id generation \<Longrightarrow>
      generation \<le> safe_generation state
      \<and> cleanup state = None
      \<and> (\<exists>entry \<in> set (entries state). snapshot entry = snapshot_id \<and> completed entry)"
    and "write_task state = Write_deleting generation \<Longrightarrow>
      generation \<le> safe_generation state
      \<and> cleanup state = None
      \<and> executing_deletion (deletions state)"
    and "\<forall>entry \<in> set (entries state). repository_state_id entry = safe_generation state"
    and "\<forall>deletion \<in> set (deletions state). deletion_repository_state_id deletion = safe_generation state"
  using sip_guarantee_holds[OF assms]
  by (auto simp: sip_guarantee_def exclusion_def write_slot_exclusion_def operations_expect_safe_generation_def)

text \<open>
  SIP-G7: a delete entry never covers a snapshot that has a restore in progress, and a restore never
  starts for a snapshot that a delete entry covers. The first half is the clause; the second is
  the guard of @{text start_restore}, which no step can bypass, since the clause says the
  restores and the deletes stay disjoint.
\<close>

theorem sip_g7_restore_and_delete_disjoint:
  assumes "sip.reachable_state state shared"
  shows "\<forall>snapshot_id \<in> set (restores state). \<forall>deletion \<in> set (deletions state).
    snapshot_id \<notin> deletion_snapshots deletion"
  using sip_guarantee_holds[OF assms] by (simp add: sip_guarantee_def exclusion_def restores_not_deleted_def)

lemma sip_g7_restore_start_refused:
  assumes "deletion \<in> set (deletions state)" and "snapshot_id \<in> deletion_snapshots deletion"
  shows "\<not> sip_step state (Some (Receive_restore_marker (Restore_in_use snapshot_id))) state'"
  using assms by (auto elim: sip_step.cases)

text \<open>
  SIP-G7 for a clone: a snapshot that a delete entry covers is not cloned, and a snapshot that is the
  source of an entry (a clone in progress) is not a target of a delete request. Both are guards of
  the rules that no step bypasses. A request that an executing delete already covers is a no-op
  (@{const delete_covered}) and is excluded.
\<close>

lemma sip_g7_clone_of_deleted_refused:
  assumes "deletion \<in> set (deletions state)" and "source_id \<in> deletion_snapshots deletion"
  shows "\<not> sip_step state (Some (Create_snapshot snapshot_id (Some source_id) keys)) state'"
  using assms by (auto elim: sip_step.cases)

lemma sip_g7_delete_of_clone_source_refused:
  assumes "entry \<in> set (entries state)" and "clone_source entry = Some source_id"
    and "source_id \<in> targets" and "\<not> delete_covered state targets"
  shows "\<not> sip_step state (Some (Delete_snapshots targets)) state'"
proof
  assume "sip_step state (Some (Delete_snapshots targets)) state'"
  then show False
  proof (cases rule: sip_step.cases)
  qed (use assms in \<open>auto simp: delete_request_allowed_def\<close>)
qed

text \<open>
  SIP-G10: the commit of a finalization removes the snapshot's entry at once. Nothing waits for the
  cleanup tail that follows it: the machine has no state for the tail, and its next steps (a
  delete, a snapshot, a restore, the choice of the next write) do not consult one.
\<close>

theorem sip_g10_finalize_done_removes_entry:
  assumes "sip.reachable_state state shared"
    and "sip_step
             state
             (Some (Receive_finalize_response (Finalize_done snapshot_id generation)))
             state'"
  shows "snapshot_id \<notin> snapshot ` set (entries state')"
proof -
  from sip_guarantee_holds[OF assms(1)] have "distinct (map snapshot (entries state))"
    by (simp add: sip_guarantee_def distinct_snapshots_def)
  from assms(2) show ?thesis
  proof (cases rule: sip_step.cases)
    case (finalize_snapshot_done before entry after)
    with \<open>distinct (map snapshot (entries state))\<close>
    show ?thesis
      by (auto simp: finalize_snapshot_state_def Let_def rebase_entries_def rewrite_generations_def)
  qed
qed

end
