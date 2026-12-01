theory System_Snapshot_Status_Records
  imports System_Cleanup_Links
begin

text \<open>
  The initial generation of an active shard stays until the shard reports, so the statuses of the snapshots in progress name it exactly (link_snapshot_statuses_exact) and every shard snapshot in flight started from a generation that an entry of its snapshot holds (link_records_init).
\<close>

section \<open>The initial generation of an active shard stays until the shard reports\<close>

lemma hand_over_shard_init:
  "entry \<in> set entries_list \<Longrightarrow> shards entry key = Some (Shard_Snapshot_Status.Shard_init previous)
    \<Longrightarrow> \<exists>entry' \<in> set (hand_over_shard other shard_generation entries_list).
          snapshot entry' = snapshot entry
          \<and> shards entry' key = Some (Shard_Snapshot_Status.Shard_init previous)"
proof (induct entries_list)
  case Nil
  then show ?case by simp
next
  case (Cons first rest)
  show ?case
  proof (cases "shards first other = Some Shard_Snapshot_Status.Shard_queued")
    case True
    show ?thesis
    proof (cases "entry = first")
      case True': True
      with Cons.prems show ?thesis by (auto simp: has_active_def split: if_splits intro!: bexI[of _ entry])
    next
      case False
      with Cons.prems have "entry \<in> set rest" by auto
      with True Cons.prems show ?thesis by (auto simp: has_active_def)
    qed
  next
    case False
    with Cons show ?thesis by (auto simp: has_active_def)
  qed
qed

lemma start_queued_shards_init:
  "entry \<in> set entries_list \<Longrightarrow> shards entry key = Some (Shard_Snapshot_Status.Shard_init previous)
    \<Longrightarrow> \<exists>entry' \<in> set (start_queued_shards start_generation started entries_list).
          snapshot entry' = snapshot entry
          \<and> shards entry' key = Some (Shard_Snapshot_Status.Shard_init previous)"
proof (induct entries_list arbitrary: started)
  case Nil
  then show ?case by simp
next
  case (Cons first rest)
  show ?case
  proof (cases "entry = first")
    case True
    with Cons.prems show ?thesis
      by (auto simp: has_active_def Let_def intro!: bexI[of _ "first\<lparr>shards := \<lambda>key. if shards first key = Some Shard_Snapshot_Status.Shard_queued
                                                                                        \<and> key \<notin> started then Some (Shard_Snapshot_Status.Shard_init (start_generation key)) else shards first key\<rparr>"])
  next
    case False
    with Cons.prems have "entry \<in> set rest" by auto
    from Cons.hyps[OF this Cons.prems(2)] show ?thesis by (auto simp: Let_def)
  qed
qed

lemma rebase_entries_init:
  "entry \<in> set entries_list \<Longrightarrow> shards entry key = Some (Shard_Snapshot_Status.Shard_init previous)
    \<Longrightarrow> \<exists>entry' \<in> set (rebase_entries old_gen new_gen entries_list).
          snapshot entry' = snapshot entry
          \<and> shards entry' key = Some (Shard_Snapshot_Status.Shard_init previous)"
  by (auto simp: rebase_entries_def has_active_def split: if_splits intro!: bexI[of _ "if repository_state_id entry = old_gen then entry\<lparr>repository_state_id := new_gen\<rparr> else entry"])

lemma sip_step_init_stays:
  assumes "sip_step state event state'" and "entry \<in> set (entries state)" and "shards entry key = Some (Shard_Snapshot_Status.Shard_init previous)"
  shows "(\<exists>entry' \<in> set (entries state'). snapshot entry' = snapshot entry
                                          \<and> shards entry' key = Some (Shard_Snapshot_Status.Shard_init previous))
         \<or> (\<exists>outcome. event = Some (Receive_shard_result (Shard_snapshot_result
                                                              (snapshot entry)
                                                              (fst key)
                                                              (snd key)
                                                              outcome)))"
  using assms(1)
proof (cases rule: sip_step.cases)
  case (update_shard_snapshot_status snapshot_id index shard generation before entry0 after previous)
  from assms(2) update_shard_snapshot_status have "entry \<in> set before
                                                   \<or> entry = entry0
                                                   \<or> entry \<in> set after"
    by auto
  then show ?thesis
  proof (elim disjE)
    assume "entry \<in> set before"
    with update_shard_snapshot_status show ?thesis
      using assms(3) by (auto intro!: bexI[of _ entry])
  next
    assume "entry = entry0"
    show ?thesis
    proof (cases "key = (index, shard)")
      case True
      with update_shard_snapshot_status \<open>entry = entry0\<close>
      show ?thesis by auto
    next
      case False
      with update_shard_snapshot_status \<open>entry = entry0\<close> assms(3)
      show ?thesis
        by (auto simp: has_active_def intro!: bexI[of _ "entry\<lparr>shards := (shards entry)((index, shard) \<mapsto> Shard_Snapshot_Status.Shard_success generation)\<rparr>"])
    qed
  next
    assume "entry \<in> set after"
    from hand_over_shard_init[OF this assms(3), of "(index, shard)" generation] update_shard_snapshot_status
    show ?thesis by auto
  qed
next
  case (update_shard_snapshot_failed snapshot_id index shard before entry0 after previous)
  from assms(2) update_shard_snapshot_failed have "entry \<in> set before
                                                   \<or> entry = entry0
                                                   \<or> entry \<in> set after"
    by auto
  then show ?thesis
  proof (elim disjE)
    assume "entry \<in> set before"
    with update_shard_snapshot_failed show ?thesis
      using assms(3) by (auto intro!: bexI[of _ entry])
  next
    assume "entry = entry0"
    show ?thesis
    proof (cases "key = (index, shard)")
      case True
      with update_shard_snapshot_failed \<open>entry = entry0\<close>
      show ?thesis by auto
    next
      case False
      with update_shard_snapshot_failed \<open>entry = entry0\<close> assms(3)
      show ?thesis
        by (auto simp: has_active_def intro!: bexI[of _ "entry\<lparr>shards := (shards entry)((index, shard) \<mapsto> Shard_failed)\<rparr>"])
    qed
  next
    assume "entry \<in> set after"
    from hand_over_shard_init[OF this assms(3), of "(index, shard)" previous] update_shard_snapshot_failed
    show ?thesis by auto
  qed
next
  case (finalize_snapshot_done snapshot_id generation before entry0 after)
  from assms(2) finalize_snapshot_done have member: "entry \<in> set before
                                                     \<or> entry = entry0
                                                     \<or> entry \<in> set after"
    by auto
  have "entry \<noteq> entry0"
  proof
    assume "entry = entry0"
    from finalize_snapshot_done have comp: "completed entry0" by blast
    with \<open>entry = entry0\<close> assms(3) show False unfolding has_active_def using completed_not_init[OF comp] by blast
  qed
  with member have "entry \<in> set before \<or> entry \<in> set after" by blast
  then have mid: "\<exists>mid \<in> set (map (rewrite_generations entry0) before @ after).
        snapshot mid = snapshot entry
        \<and> shards mid key = Some (Shard_Snapshot_Status.Shard_init previous)"
  proof
    assume "entry \<in> set before"
    then have mem: "rewrite_generations entry0 entry \<in> set (map (rewrite_generations entry0) before @ after)"
      by auto
    have act: "shards (rewrite_generations entry0 entry) key = Some (Shard_Snapshot_Status.Shard_init previous)"
      using assms(3) rewrite_generations_active(2)[of entry0 entry key] by (auto simp: has_active_def)
    show ?thesis by (rule bexI[OF _ mem]) (simp add: rewrite_generations_snapshot act)
  next
    assume "entry \<in> set after"
    with assms(3) show ?thesis by (auto intro!: bexI[of _ entry])
  qed
  then obtain mid where m: "mid \<in> set (map (rewrite_generations entry0) before @ after)"
    "snapshot mid = snapshot entry" "shards mid key = Some (Shard_Snapshot_Status.Shard_init previous)" by blast
  from rebase_entries_init[OF m(1) m(3), of "safe_generation state" generation] obtain entry' where
    e': "entry' \<in> set (rebase_entries
                           (safe_generation state)
                           generation
                           (map (rewrite_generations entry0) before @ after))"
    "snapshot entry' = snapshot mid" "shards entry' key = Some (Shard_Snapshot_Status.Shard_init previous)" by blast
  have ent: "entries state' = rebase_entries
                                  (safe_generation state)
                                  generation
                                  (map (rewrite_generations entry0) before @ after)"
    by (simp add: finalize_snapshot_done finalize_snapshot_state_def Let_def)
  show ?thesis
    using e' m(2) ent by (auto intro!: disjI1 bexI[of _ entry'])
  next
  case (finalize_snapshot_failed snapshot_id expected before entry0 after)
  from assms(2) finalize_snapshot_failed have member: "entry \<in> set before
                                                       \<or> entry = entry0
                                                       \<or> entry \<in> set after"
    by auto
  have "entry \<noteq> entry0"
  proof
    assume "entry = entry0"
    from finalize_snapshot_failed have comp: "completed entry0" by blast
    with \<open>entry = entry0\<close> assms(3) show False unfolding has_active_def using completed_not_init[OF comp] by blast
  qed
  with member have "entry \<in> set before \<or> entry \<in> set after" by blast
  then have mid: "\<exists>mid \<in> set (map (rewrite_generations entry0) before @ after).
        snapshot mid = snapshot entry
        \<and> shards mid key = Some (Shard_Snapshot_Status.Shard_init previous)"
  proof
    assume "entry \<in> set before"
    then have mem: "rewrite_generations entry0 entry \<in> set (map (rewrite_generations entry0) before @ after)"
      by auto
    have act: "shards (rewrite_generations entry0 entry) key = Some (Shard_Snapshot_Status.Shard_init previous)"
      using assms(3) rewrite_generations_active(2)[of entry0 entry key] by (auto simp: has_active_def)
    show ?thesis by (rule bexI[OF _ mem]) (simp add: rewrite_generations_snapshot act)
  next
    assume "entry \<in> set after"
    with assms(3) show ?thesis by (auto intro!: bexI[of _ entry])
  qed
  then obtain mid where m: "mid \<in> set (map (rewrite_generations entry0) before @ after)"
    "snapshot mid = snapshot entry" "shards mid key = Some (Shard_Snapshot_Status.Shard_init previous)" by blast
  from rebase_entries_init[OF m(1) m(3), of "safe_generation state" "safe_generation state"] obtain entry' where
    e': "entry' \<in> set (rebase_entries
                           (safe_generation state)
                           (safe_generation state)
                           (map (rewrite_generations entry0) before @ after))"
    "snapshot entry' = snapshot mid" "shards entry' key = Some (Shard_Snapshot_Status.Shard_init previous)" by blast
  have ent: "entries state' = rebase_entries
                                  (safe_generation state)
                                  (safe_generation state)
                                  (map (rewrite_generations entry0) before @ after)"
    by (simp add: finalize_snapshot_failed finalize_snapshot_state_def Let_def)
  show ?thesis
    using e' m(2) ent by (auto intro!: disjI1 bexI[of _ entry'])
next
  case (publish_delete_snapshots generation new_shard_generations)
  from rebase_entries_init[OF assms(2,3), of "safe_generation state" generation] publish_delete_snapshots
  show ?thesis
    by (auto simp: publish_delete_state_def Let_def)
next
  case (finish_delete_snapshots generation before deletion after)
  from start_queued_shards_init[OF assms(2,3), of "inflight_generation (repository_shard_generations state) (entries state)" "{}"]
    finish_delete_snapshots
  show ?thesis
    by (auto simp: finish_delete_state_def fail_delete_state_def Let_def)
  next
  case (finish_delete_failed expected before deletion after)
  from start_queued_shards_init[OF assms(2,3), of "inflight_generation (repository_shard_generations state) (entries state)" "{}"]
    finish_delete_failed
  show ?thesis
    by (auto simp: fail_delete_state_def Let_def)
next
  case (resolve_safe_generation generation)
  from rebase_entries_init[OF assms(2,3), of "safe_generation state" generation] resolve_safe_generation
  show ?thesis
    by auto
next
  case (delete_snapshots_add_to_waiting targets before deletion after)
  from abort_entries_init[OF assms(2,3), of targets] delete_snapshots_add_to_waiting
  show ?thesis by auto
next
  case (delete_snapshots_new_entry targets)
  from abort_entries_init[OF assms(2,3), of targets] delete_snapshots_new_entry
  show ?thesis by auto
next
  case (delete_snapshots_aborted_only targets)
  from abort_entries_init[OF assms(2,3), of targets] delete_snapshots_aborted_only
  show ?thesis by auto
qed (use assms(2,3) in \<open>auto intro!: bexI[of _ entry]\<close>)


section \<open>The statuses name the initial generation of an active shard\<close>

definition link_snapshot_statuses_exact :: "system \<Rightarrow> bool"
  where "link_snapshot_statuses_exact sys =
    (\<forall>snapshot_id index shard previous.
       Init_shard_snapshot_status snapshot_id index shard previous \<in> system_snapshot_statuses (system_common sys)
       \<longrightarrow> (\<exists>entry \<in> set (entries (system_sip sys)). snapshot entry = snapshot_id
                                                   \<and> shards entry (index, shard) = Some (Shard_Snapshot_Status.Shard_init previous)))"

lemma link_snapshot_statuses_exact_initial:
  assumes "system_initial sys"
  shows "link_snapshot_statuses_exact sys"
  using assms by (simp add: link_snapshot_statuses_exact_def system_initial_def shard_initial_def shard_view_def)

lemma link_snapshot_statuses_exact_step:
  assumes "link_snapshot_statuses_exact sys" and "system_step participants sys sys'"
  shows "link_snapshot_statuses_exact sys'"
  unfolding link_snapshot_statuses_exact_def
proof (intro allI impI)
  fix snapshot_id index shard previous
  assume status: "Init_shard_snapshot_status snapshot_id index shard previous \<in> system_snapshot_statuses (system_common sys')"
  show "\<exists>entry \<in> set (entries (system_sip sys')). snapshot entry = snapshot_id
                                                  \<and> shards entry (index, shard) = Some (Shard_Snapshot_Status.Shard_init previous)"
  proof (cases "Init_shard_snapshot_status snapshot_id index shard previous \<in> system_snapshot_statuses (system_common sys)")
    case True
    with assms(1) obtain entry where member: "entry \<in> set (entries (system_sip sys))"
      and named: "snapshot entry = snapshot_id" and active: "shards entry (index, shard) = Some (Shard_Snapshot_Status.Shard_init previous)"
      using assms(1)[unfolded link_snapshot_statuses_exact_def, rule_format, OF True] by blast
    show ?thesis
    proof (cases "Sip_component \<in> participants")
      case False
      from system_step_frame_locals[OF assms(2)] False
      have "system_sip sys' = system_sip sys" by simp
      with member named active show ?thesis by auto
    next
      case True
      from system_step_sip_result[OF assms(2)] show ?thesis
      proof (elim disjE)
        assume "entries (system_sip sys') = entries (system_sip sys)"
        with member named active show ?thesis by auto
      next
        assume "system_restart sys sys'"
        with status show ?thesis by simp
      next
        assume "\<exists>event. sip_step (system_sip sys) event (system_sip sys')
                        \<and> (\<forall>result. event = Some (Receive_shard_result result)
                             \<longrightarrow> (\<exists>shard_after shared_after.
                                    shard_snapshotter_step
                                        (system_shard sys)
                                        (shard_view (system_common sys))
                                        (Some result)
                                        shard_after
                                        shared_after
                                    \<and> system_snapshot_statuses (system_common sys') = shard_snapshot_statuses shared_after))"
        then obtain event where step: "sip_step (system_sip sys) event (system_sip sys')"
          and received: "\<forall>result. event = Some (Receive_shard_result result)
                       \<longrightarrow> (\<exists>shard_after shared_after.
                              shard_snapshotter_step
                                  (system_shard sys)
                                  (shard_view (system_common sys))
                                  (Some result)
                                  shard_after
                                  shared_after
                              \<and> system_snapshot_statuses (system_common sys') = shard_snapshot_statuses shared_after)"
          by blast
        from sip_step_init_stays[OF step member active]
        show ?thesis
        proof (elim disjE)
          assume "\<exists>entry' \<in> set (entries (system_sip sys')). snapshot entry' = snapshot entry
                                                             \<and> shards entry' (index, shard) = Some (Shard_Snapshot_Status.Shard_init previous)"
          with named show ?thesis by auto
        next
          assume "\<exists>outcome. event = Some (Receive_shard_result
                              (Shard_snapshot_result
                                   (snapshot entry)
                                   (fst (index, shard))
                                   (snd (index, shard))
                                   outcome))"
          then obtain outcome where "event = Some (Receive_shard_result
                              (Shard_snapshot_result (snapshot entry) index shard outcome))" by auto
          from received[rule_format, OF this] obtain shard_after shared_after where
            "shard_snapshotter_step
                 (system_shard sys)
                 (shard_view (system_common sys))
                 (Some (Shard_snapshot_result (snapshot entry) index shard outcome))
                 shard_after
                 shared_after"
            and "system_snapshot_statuses (system_common sys') = shard_snapshot_statuses shared_after" by blast
          from shard_result_removes_snapshot_statuses[OF this(1)] this(2) status named
          show ?thesis by auto
        qed
      qed
    qed
  next
    case False
    from system_snapshot_statuses_new[OF assms(2) status False init_status_not_clone]
    show ?thesis
      by (auto simp: has_active_def)
  qed
qed


section \<open>The shard snapshots in flight and the generation they started from\<close>

lemma held_blob_stays:
  assumes guarantee: "system_guarantee sys" and unlisted: "link_held_unlisted sys"
    and step: "system_step participants sys sys'"
    and held: "held_generation sys index shard uuid"
    and present: "system_store (system_common sys) (Shard_generation_blob index shard uuid) = Some content"
  shows "system_store (system_common sys') (Shard_generation_blob index shard uuid) = Some content"
  using system_step_store_removed[OF guarantee step]
proof
  assume "store_extends (system_store (system_common sys)) (system_store (system_common sys'))"
  with present show ?thesis by (auto simp: store_extends_def)
next
  assume "\<exists>removed key entry.
      removal_records (system_removal sys) key = Some entry
      \<and> removed \<subseteq> removal_blobs_left entry
      \<and> removed \<inter> system_protected (removal_shared_of sys) = {}
      \<and> system_store (system_common sys') = delete_blobs_effect removed (system_store (system_common sys))"
  then obtain removed key entry where
    entry: "removal_records (system_removal sys) key = Some entry"
    and left: "removed \<subseteq> removal_blobs_left entry"
    and store: "system_store (system_common sys') = delete_blobs_effect removed (system_store (system_common sys))"
    by blast
  from unlisted[unfolded link_held_unlisted_def, rule_format, OF entry held] left
  have "Shard_generation_blob index shard uuid \<notin> removed" by (auto simp: generation_blobs_def)
  with store present show ?thesis by (simp add: delete_blobs_effect_def)
qed

text \<open>
  The history a shard snapshot read is the entries of the generation blob the master's status named
  as the previous generation: empty for a shard with no generation, else the content of that blob.
\<close>

definition history_follows ::
  "repository_blob_store \<Rightarrow> index_id \<times> shard_id \<Rightarrow> shard_snapshot_files \<Rightarrow> shard_generation \<Rightarrow> bool"
  where "history_follows store key history generation_before =
    ((generation_before = New_shard_generation \<and> history = Map.empty)
     \<or> (\<exists>previous. generation_before = Shard_generation previous
                   \<and> store (Shard_generation_blob (fst key) (snd key) previous)
                       = Some (Shard_generation_content history)))"

text \<open>The history ghost of a position that holds one.\<close>

primrec record_history :: "shard_snapshot \<Rightarrow> shard_snapshot_files option"
  where "record_history (Read_history snapshot_id index shard previous) = None"
  | "record_history (Write_generation snapshot_id index shard history) = Some history"
  | "record_history (Upload_data snapshot_id index shard new files outstanding history) = Some history"
  | "record_history (Report_result snapshot_id index shard new history) = Some history"
  | "record_history (Clone_write_snapshot snapshot_id index shard history files) = Some history"
  | "record_history (Clone_write_generation snapshot_id index shard history files) = Some history"

primrec record_previous_ok ::
  "repository_blob_store \<Rightarrow> index_id \<times> shard_id \<Rightarrow> shard_snapshot \<Rightarrow> shard_generation \<Rightarrow> bool"
  where "record_previous_ok
             store
             key
             (Read_history snapshot_id index shard previous)
             generation_before
         =
           (generation_before = Shard_generation previous)"
  | "record_previous_ok
         store
         key
         (Write_generation snapshot_id index shard history)
         generation_before
     =
       history_follows store key history generation_before"
  | "record_previous_ok
         store
         key
         (Upload_data snapshot_id index shard new files outstanding history)
         generation_before
     =
       history_follows store key history generation_before"
  | "record_previous_ok
         store
         key
         (Report_result snapshot_id index shard new history)
         generation_before
     =
       history_follows store key history generation_before"
  | "record_previous_ok
         store
         key
         (Clone_write_snapshot snapshot_id index shard history files)
         generation_before
     =
       history_follows store key history generation_before"
  | "record_previous_ok
         store
         key
         (Clone_write_generation snapshot_id index shard history files)
         generation_before
     =
       history_follows store key history generation_before"

lemma record_previous_ok_history:
  assumes "record_history operation = Some history"
  shows "record_previous_ok store key operation generation_before
         \<longleftrightarrow> history_follows store key history generation_before"
  using assms by (cases operation) auto

definition link_records_init :: "system \<Rightarrow> bool"
  where "link_records_init sys =
    (\<forall>key operation. system_shard sys key = Some operation
       \<longrightarrow> (\<exists>generation_before entry. entry \<in> set (entries (system_sip sys))
                                    \<and> snapshot entry = fst (shard_position_target operation)
                                    \<and> shards entry key = Some (Shard_Snapshot_Status.Shard_init generation_before)
                                    \<and> record_previous_ok
                                          (system_store (system_common sys))
                                          key
                                          operation
                                          generation_before))"

lemma link_records_init_initial:
  assumes "system_initial sys"
  shows "link_records_init sys"
  using assms by (simp add: link_records_init_def system_initial_def shard_initial_def)

lemma history_follows_stays:
  assumes guarantee: "system_guarantee sys" and unlisted: "link_held_unlisted sys"
    and step: "system_step participants sys sys'"
    and entry: "entry \<in> set (entries (system_sip sys))"
    and init: "shards entry key = Some (Shard_Snapshot_Status.Shard_init generation_before)"
    and ok: "history_follows (system_store (system_common sys)) key history generation_before"
  shows "history_follows (system_store (system_common sys')) key history generation_before"
  using ok unfolding history_follows_def
proof (elim disjE exE conjE)
  fix previous
  assume gen: "generation_before = Shard_generation previous"
    and present: "system_store (system_common sys) (Shard_generation_blob
                                                        (fst key)
                                                        (snd key)
                                                        previous)
                  =
                   Some (Shard_generation_content history)"
  from entry init gen have "held_generation sys (fst key) (snd key) previous"
    by (auto simp: held_generation_def shard_held_def)
  from held_blob_stays[OF guarantee unlisted step this present] gen
  show "generation_before = New_shard_generation \<and> history = Map.empty
        \<or> (\<exists>previous. generation_before = Shard_generation previous
                      \<and> system_store (system_common sys')
                          (Shard_generation_blob (fst key) (snd key) previous)
                          = Some (Shard_generation_content history))" by blast
qed blast

lemma record_previous_ok_stays:
  assumes guarantee: "system_guarantee sys" and unlisted: "link_held_unlisted sys"
    and step: "system_step participants sys sys'"
    and entry: "entry \<in> set (entries (system_sip sys))"
    and init: "shards entry key = Some (Shard_Snapshot_Status.Shard_init generation_before)"
    and ok: "record_previous_ok (system_store (system_common sys)) key operation generation_before"
  shows "record_previous_ok (system_store (system_common sys')) key operation generation_before"
  using ok history_follows_stays[OF guarantee unlisted step entry init] by (cases operation) auto

lemma shard_step_records_init:
  assumes step: "shard_snapshotter_step records shared event records' shared'"
    and present: "records' key = Some operation'"
  shows "records key = Some operation'
         \<or> (\<exists>snapshot_id previous history. records key = Some (Read_history
                                                                   snapshot_id
                                                                   (fst key)
                                                                   (snd key)
                                                                   previous)
                                           \<and> operation' = Write_generation
                                                              snapshot_id
                                                              (fst key)
                                                              (snd key)
                                                              history
                                           \<and> shard_store shared (Shard_generation_blob
                                                                     (fst key)
                                                                     (snd key)
                                                                     previous)
                                             =
                                              Some (Shard_generation_content history))
         \<or> (\<exists>operation. records key = Some operation
                        \<and> fst (shard_position_target operation) = fst (shard_position_target operation')
                        \<and> (\<forall>snapshot_id index shard previous. operation' \<noteq> Read_history
                                                                               snapshot_id
                                                                               index
                                                                               shard
                                                                               previous)
                        \<and> (\<forall>snapshot_id index shard history. operation' \<noteq> Write_generation
                                                                              snapshot_id
                                                                              index
                                                                              shard
                                                                              history)
                        \<and> (\<forall>history. record_history operation' = Some history
                                \<longrightarrow> record_history operation = Some history))
         \<or> (records key = None
            \<and> (\<exists>snapshot_id previous. Init_shard_snapshot_status
                                          snapshot_id
                                          (fst key)
                                          (snd key)
                                          previous \<in> shard_snapshot_statuses shared
                                      \<and> operation' = shard_start_position
                                                         snapshot_id
                                                         (fst key)
                                                         (snd key)
                                                         previous))
         \<or> (records key = None
            \<and> (\<exists>snapshot_id previous history files. Init_shard_snapshot_status
                                                        snapshot_id
                                                        (fst key)
                                                        (snd key)
                                                        (Shard_generation previous) \<in> shard_snapshot_statuses shared
                                                    \<and> operation' = Clone_write_snapshot
                                                                       snapshot_id
                                                                       (fst key)
                                                                       (snd key)
                                                                       history
                                                                       files
                                                    \<and> shard_store shared (Shard_generation_blob
                                                                              (fst key)
                                                                              (snd key)
                                                                              previous)
                                                      =
                                                       Some (Shard_generation_content history)))"
  using assms
  unfolding shard_snapshotter_step_def start_shard_snapshot_def read_shard_generation_blob_def
    write_generation_blob_def upload_data_blob_def write_shard_level_snapshot_blob_def
    report_shard_result_def fail_shard_snapshot_def fail_read_history_def fail_write_generation_def fail_upload_data_def fail_write_shard_level_snapshot_blob_def start_shard_clone_def write_clone_snapshot_blob_def write_clone_generation_blob_def fail_write_clone_snapshot_blob_def fail_write_clone_generation_blob_def abandon_shard_snapshot_def answer_shard_status_def read_blob_def
  by (elim disjE exE conjE) (auto split: if_splits option.splits)

lemma init_survives:
  assumes "entry \<in> set (entries (system_sip sys))"
    and "shards entry key = Some (Shard_Snapshot_Status.Shard_init generation_before)"
    and "same_except_slot (system_sip sys) (system_sip sys')
         \<or> (\<exists>event. sip_step (system_sip sys) event (system_sip sys')
                    \<and> (\<forall>result. event \<noteq> Some (Receive_shard_result result)))"
  shows "\<exists>entry' \<in> set (entries (system_sip sys')). snapshot entry' = snapshot entry
                                                    \<and> shards entry' key = Some (Shard_Snapshot_Status.Shard_init generation_before)"
  using assms(3)
proof
  assume "same_except_slot (system_sip sys) (system_sip sys')"
  with assms(1,2) show ?thesis by (auto simp: same_except_slot_def)
next
  assume "\<exists>event. sip_step (system_sip sys) event (system_sip sys')
                  \<and> (\<forall>result. event \<noteq> Some (Receive_shard_result result))"
  then obtain event where step: "sip_step (system_sip sys) event (system_sip sys')"
    and not_result: "\<forall>result. event \<noteq> Some (Receive_shard_result result)" by blast
  from sip_step_init_stays[OF step assms(1,2)] not_result
  show ?thesis by auto
qed

lemma init_survives_result:
  assumes "entry \<in> set (entries (system_sip sys))"
    and "shards entry key = Some (Shard_Snapshot_Status.Shard_init generation_before)"
    and "sip_step (system_sip sys) (Some (Receive_shard_result result)) (system_sip sys')"
    and "shard_snapshotter_step (system_shard sys) shared (Some result) shard_after shared_after"
    and "shard_after key = Some operation'"
  shows "\<exists>entry' \<in> set (entries (system_sip sys')). snapshot entry' = snapshot entry
                                                    \<and> shards entry' key = Some (Shard_Snapshot_Status.Shard_init generation_before)"
proof -
  from sip_step_init_stays[OF assms(3,1,2)] show ?thesis
  proof
    assume "\<exists>entry' \<in> set (entries (system_sip sys')). snapshot entry' = snapshot entry
                                                       \<and> shards entry' key = Some (Shard_Snapshot_Status.Shard_init generation_before)"
    then show ?thesis .
  next
    assume "\<exists>outcome. Some (Receive_shard_result result) = Some (Receive_shard_result
         (Shard_snapshot_result (snapshot entry) (fst key) (snd key) outcome))"
    then have result: "\<exists>outcome. result = Shard_snapshot_result
                                              (snapshot entry)
                                              (fst key)
                                              (snd key)
                                              outcome" by simp
    from shard_step_report[OF assms(4)[unfolded]] result
    obtain snapshot_id index shard outcome where
      "result = Shard_snapshot_result snapshot_id index shard outcome"
      and cleared: "shard_after (index, shard) = None" by blast
    with result assms(5) show ?thesis by (cases key) auto
  qed
qed

lemma link_records_init_step:
  assumes guarantee: "system_guarantee sys" and unlisted: "link_held_unlisted sys"
    and statuses: "link_snapshot_statuses_exact sys" and records: "link_records_init sys"
    and step: "system_step participants sys sys'"
  shows "link_records_init sys'"
  unfolding link_records_init_def
proof (intro allI impI)
  fix key operation'
  assume present': "system_shard sys' key = Some operation'"
  have stays: "\<And>entry generation_before operation.
      entry \<in> set (entries (system_sip sys))
      \<Longrightarrow> shards entry key = Some (Shard_Snapshot_Status.Shard_init generation_before)
      \<Longrightarrow> record_previous_ok (system_store (system_common sys)) key operation generation_before
      \<Longrightarrow> record_previous_ok (system_store (system_common sys')) key operation generation_before"
    using record_previous_ok_stays[OF guarantee unlisted step] by blast
  from system_step_shard_sip[OF step] show "\<exists>generation_before entry. entry \<in> set (entries (system_sip sys'))
                                                                      \<and> snapshot entry = fst (shard_position_target operation')
                                                                      \<and> shards entry key = Some (Shard_Snapshot_Status.Shard_init generation_before)
                                                                      \<and> record_previous_ok
                                                                            (system_store (system_common sys'))
                                                                            key
                                                                            operation'
                                                                            generation_before"
  proof (elim disjE)
    assume "system_restart sys sys' \<and> system_shard sys' = system_shard sys"
    with present' show ?thesis by (cases key) auto
  next
    assume branch: "system_shard sys' = system_shard sys
                    \<and> (same_except_slot (system_sip sys) (system_sip sys')
                       \<or> (\<exists>event. sip_step (system_sip sys) event (system_sip sys')
                                  \<and> (\<forall>result. event \<noteq> Some (Receive_shard_result result))))"
    from branch present' have old: "system_shard sys key = Some operation'" by simp
    from records[unfolded link_records_init_def, rule_format, OF old]
    obtain generation_before entry where
      member: "entry \<in> set (entries (system_sip sys))" and named: "snapshot entry = fst (shard_position_target operation')"
      and init: "shards entry key = Some (Shard_Snapshot_Status.Shard_init generation_before)"
      and ok: "record_previous_ok
                   (system_store (system_common sys))
                   key
                   operation'
                   generation_before" by blast
    from init_survives[OF member init] branch obtain entry' where
      entry': "entry' \<in> set (entries (system_sip sys'))" "snapshot entry' = snapshot entry"
      "shards entry' key = Some (Shard_Snapshot_Status.Shard_init generation_before)" by blast
    from stays[OF member init ok] entry' named show ?thesis
      by (intro exI[of _ generation_before] exI[of _ entry']) simp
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
      and after: "system_shard sys' = shard_after"
      and rest: "(event = None \<and> system_sip sys' = system_sip sys)
                 \<or> (\<exists>result. event = Some result
                             \<and> sip_step
                                   (system_sip sys)
                                   (Some (Receive_shard_result result))
                                   (system_sip sys'))"
      by blast
    from present' after have pa: "shard_after key = Some operation'" by simp
    have survive: "\<And>entry generation_before. entry \<in> set (entries (system_sip sys))
        \<Longrightarrow> shards entry key = Some (Shard_Snapshot_Status.Shard_init generation_before)
        \<Longrightarrow> \<exists>entry' \<in> set (entries (system_sip sys')). snapshot entry' = snapshot entry
                                                     \<and> shards entry' key = Some (Shard_Snapshot_Status.Shard_init generation_before)"
    proof -
      fix entry generation_before
      assume member: "entry \<in> set (entries (system_sip sys))"
        and init: "shards entry key = Some (Shard_Snapshot_Status.Shard_init generation_before)"
      from rest show "\<exists>entry' \<in> set (entries (system_sip sys')). snapshot entry' = snapshot entry
                                                                 \<and> shards entry' key = Some (Shard_Snapshot_Status.Shard_init generation_before)"
      proof
        assume "event = None \<and> system_sip sys' = system_sip sys"
        with member init show ?thesis by auto
      next
        assume "\<exists>result. event = Some result
                         \<and> sip_step
                               (system_sip sys)
                               (Some (Receive_shard_result result))
                               (system_sip sys')"
        then obtain result where ev: "event = Some result"
          and sstep': "sip_step
                           (system_sip sys)
                           (Some (Receive_shard_result result))
                           (system_sip sys')" by blast
        from sstep ev have "shard_snapshotter_step
                                (system_shard sys)
                                (shard_view (system_common sys))
                                (Some result)
                                shard_after
                                shared_after" by simp
        from init_survives_result[OF member init sstep' this pa]
        show ?thesis .
      qed
    qed
    note shapes = shard_step_records_init[OF sstep pa]
    consider (same) "system_shard sys key = Some operation'"
      | (read) snapshot_id previous history where
          "system_shard sys key = Some (Read_history snapshot_id (fst key) (snd key) previous)"
          "operation' = Write_generation snapshot_id (fst key) (snd key) history"
          "shard_store (shard_view (system_common sys)) (Shard_generation_blob
                                                             (fst key)
                                                             (snd key)
                                                             previous)
           =
            Some (Shard_generation_content history)"
      | (other) operation where
          "system_shard sys key = Some operation"
          "fst (shard_position_target operation) = fst (shard_position_target operation')"
          "\<forall>snapshot_id index shard previous. operation' \<noteq> Read_history
                                                               snapshot_id
                                                               index
                                                               shard
                                                               previous"
          "\<forall>snapshot_id index shard history. operation' \<noteq> Write_generation
                                                              snapshot_id
                                                              index
                                                              shard
                                                              history"
          "\<forall>history. record_history operation' = Some history \<longrightarrow> record_history operation = Some history"
      | (start) snapshot_id previous where
          "system_shard sys key = None"
          "Init_shard_snapshot_status snapshot_id (fst key) (snd key) previous \<in> shard_snapshot_statuses (shard_view (system_common sys))"
          "operation' = shard_start_position snapshot_id (fst key) (snd key) previous"
      | (clone_start) snapshot_id previous history files where
          "system_shard sys key = None"
          "Init_shard_snapshot_status snapshot_id (fst key) (snd key) (Shard_generation previous)
             \<in> shard_snapshot_statuses (shard_view (system_common sys))"
          "operation' = Clone_write_snapshot snapshot_id (fst key) (snd key) history files"
          "shard_store (shard_view (system_common sys)) (Shard_generation_blob
                                                             (fst key)
                                                             (snd key)
                                                             previous)
           =
            Some (Shard_generation_content history)"
      using shapes by blast
    then show ?thesis
    proof cases
      case same
      from records[unfolded link_records_init_def, rule_format, OF same]
      obtain generation_before entry where
        member: "entry \<in> set (entries (system_sip sys))" and named: "snapshot entry = fst (shard_position_target operation')"
        and init: "shards entry key = Some (Shard_Snapshot_Status.Shard_init generation_before)"
        and ok: "record_previous_ok
                     (system_store (system_common sys))
                     key
                     operation'
                     generation_before" by blast
      from survive[OF member init] obtain entry' where
        entry': "entry' \<in> set (entries (system_sip sys'))" "snapshot entry' = snapshot entry"
        "shards entry' key = Some (Shard_Snapshot_Status.Shard_init generation_before)" by blast
      from stays[OF member init ok] entry' named show ?thesis
        by (intro exI[of _ generation_before] exI[of _ entry']) simp
    next
      case read
      then have read: "system_shard sys key = Some (Read_history
                                                        snapshot_id
                                                        (fst key)
                                                        (snd key)
                                                        previous)"
        and op: "operation' = Write_generation snapshot_id (fst key) (snd key) history"
        and content: "shard_store (shard_view (system_common sys)) (Shard_generation_blob
                                                                        (fst key)
                                                                        (snd key)
                                                                        previous)
                      =
                       Some (Shard_generation_content history)" by simp_all
      from records[unfolded link_records_init_def, rule_format, OF read]
      obtain generation_before entry where
        member: "entry \<in> set (entries (system_sip sys))" and named: "snapshot entry = snapshot_id"
        and init: "shards entry key = Some (Shard_Snapshot_Status.Shard_init generation_before)"
        and ok: "generation_before = Shard_generation previous" by auto
      from survive[OF member init] obtain entry' where
        entry': "entry' \<in> set (entries (system_sip sys'))" "snapshot entry' = snapshot entry"
        "shards entry' key = Some (Shard_Snapshot_Status.Shard_init generation_before)" by blast
      have ok': "record_previous_ok
                     (system_store (system_common sys))
                     key
                     operation'
                     generation_before"
        using op ok content by (auto simp: shard_view_def history_follows_def)
      from stays[OF member init ok'] entry' named op
      show ?thesis
        by (intro exI[of _ generation_before] exI[of _ entry']) simp
    next
      case other
      then have old: "system_shard sys key = Some operation"
        and target: "fst (shard_position_target operation) = fst (shard_position_target operation')"
        and no_read: "\<forall>snapshot_id index shard previous. operation' \<noteq> Read_history
                                                                          snapshot_id
                                                                          index
                                                                          shard
                                                                          previous"
        and no_write: "\<forall>snapshot_id index shard history. operation' \<noteq> Write_generation
                                                                          snapshot_id
                                                                          index
                                                                          shard
                                                                          history"
        and hist: "\<forall>history. record_history operation' = Some history \<longrightarrow> record_history operation = Some history"
        by simp_all
      from records[unfolded link_records_init_def, rule_format, OF old]
      obtain generation_before entry where
        member: "entry \<in> set (entries (system_sip sys))" and named: "snapshot entry = fst (shard_position_target operation)"
        and init: "shards entry key = Some (Shard_Snapshot_Status.Shard_init generation_before)"
        and ok_old: "record_previous_ok
                         (system_store (system_common sys))
                         key
                         operation
                         generation_before" by blast
      note ok_old' = stays[OF member init ok_old]
      from survive[OF member init] obtain entry' where
        entry': "entry' \<in> set (entries (system_sip sys'))" "snapshot entry' = snapshot entry"
        "shards entry' key = Some (Shard_Snapshot_Status.Shard_init generation_before)" by blast
      have ok': "record_previous_ok
                     (system_store (system_common sys'))
                     key
                     operation'
                     generation_before"
        using no_read no_write hist ok_old' by (cases operation'; cases operation) auto
      from entry' named target ok' show ?thesis
        by (intro exI[of _ generation_before] exI[of _ entry']) simp
    next
      case start
      then have status: "Init_shard_snapshot_status snapshot_id (fst key) (snd key) previous \<in> system_snapshot_statuses (system_common sys)"
        and op: "operation' = shard_start_position snapshot_id (fst key) (snd key) previous"
        by (simp_all add: shard_view_def)
      from statuses[unfolded link_snapshot_statuses_exact_def, rule_format, OF status]
      obtain entry where
        member: "entry \<in> set (entries (system_sip sys))" and named: "snapshot entry = snapshot_id"
        and init: "shards entry (fst key, snd key) = Some (Shard_Snapshot_Status.Shard_init previous)" by blast
      from init have init': "shards entry key = Some (Shard_Snapshot_Status.Shard_init previous)" by simp
      from survive[OF member init'] obtain entry' where
        entry': "entry' \<in> set (entries (system_sip sys'))" "snapshot entry' = snapshot entry"
        "shards entry' key = Some (Shard_Snapshot_Status.Shard_init previous)" by blast
      have a: "record_previous_ok (system_store (system_common sys')) key operation' previous"
        using op by (cases previous) (auto simp: history_follows_def)
      have b: "snapshot entry = fst (shard_position_target operation')"
        using op named by (cases previous) auto
      have c: "snapshot entry' = fst (shard_position_target operation')" using entry'(2) b by simp
      show ?thesis using entry'(1,3) c a by blast
    next
      case clone_start
      then have status: "Init_shard_snapshot_status
                             snapshot_id
                             (fst key)
                             (snd key)
                             (Shard_generation previous)
                           \<in> system_snapshot_statuses (system_common sys)"
        and op: "operation' = Clone_write_snapshot snapshot_id (fst key) (snd key) history files"
        and content: "system_store (system_common sys) (Shard_generation_blob
                                                            (fst key)
                                                            (snd key)
                                                            previous)
                      =
                       Some (Shard_generation_content history)"
        by (simp_all add: shard_view_def)
      from statuses[unfolded link_snapshot_statuses_exact_def, rule_format, OF status]
      obtain entry where
        member: "entry \<in> set (entries (system_sip sys))" and named: "snapshot entry = snapshot_id"
        and init: "shards entry (fst key, snd key) = Some (Shard_Snapshot_Status.Shard_init (Shard_generation previous))" by blast
      from init have init': "shards entry key = Some (Shard_Snapshot_Status.Shard_init (Shard_generation previous))" by simp
      from survive[OF member init'] obtain entry' where
        entry': "entry' \<in> set (entries (system_sip sys'))" "snapshot entry' = snapshot entry"
        "shards entry' key = Some (Shard_Snapshot_Status.Shard_init (Shard_generation previous))" by blast
      have ok0: "record_previous_ok
                     (system_store (system_common sys))
                     key
                     operation'
                     (Shard_generation previous)"
        using op content by (auto simp: history_follows_def)
      note a = stays[OF member init' ok0]
      have c: "snapshot entry' = fst (shard_position_target operation')"
        using op named entry'(2) by simp
      show ?thesis using entry'(1,3) c a by blast
    qed
  qed
qed

end
