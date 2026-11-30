theory Snapshots_In_Progress_Held
  imports Snapshots_In_Progress_Generations
begin

text \<open>
  The generations a shard key can hold at a state: the master's copy of the shard generation
  (@{const repository_shard_generations}) and the generation of every @{text Shard_init} or
  @{text Shard_success} of an entry. A step of the SIP introduces no new held generation except the
  one a shard reports (@{text update_shard_snapshot_status}) and the new generations of a delete
  (@{text publish_delete_snapshots}); a finalize commit and every other rule only moves generations
  that were already held. This is the SIP half of the held-generations invariant: the system level
  asks of the two new kinds that their blobs are protected by the footprint of the record or the
  delete that produces them.
\<close>

definition shard_held :: "sip_state \<Rightarrow> shard_key \<Rightarrow> shard_generation \<Rightarrow> bool"
  where "shard_held state key held_generation \<longleftrightarrow>
    repository_shard_generations state key = held_generation
    \<or> (\<exists>entry \<in> set (entries state).
         shards entry key = Some (Shard_Snapshot_Status.Shard_init held_generation)
         \<or> shards entry key = Some (Shard_Snapshot_Status.Shard_success held_generation))"

lemma chain_success_member:
  "Shard_Snapshot_Status.Shard_success some_generation \<in> set (chain key es)
   \<Longrightarrow> \<exists>entry \<in> set es. shards entry key = Some (Shard_Snapshot_Status.Shard_success some_generation)"
  by (induction es) (auto split: option.splits)

lemma hand_over_held:
  assumes "entry \<in> set (hand_over_shard started_key new es)"
    and "shards entry key = Some (Shard_Snapshot_Status.Shard_init some_generation)
         \<or> shards entry key = Some (Shard_Snapshot_Status.Shard_success some_generation)"
  shows "(\<exists>other \<in> set es. shards other key = Some (Shard_Snapshot_Status.Shard_init some_generation)
                           \<or> shards other key = Some (Shard_Snapshot_Status.Shard_success some_generation))
         \<or> (key = started_key \<and> some_generation = new)"
  using assms
proof (induction es)
  case Nil
  then show ?case by simp
next
  case (Cons head rest)
  show ?case
  proof (cases "shards head started_key = Some Shard_queued")
    case True
    with Cons.prems show ?thesis by (auto split: if_splits)
  next
    case False
    with Cons show ?thesis by auto
  qed
qed

lemma start_queued_held:
  assumes "entry \<in> set (start_queued_shards start started es)"
    and "shards entry key = Some (Shard_Snapshot_Status.Shard_init some_generation)
         \<or> shards entry key = Some (Shard_Snapshot_Status.Shard_success some_generation)"
  shows "(\<exists>other \<in> set es. shards other key = Some (Shard_Snapshot_Status.Shard_init some_generation)
                           \<or> shards other key = Some (Shard_Snapshot_Status.Shard_success some_generation))
         \<or> some_generation = start key"
  using assms
proof (induction es arbitrary: started)
  case Nil
  then show ?case by simp
next
  case (Cons head rest)
  from Cons.prems(1) consider (first) "entry = head\<lparr>shards := \<lambda>key. if key \<in> {key. shards head key = Some Shard_queued
                                                                              \<and> key \<notin> started}
                                            then Some (Shard_Snapshot_Status.Shard_init (start key)) else shards head key\<rparr>"
    | (rest_case) "entry \<in> set (start_queued_shards
                                    start
                                    (started \<union> {key. shards head key = Some Shard_queued
                                                \<and> key \<notin> started})
                                    rest)"
    by (auto simp: Let_def)
  then show ?case
  proof cases
    case first
    with Cons.prems(2) show ?thesis by (auto split: if_splits)
  next
    case rest_case
    from Cons.IH[OF rest_case Cons.prems(2)] show ?thesis by auto
  qed
qed

lemma rewrite_generations_held:
  assumes "entry = rewrite_generations finished other"
    and "shards entry key = Some (Shard_Snapshot_Status.Shard_init some_generation)
         \<or> shards entry key = Some (Shard_Snapshot_Status.Shard_success some_generation)"
  shows "shards other key = Some (Shard_Snapshot_Status.Shard_init some_generation)
         \<or> shards other key = Some (Shard_Snapshot_Status.Shard_success some_generation)
         \<or> shards finished key = Some (Shard_Snapshot_Status.Shard_success some_generation)"
  using assms by (auto simp: rewrite_generations_def split: option.splits Shard_Snapshot_Status.shard_snapshot_status.splits)

lemma held_create:
  assumes "state' = state\<lparr>entries := entries state @ [\<lparr>
    snapshot            = snapshot_id,
    shards              = \<lambda>key. if key \<in> keys then Some (initial_shard_status state key) else None,
    repository_state_id = safe_generation state,
    aborted             = False,
    clone_source             = source
  \<rparr>]\<rparr>"
    and "shard_held state' key some_generation"
  shows "shard_held state key some_generation"
proof -
  let ?new = "\<lparr>
    snapshot            = snapshot_id,
    shards              = \<lambda>key. if key \<in> keys then Some (initial_shard_status state key) else None,
    repository_state_id = safe_generation state,
    aborted             = False,
    clone_source             = source
  \<rparr>"
  from assms have "shard_held state key some_generation
                   \<or> shards ?new key = Some (Shard_Snapshot_Status.Shard_init some_generation)"
    by (auto simp: shard_held_def initial_shard_status_def split: if_splits)
  then show ?thesis
  proof (elim disjE)
    assume "shard_held state key some_generation"
    then show ?thesis .
  next
    assume "shards ?new key = Some (Shard_Snapshot_Status.Shard_init some_generation)"
    then have some_generation: "some_generation = inflight_generation
                                                      (repository_shard_generations state)
                                                      (entries state)
                                                      key"
      by (auto simp: initial_shard_status_def split: if_splits)
    from latest_generation_cases[of "repository_shard_generations state key" "chain key (entries state)"]
    show ?thesis
    proof
      assume "latest_generation (repository_shard_generations state key) (chain key (entries state))
              = repository_shard_generations state key"
      with some_generation show ?thesis by (simp add: inflight_generation_def shard_held_def)
    next
      assume "\<exists>generation. Shard_Snapshot_Status.Shard_success generation \<in> set (chain key (entries state))
                           \<and> latest_generation (repository_shard_generations state key) (chain key (entries state)) = generation"
      with some_generation chain_success_member show ?thesis by (fastforce simp: inflight_generation_def shard_held_def)
    qed
  qed
qed

lemma held_update:
  assumes split: "entries state = before @ entry # after"
    and "entries state' = before @ entry\<lparr>shards := (shards entry)(position \<mapsto> Shard_Snapshot_Status.Shard_success new)\<rparr>
           # hand_over_shard position new after"
    and "repository_shard_generations state' = repository_shard_generations state"
    and "shard_held state' key some_generation"
  shows "shard_held state key some_generation \<or> (key = position \<and> some_generation = new)"
proof -
  from assms(4) consider (repository) "repository_shard_generations state key = some_generation"
    | (held_entry) other where "other \<in> set (entries state')"
        "shards other key = Some (Shard_Snapshot_Status.Shard_init some_generation)
         \<or> shards other key = Some (Shard_Snapshot_Status.Shard_success some_generation)"
    using assms(3) by (auto simp: shard_held_def)
  then show ?thesis
  proof cases
    case repository
    then show ?thesis by (simp add: shard_held_def)
  next
    case (held_entry other)
    then have o: "other \<in> set (entries state')"
      and h: "shards other key = Some (Shard_Snapshot_Status.Shard_init some_generation)
              \<or> shards other key = Some (Shard_Snapshot_Status.Shard_success some_generation)" by simp_all
    from o assms(2) consider "other \<in> set before"
      | "other = entry\<lparr>shards := (shards entry)(position \<mapsto> Shard_Snapshot_Status.Shard_success new)\<rparr>"
      | "other \<in> set (hand_over_shard position new after)" by auto
    then show ?thesis
    proof cases
      case 1
      with h split show ?thesis by (auto simp: shard_held_def)
    next
      case 2
      show ?thesis
      proof (cases "key = position")
        case True
        with 2 h have "some_generation = new" by auto
        with True show ?thesis by simp
      next
        case False
        with 2 h split show ?thesis by (auto simp: shard_held_def)
      qed
    next
      case 3
      from hand_over_held[OF this h] split show ?thesis by (auto simp: shard_held_def)
    qed
  qed
qed

lemma held_missing:
  assumes split: "entries state = before @ entry # after"
    and queued: "shards entry position = Some Shard_Snapshot_Status.Shard_queued"
    and "entries state' = before @ entry\<lparr>shards := (shards entry)(position \<mapsto> Shard_Snapshot_Status.Shard_missing)\<rparr> # after"
    and "repository_shard_generations state' = repository_shard_generations state"
    and "shard_held state' key some_generation"
  shows "shard_held state key some_generation"
proof -
  from assms(5) consider (repository) "repository_shard_generations state key = some_generation"
    | (held_entry) other where "other \<in> set (entries state')"
        "shards other key = Some (Shard_Snapshot_Status.Shard_init some_generation)
         \<or> shards other key = Some (Shard_Snapshot_Status.Shard_success some_generation)"
    using assms(4) by (auto simp: shard_held_def)
  then show ?thesis
  proof cases
    case repository
    then show ?thesis by (simp add: shard_held_def)
  next
    case (held_entry other)
    from held_entry(1) assms(3) consider "other \<in> set before" | "other \<in> set after"
      | "other = entry\<lparr>shards := (shards entry)(position \<mapsto> Shard_Snapshot_Status.Shard_missing)\<rparr>" by auto
    then show ?thesis
    proof cases
      case 1
      with held_entry(2) split show ?thesis by (auto simp: shard_held_def)
    next
      case 2
      with held_entry(2) split show ?thesis by (auto simp: shard_held_def)
    next
      case 3
      with held_entry(2) have "shards entry key = Some (Shard_Snapshot_Status.Shard_init some_generation)
                               \<or> shards entry key = Some (Shard_Snapshot_Status.Shard_success some_generation)"
        by (auto split: if_splits)
      with split show ?thesis by (auto simp: shard_held_def)
    qed
  qed
qed

lemma held_failed:
  assumes split: "entries state = before @ entry # after"
    and init: "shards entry position = Some (Shard_Snapshot_Status.Shard_init previous)"
    and "entries state' = before @ entry\<lparr>shards := (shards entry)(position \<mapsto> Shard_Snapshot_Status.Shard_failed)\<rparr>
           # hand_over_shard position previous after"
    and "repository_shard_generations state' = repository_shard_generations state"
    and "shard_held state' key some_generation"
  shows "shard_held state key some_generation"
proof -
  from assms(5) consider (repository) "repository_shard_generations state key = some_generation"
    | (held_entry) other where "other \<in> set (entries state')"
        "shards other key = Some (Shard_Snapshot_Status.Shard_init some_generation)
         \<or> shards other key = Some (Shard_Snapshot_Status.Shard_success some_generation)"
    using assms(4) by (auto simp: shard_held_def)
  then show ?thesis
  proof cases
    case repository
    then show ?thesis by (simp add: shard_held_def)
  next
    case (held_entry other)
    then have held: "other \<in> set (entries state')"
      and h: "shards other key = Some (Shard_Snapshot_Status.Shard_init some_generation)
              \<or> shards other key = Some (Shard_Snapshot_Status.Shard_success some_generation)" by simp_all
    from held assms(3) consider "other \<in> set before"
      | "other = entry\<lparr>shards := (shards entry)(position \<mapsto> Shard_Snapshot_Status.Shard_failed)\<rparr>"
      | "other \<in> set (hand_over_shard position previous after)" by auto
    then show ?thesis
    proof cases
      case 1
      with h split show ?thesis by (auto simp: shard_held_def)
    next
      case 2
      show ?thesis
      proof (cases "key = position")
        case True
        with 2 h show ?thesis by simp
      next
        case False
        with 2 h split show ?thesis by (auto simp: shard_held_def)
      qed
    next
      case 3
      from hand_over_held[OF this h] consider
        (later) "\<exists>other \<in> set after. shards other key = Some (Shard_Snapshot_Status.Shard_init some_generation)
                                     \<or> shards other key = Some (Shard_Snapshot_Status.Shard_success some_generation)"
        | (same) "key = position \<and> some_generation = previous" by blast
      then show ?thesis
      proof cases
        case later
        with split show ?thesis by (auto simp: shard_held_def)
      next
        case same
        with init split show ?thesis by (auto simp: shard_held_def)
      qed
    qed
  qed
qed

lemma held_finalize:
  assumes split: "entries state = before @ finished # after"
    and "entries state' = rebase_entries old new (map (rewrite_generations finished) before @ after)"
    and "repository_shard_generations state' = (\<lambda>key. case shards finished key of
           Some (Shard_Snapshot_Status.Shard_success success) \<Rightarrow> success
         | _ \<Rightarrow> repository_shard_generations state key)"
    and "shard_held state' key some_generation"
  shows "shard_held state key some_generation"
proof -
  from assms(4) consider (repository) "repository_shard_generations state' key = some_generation"
    | (held_entry) other where "other \<in> set (entries state')"
        "shards other key = Some (Shard_Snapshot_Status.Shard_init some_generation)
         \<or> shards other key = Some (Shard_Snapshot_Status.Shard_success some_generation)"
    by (auto simp: shard_held_def)
  then show ?thesis
  proof cases
    case repository
    from split have fin: "finished \<in> set (entries state)" by simp
    from repository assms(3) show ?thesis
      using fin by (auto simp: shard_held_def split: option.splits Shard_Snapshot_Status.shard_snapshot_status.splits)
  next
    case (held_entry other)
    from rebase_entries_held[of other old new "map (rewrite_generations finished) before @ after"] held_entry(1) assms(2)
    obtain mid where mid: "mid \<in> set (map (rewrite_generations finished) before @ after)"
      and same: "shards mid = shards other" by auto
    from mid consider (rewritten) original where "original \<in> set before" "mid = rewrite_generations finished original"
      | (later) "mid \<in> set after" by auto
    then show ?thesis
    proof cases
      case rewritten
      from rewrite_generations_held[OF rewritten(2)] held_entry(2) same
      have "shards original key = Some (Shard_Snapshot_Status.Shard_init some_generation)
            \<or> shards original key = Some (Shard_Snapshot_Status.Shard_success some_generation)
            \<or> shards finished key = Some (Shard_Snapshot_Status.Shard_success some_generation)" by metis
      with rewritten(1) split show ?thesis by (auto simp: shard_held_def)
    next
      case later
      from held_entry(2) same have "shards mid key = Some (Shard_Snapshot_Status.Shard_init some_generation)
                                    \<or> shards mid key = Some (Shard_Snapshot_Status.Shard_success some_generation)" by metis
      with later split show ?thesis unfolding shard_held_def by auto
    qed
  qed
qed

lemma held_publish_delete:
  assumes "entries state' = rebase_entries old new (entries state)"
    and "repository_shard_generations state' = news"
    and "shard_held state' key some_generation"
  shows "shard_held state key some_generation \<or> news key = some_generation"
proof -
  from assms(3) consider (repository) "repository_shard_generations state' key = some_generation"
    | (held_entry) other where "other \<in> set (entries state')"
        "shards other key = Some (Shard_Snapshot_Status.Shard_init some_generation)
         \<or> shards other key = Some (Shard_Snapshot_Status.Shard_success some_generation)"
    by (auto simp: shard_held_def)
  then show ?thesis
  proof cases
    case repository
    with assms(2) show ?thesis by simp
  next
    case (held_entry other)
    from rebase_entries_held[of other old new "entries state"] held_entry(1) assms(1)
    obtain mid where "mid \<in> set (entries state)" and "shards mid = shards other" by auto
    with held_entry(2) show ?thesis unfolding shard_held_def by metis
  qed
qed

lemma held_abort:
  assumes "shard_held state' key some_generation"
    and "entries state' = abort_entries targets (entries state)"
    and "repository_shard_generations state' = repository_shard_generations state"
  shows "shard_held state key some_generation"
proof -
  from assms(1) have "repository_shard_generations state key = some_generation
                      \<or> (\<exists>entry \<in> set (entries state').
                           shards entry key = Some (Shard_Snapshot_Status.Shard_init some_generation)
                           \<or> shards entry key = Some (Shard_Snapshot_Status.Shard_success some_generation))"
    using assms(3) by (simp add: shard_held_def)
  then show ?thesis
  proof (cases "repository_shard_generations state key = some_generation")
    case True
    then show ?thesis by (simp add: shard_held_def)
  next
    case False
    with \<open>_ \<or> _\<close> obtain entry where member: "entry \<in> set (entries state')"
      and status: "shards entry key = Some (Shard_Snapshot_Status.Shard_init some_generation)
                   \<or> shards entry key = Some (Shard_Snapshot_Status.Shard_success some_generation)"
      by blast
    from member assms(2) obtain original where original: "original \<in> set (entries state)"
      and variant: "entry = original \<or> entry = abort_entry original" by (auto dest: abort_entries_member)
    have "\<exists>kept \<in> set (entries state).
        shards kept key = Some (Shard_Snapshot_Status.Shard_init some_generation)
        \<or> shards kept key = Some (Shard_Snapshot_Status.Shard_success some_generation)"
    using variant
    proof (elim disjE)
      assume "entry = original" with original status show ?thesis by blast
    next
      assume "entry = abort_entry original"
      with original status abort_entry_shards[of original key]
      show ?thesis by auto
    qed
    then show ?thesis by (auto simp: shard_held_def)
  qed
qed

lemma held_delete:
  assumes "entries state'
           = start_queued_shards (inflight_generation news (entries state)) {} (entries state)"
    and "repository_shard_generations state' = news"
    and "shard_held state' key some_generation"
  shows "shard_held state key some_generation \<or> news key = some_generation"
proof -
  from assms(3) consider (repository) "repository_shard_generations state' key = some_generation"
    | (held_entry) other where "other \<in> set (entries state')"
        "shards other key = Some (Shard_Snapshot_Status.Shard_init some_generation)
         \<or> shards other key = Some (Shard_Snapshot_Status.Shard_success some_generation)"
    by (auto simp: shard_held_def)
  then show ?thesis
  proof cases
    case repository
    with assms(2) show ?thesis by simp
  next
    case (held_entry other)
    from held_entry(1) assms(1)
    obtain mid where mid: "mid \<in> set (start_queued_shards
                                          (inflight_generation news (entries state))
                                          {}
                                          (entries state))"
      and same: "shards mid = shards other" by auto
    from start_queued_held[OF mid] held_entry(2) same
    consider (existing) "\<exists>any_entry \<in> set (entries state). shards any_entry key = Some (Shard_Snapshot_Status.Shard_init some_generation)
                                                           \<or> shards any_entry key = Some (Shard_Snapshot_Status.Shard_success some_generation)"
      | (started) "some_generation = inflight_generation news (entries state) key" by metis
    then show ?thesis
    proof cases
      case existing
      then show ?thesis by (auto simp: shard_held_def)
    next
      case started
      from latest_generation_cases[of "news key" "chain key (entries state)"]
      show ?thesis
      proof
        assume "latest_generation (news key) (chain key (entries state)) = news key"
        with started show ?thesis by (simp add: inflight_generation_def)
      next
        assume "\<exists>generation. Shard_Snapshot_Status.Shard_success generation \<in> set (chain key (entries state))
                             \<and> latest_generation (news key) (chain key (entries state)) = generation"
        with started chain_success_member show ?thesis by (fastforce simp: inflight_generation_def shard_held_def)
      qed
    qed
  qed
qed

lemma sip_step_held:
  assumes "sip_step state event state'" and "shard_held state' key some_generation"
  shows "shard_held state key some_generation
         \<or> (\<exists>snapshot_id index shard. event = Some (Receive_shard_result
                (Shard_snapshot_result
                     snapshot_id
                     index
                     shard
                     (Shard_snapshot_success some_generation)))
                                      \<and> key = (index, shard))
         \<or> (\<exists>generation news. event = Some (Receive_delete_published generation news)
                              \<and> news key = some_generation)"
  using assms(1)
proof (cases rule: sip_step.cases)
  case (create_snapshot snapshot_id source keys)
  from held_create[of _ state snapshot_id keys source key some_generation] assms(2) create_snapshot
  show ?thesis by auto
next
  case (update_shard_snapshot_status snapshot_id index shard generation before entry after previous)
  from held_update[of state before entry after state' "(index, shard)" generation key some_generation] assms(2)
    update_shard_snapshot_status show ?thesis by auto
  next
  case (update_shard_snapshot_failed snapshot_id index shard before entry after previous)
  from held_failed[of state before entry after "(index, shard)" previous state' key some_generation] assms(2)
    update_shard_snapshot_failed show ?thesis by auto
next
  case (mark_shard_missing before entry after index shard)
  from held_missing[of state before entry after "(index, shard)" state' key some_generation] assms(2)
    mark_shard_missing show ?thesis by auto
next
  case (finalize_snapshot_done snapshot_id generation before entry after)
  from held_finalize[of state before entry after state' "safe_generation state" generation key some_generation] assms(2)
    finalize_snapshot_done show ?thesis
    by (auto simp: finalize_snapshot_state_def Let_def)
  next
  case (finalize_snapshot_failed snapshot_id expected before entry after)
  from held_finalize[of state before entry after state' "safe_generation state" "safe_generation state" key some_generation] assms(2)
    finalize_snapshot_failed show ?thesis
    by (auto simp: finalize_snapshot_state_def Let_def)
next
  case (publish_delete_snapshots generation new_shard_generations)
  from held_publish_delete[of state' "safe_generation state" generation state new_shard_generations key some_generation] assms(2)
    publish_delete_snapshots show ?thesis
    by (auto simp: publish_delete_state_def Let_def)
next
  case (finish_delete_snapshots generation before deletion after)
  from held_delete[of state' "repository_shard_generations state" state key some_generation] assms(2)
    finish_delete_snapshots show ?thesis
    by (auto simp: finish_delete_state_def Let_def shard_held_def)
  next
  case (finish_delete_failed expected before deletion after)
  from held_delete[of state' "repository_shard_generations state" state key some_generation] assms(2)
    finish_delete_failed show ?thesis
    by (auto simp: fail_delete_state_def Let_def shard_held_def)
next
  case (resolve_safe_generation generation)
  from assms(2) resolve_safe_generation have h: "repository_shard_generations state key = some_generation
                                                 \<or> (\<exists>entry \<in> set (rebase_entries
                                                                      (safe_generation state)
                                                                      generation
                                                                      (entries state)).
                                                      shards entry key = Some (Shard_Snapshot_Status.Shard_init some_generation)
                                                      \<or> shards entry key = Some (Shard_Snapshot_Status.Shard_success some_generation))"
    by (simp add: shard_held_def)
  have "shard_held state key some_generation"
  proof (cases "repository_shard_generations state key = some_generation")
    case True
    then show ?thesis by (simp add: shard_held_def)
  next
    case False
    with h obtain entry where entry: "entry \<in> set (rebase_entries
                                                       (safe_generation state)
                                                       generation
                                                       (entries state))"
      "shards entry key = Some (Shard_Snapshot_Status.Shard_init some_generation)
       \<or> shards entry key = Some (Shard_Snapshot_Status.Shard_success some_generation)" by blast
    from rebase_entries_held[OF entry(1)] obtain other where
      "other \<in> set (entries state)" "shards other = shards entry" by blast
    with entry(2) have "shards other key = Some (Shard_Snapshot_Status.Shard_init some_generation)
                        \<or> shards other key = Some (Shard_Snapshot_Status.Shard_success some_generation)" by simp
    with \<open>other \<in> set (entries state)\<close> show ?thesis unfolding shard_held_def by blast
  qed
  then show ?thesis by simp
next
  case (delete_snapshots_add_to_waiting targets before deletion after)
  have "shard_held state key some_generation"
    by (rule held_abort[OF assms(2)]) (use delete_snapshots_add_to_waiting in \<open>simp_all\<close>)
  then show ?thesis by simp
next
  case (delete_snapshots_new_entry targets)
  have "shard_held state key some_generation"
    by (rule held_abort[OF assms(2)]) (use delete_snapshots_new_entry in \<open>simp_all\<close>)
  then show ?thesis by simp
next
  case (delete_snapshots_aborted_only targets)
  have "shard_held state key some_generation"
    by (rule held_abort[OF assms(2)]) (use delete_snapshots_aborted_only in \<open>simp_all\<close>)
  then show ?thesis by simp
qed (use assms(2) in \<open>auto simp: shard_held_def\<close>)

end
