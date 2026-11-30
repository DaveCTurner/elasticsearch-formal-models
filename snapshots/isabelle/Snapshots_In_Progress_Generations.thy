theory Snapshots_In_Progress_Generations
  imports Snapshots_In_Progress_Guarantees
begin

section \<open>Which shard generations the entries hold, and what a commit leaves behind\<close>

text \<open>
  The generations the entries hold (a started shard's, a success's) come from the data's generation
  of the shard and from the successes before them (@{const generation_hand_over}). A success is a
  generation the data node minted for the report, so it differs from every earlier one. The one
  exception is the rewrite of the successes before a finished snapshot to the finished snapshot's
  generation: it makes them equal to each other, and then to the repository's generation once the
  finished snapshot is committed. @{text success_chain_ordered} says it: for two successes of a
  shard, the later one differs from the earlier one and from the repository's generation, unless
  the earlier one is the repository's generation.

  What it is for: when a snapshot finishes and replaces the repository's generation of a shard, the
  entries that remain hold no generation equal to the replaced one. This is the combinatorial core of
  why the blobs a finalization lists are not held by anyone.
\<close>

definition success_pair :: "shard_generation \<Rightarrow> Shard_Snapshot_Status.shard_snapshot_status \<Rightarrow> Shard_Snapshot_Status.shard_snapshot_status \<Rightarrow> bool"
  where "success_pair repository_generation first second =
    (case (first, second) of
       (Shard_success first_generation, Shard_success second_generation) \<Rightarrow>
         (second_generation \<noteq> first_generation \<or> first_generation = repository_generation)
       \<and> (second_generation = repository_generation \<longrightarrow> first_generation = repository_generation)
     | _ \<Rightarrow> True)"

lemma success_pair_success:
  "success_pair repository_generation (Shard_success first) (Shard_success second)
   \<longleftrightarrow> (second \<noteq> first \<or> first = repository_generation)
     \<and> (second = repository_generation \<longrightarrow> first = repository_generation)"
  unfolding success_pair_def by simp

lemma success_pair_left:
  "\<forall>generation. first \<noteq> Shard_success generation \<Longrightarrow> success_pair repository_generation first second"
  by (cases first; cases second) (auto simp: success_pair_def)

lemma success_pair_right:
  "\<forall>generation. second \<noteq> Shard_success generation \<Longrightarrow> success_pair repository_generation first second"
  by (cases first; cases second) (auto simp: success_pair_def)

definition success_chain_ordered :: "sip_state \<Rightarrow> bool"
  where "success_chain_ordered state \<longleftrightarrow>
    (\<forall>key. sorted_wrt (success_pair (repository_shard_generations state key)) (chain key (entries state)))"

text \<open>
  The generations of the successes and of the repository are among the generations @{text used}
  so far (the uuids the shard snapshots have chosen, at the system level).
\<close>

definition generations_used :: "shard_generation set \<Rightarrow> sip_state \<Rightarrow> bool"
  where "generations_used used state \<longleftrightarrow>
    (\<forall>key generation. Shard_success generation \<in> set (chain key (entries state)) \<longrightarrow> generation \<in> used)
    \<and> (\<forall>key. repository_shard_generations state key \<in> used)"

definition generations_fresh :: "shard_generation set \<Rightarrow> sip_state \<Rightarrow> bool"
  where "generations_fresh used state \<longleftrightarrow> success_chain_ordered state \<and> generations_used used state"

lemma success_chain_ordered_pair:
  assumes "success_chain_ordered state"
    and "chain key (entries state)
          = before @ Shard_success first_generation # middle @ Shard_success second_generation # after"
  shows "(second_generation \<noteq> first_generation
          \<or> first_generation = repository_shard_generations state key)
         \<and> (second_generation = repository_shard_generations state key
            \<longrightarrow> first_generation = repository_shard_generations state key)"
proof -
  from spec[OF assms(1)[unfolded success_chain_ordered_def], of key] assms(2)
  have "sorted_wrt (success_pair (repository_shard_generations state key))
          (before @ Shard_success first_generation # middle @ Shard_success second_generation # after)"
    by simp
  then have tail: "sorted_wrt (success_pair (repository_shard_generations state key))
          (Shard_success first_generation # middle @ Shard_success second_generation # after)"
    by (simp only: sorted_wrt_append)
  then have all_pairs: "\<forall>other \<in> set (middle @ Shard_success second_generation # after).
               success_pair
                   (repository_shard_generations state key)
                   (Shard_success first_generation)
                   other"
    using tail by (metis sorted_wrt.simps(2))
  have "success_pair
            (repository_shard_generations state key)
            (Shard_success first_generation)
            (Shard_success second_generation)"
    by (rule bspec[OF all_pairs]) simp
  then show ?thesis using success_pair_success by blast
qed

lemma latest_generation_cases:
  "latest_generation base statuses = base
   \<or> (\<exists>generation. Shard_success generation \<in> set statuses
                   \<and> latest_generation base statuses = generation)"
proof (induction statuses arbitrary: base)
  case Nil
  then show ?case by simp
next
  case (Cons status rest)
  show ?case
  proof (cases status)
    case Shard_queued
    with Cons[of base] show ?thesis by auto
  next
    case (Shard_init generation)
    with Cons[of base] show ?thesis by auto
  next
    case (Shard_success generation)
    with Cons[of generation] show ?thesis by auto
  next
    case Shard_failed
    with Cons[of base] show ?thesis by auto
  next
    case Shard_missing
    with Cons[of base] show ?thesis by auto
  qed
qed

text \<open>
  The commit of a finished snapshot that replaces the repository's generation of a shard leaves no
  entry holding the replaced generation: the earlier successes are rewritten to the new one, no
  earlier entry has the shard started, the later successes differ from the replaced one and a later
  started shard builds on the finished snapshot's generation or a later success.
\<close>

lemma commit_leaves_no_old_generation:
  assumes queueing: "queueing state" and ordered: "success_chain_ordered state"
    and split: "entries state = before @ finished # after"
    and finished: "shards finished key = Some (Shard_success new_generation)"
    and differs: "new_generation \<noteq> repository_shard_generations state key"
    and member: "entry \<in> set (map (rewrite_generations finished) before @ after)"
    and held: "shards entry key = Some (Shard_init held_generation)
               \<or> shards entry key = Some (Shard_success held_generation)"
  shows "held_generation \<noteq> repository_shard_generations state key"
proof -
  let ?old = "repository_shard_generations state key"
  have sorted: "sorted_wrt chain_before (chain key (entries state))" using queueing by (rule queueing_sorted)
  have chain_split: "chain key (entries state) = chain key before @ Shard_success new_generation # chain key after"
    using split finished by (simp add: chain_append)
  from member consider (earlier) original where "original \<in> set before" "entry = rewrite_generations finished original"
    | (later) "entry \<in> set after" by auto
  then show ?thesis
  proof cases
    case earlier
    from held earlier(2) shards_rewrite_generations[of finished original key]
    have "(\<exists>status. shards original key = Some status
                    \<and> rewrite_status finished key status = Shard_init held_generation)
          \<or> (\<exists>status. shards original key = Some status
                      \<and> rewrite_status finished key status = Shard_success held_generation)"
      by (auto split: option.splits)
    then show ?thesis
    proof (elim disjE exE conjE)
      fix status
      assume orig: "shards original key = Some status"
        and rew: "rewrite_status finished key status = Shard_init held_generation"
      from rew finished have status: "status = Shard_init held_generation"
        by (cases status) (auto simp: rewrite_status_def)
      with orig earlier(1) have "Shard_init held_generation \<in> set (chain key before)"
        by (auto simp: chain_members)
      moreover from sorted chain_split have "\<forall>status \<in> set (chain key before). chain_before status (Shard_success new_generation)"
        by (auto simp: sorted_wrt_append)
      ultimately show ?thesis by (auto simp: chain_before_def)
    next
      fix status
      assume rew: "rewrite_status finished key status = Shard_success held_generation"
      from rew finished have "held_generation = new_generation"
        by (cases status) (auto simp: rewrite_status_def)
      with differs show ?thesis by simp
    qed
  next
    case later
    from held consider (init) "shards entry key = Some (Shard_init held_generation)"
      | (success) "shards entry key = Some (Shard_success held_generation)" by blast
    then show ?thesis
    proof cases
      case success
      with later have "Shard_success held_generation \<in> set (chain key after)" by (auto simp: chain_members)
      then obtain middle rest where after_chain: "chain key after = middle @ Shard_success held_generation # rest"
        by (auto simp: in_set_conv_decomp)
      with chain_split have "chain key (entries state) = chain key before @ Shard_success new_generation
                               # middle @ Shard_success held_generation # rest" by simp
      from success_chain_ordered_pair[OF ordered this] differs
      show ?thesis by auto
    next
      case init
      with later have "Shard_init held_generation \<in> set (chain key after)" by (auto simp: chain_members)
      then obtain middle rest where after_chain: "chain key after = middle @ Shard_init held_generation # rest"
        by (auto simp: in_set_conv_decomp)
      have whole: "chain key (entries state)
                   = (chain key before @ Shard_success new_generation # middle) @ Shard_init held_generation # rest"
        using chain_split after_chain by simp
      from queueing_hand_over[OF queueing whole]
      have generation: "held_generation = latest_generation ?old (chain key before @ Shard_success new_generation # middle)" .
      have "latest_generation ?old (chain key before @ Shard_success new_generation # middle)
            = latest_generation new_generation middle"
        by (simp add: latest_generation_append)
      with generation have held_eq: "held_generation = latest_generation new_generation middle" by simp
      from latest_generation_cases[of new_generation middle] held_eq
      show ?thesis
      proof (elim disjE exE conjE)
        assume "latest_generation new_generation middle = new_generation"
        with held_eq differs show ?thesis by simp
      next
        fix generation
        assume in_middle: "Shard_success generation \<in> set middle"
          and latest: "latest_generation new_generation middle = generation"
        from in_middle obtain middle_before middle_after
          where "middle = middle_before @ Shard_success generation # middle_after"
          by (auto simp: in_set_conv_decomp)
        with whole have "chain key (entries state) = chain key before @ Shard_success new_generation
                           # middle_before @ Shard_success generation # (middle_after @ Shard_init held_generation # rest)"
          by simp
        from success_chain_ordered_pair[OF ordered this] differs held_eq latest
        show ?thesis by auto
      qed
    qed
  qed
qed

section \<open>A delete starts only when there are no entries\<close>

text \<open>
  The guard of a delete start is that no entry is writing to the repository (completed, or with a
  started shard), which is weaker than there being no entry. With the queueing clauses it comes to
  the same: an entry that is not writing is not completed, so it has a queued shard, and a queued
  shard has a started shard before it when no delete is executing, which is a writing entry.
  So a delete is started only when there are no entries. Entries added while it executes have
  every shard queued (@{text executing_queued}).
\<close>

lemma rewrite_status_success:
  "(\<exists>generation. rewrite_status finished key status = Shard_success generation)
   \<longleftrightarrow> (\<exists>generation. status = Shard_success generation)"
  by (cases status) (auto simp: rewrite_status_def split: option.splits Shard_Snapshot_Status.shard_snapshot_status.splits)

lemma rewrite_status_init:
  "(\<exists>generation. rewrite_status finished key status = Shard_init generation)
   \<longleftrightarrow> (\<exists>generation. status = Shard_init generation)"
  by (cases status) (auto simp: rewrite_status_def split: option.splits Shard_Snapshot_Status.shard_snapshot_status.splits)

lemma shards_rewrite_some:
  "shards (rewrite_generations finished entry) key = Some status
   \<longleftrightarrow> (\<exists>old. shards entry key = Some old \<and> status = rewrite_status finished key old)"
  by (simp add: shards_rewrite_generations) (cases "shards entry key"; auto)

lemma rewrite_status_terminal: "terminal_status (rewrite_status finished key status) \<longleftrightarrow> terminal_status status"
  by (cases status) (auto simp: rewrite_status_def terminal_status_def
      split: option.splits Shard_Snapshot_Status.shard_snapshot_status.splits)

lemma rewrite_generations_completed: "completed (rewrite_generations finished entry) \<longleftrightarrow> completed entry"
proof
  assume all_terminal: "completed (rewrite_generations finished entry)"
  show "completed entry"
    unfolding completed_def
  proof (intro allI impI)
    fix key status assume shard: "shards entry key = Some status"
    from shard have "shards (rewrite_generations finished entry) key = Some (rewrite_status
                                                                                 finished
                                                                                 key
                                                                                 status)"
      using shards_rewrite_some by blast
    from completed_terminal[OF all_terminal this] show "terminal_status status" by (simp add: rewrite_status_terminal)
  qed
next
  assume all_terminal: "completed entry"
  show "completed (rewrite_generations finished entry)"
    unfolding completed_def
  proof (intro allI impI)
    fix key status assume "shards (rewrite_generations finished entry) key = Some status"
    then obtain old where old: "shards entry key = Some old" "status
                                                              = rewrite_status finished key old"
      using shards_rewrite_some by blast
    from completed_terminal[OF all_terminal old(1)]
    show "terminal_status status"
      by (simp add: old(2) rewrite_status_terminal)
  qed
qed

lemma rewrite_generations_writing:
  "writing_to_repository (rewrite_generations finished entry) \<longleftrightarrow> writing_to_repository entry"
proof -
  have completed: "completed (rewrite_generations finished entry) \<longleftrightarrow> completed entry"
    by (rule rewrite_generations_completed)
  have init: "has_init (rewrite_generations finished entry) \<longleftrightarrow> has_init entry"
    unfolding has_init_def shards_rewrite_some
  proof
    assume "\<exists>key generation. \<exists>old. shards entry key = Some old
                                   \<and> Shard_init generation = rewrite_status finished key old"
    then show "\<exists>key generation. shards entry key = Some (Shard_init generation)"
      using rewrite_status_init by (metis Shard_Snapshot_Status.shard_snapshot_status.inject(2))
  next
    assume "\<exists>key generation. shards entry key = Some (Shard_init generation)"
    then obtain key generation where "shards entry key = Some (Shard_init generation)" by blast
    then show "\<exists>key generation. \<exists>old. shards entry key = Some old
                                      \<and> Shard_init generation = rewrite_status finished key old"
      by (intro exI[of _ key] exI[of _ generation] exI[of _ "Shard_init generation"])
         (simp add: rewrite_status_def split: option.splits Shard_Snapshot_Status.shard_snapshot_status.splits)
  qed
  show ?thesis by (simp add: writing_to_repository_def completed init)
qed

lemma started_shard_writing:
  "shards entry key = Some (Shard_init generation) \<Longrightarrow> writing_to_repository entry"
  unfolding writing_to_repository_def has_init_def by blast

lemma not_writing_has_queued:
  assumes "\<not> writing_to_repository entry"
  shows "\<exists>key. shards entry key = Some Shard_queued"
proof -
  from assms have not_completed: "\<not> completed entry" and no_init: "\<not> has_init entry"
    by (simp_all add: writing_to_repository_def)
  from not_completed obtain key status where status: "shards entry key = Some status" "\<not> terminal_status status"
    unfolding completed_def by blast
  show ?thesis
  proof (cases status)
    case Shard_queued with status show ?thesis by blast
  next
    case (Shard_init generation)
    with status no_init show ?thesis unfolding has_init_def by blast
  qed (use status in \<open>auto simp: terminal_status_def\<close>)
qed

lemma only_writing_entry_other_empty:
  assumes queueing: "queueing state" and idle: "\<not> executing_deletion (deletions state)"
    and split: "entries state = before @ finished # after" and completed: "completed finished"
    and others: "\<forall>entry \<in> set (before @ after). \<not> writing_to_repository entry"
  shows "before = [] \<and> after = []"
proof (rule ccontr)
  assume "\<not> (before = [] \<and> after = [])"
  then obtain other where other: "other \<in> set (before @ after)" by (cases "before @ after") auto
  with others obtain key where queued: "shards other key = Some Shard_queued"
    using not_writing_has_queued by blast
  from other have "other \<in> set (entries state)" using split by auto
  with queued have "Shard_queued \<in> set (chain key (entries state))" by (auto simp: chain_members)
  from queueing_follow[OF queueing idle this] obtain generation
    where "Shard_init generation \<in> set (chain key (entries state))" by blast
  then obtain init_entry where "init_entry \<in> set (entries state)" "shards init_entry key = Some (Shard_init generation)"
    by (auto simp: chain_members)
  then have "init_entry = finished \<or> init_entry \<in> set (before @ after)" using split by auto
  then show False
  proof
    assume "init_entry = finished"
    with completed_not_init[OF completed] \<open>shards init_entry key = _\<close>
    show False by simp
  next
    assume "init_entry \<in> set (before @ after)"
    with others started_shard_writing[OF \<open>shards init_entry key = _\<close>]
    show False by blast
  qed
qed

lemma start_ready_deletions_same:
  "\<not> (\<forall>entry \<in> set entry_list. \<not> writing_to_repository entry)
   \<Longrightarrow> start_ready_deletions entry_list deletion_list = deletion_list"
  by (cases deletion_list) (auto simp: start_ready_deletions_def)

lemma executing_rebase_deletions_iff:
  "executing_deletion (rebase_deletions old_generation new_generation deletion_list)
   \<longleftrightarrow> executing_deletion deletion_list"
proof -
  have state: "\<And>deletion. deletion_state (if deletion_repository_state_id deletion = old_generation
                  then deletion\<lparr>deletion_repository_state_id := new_generation\<rparr> else deletion)
                = deletion_state deletion" by simp
  show ?thesis
    unfolding executing_deletion_def rebase_deletions_def set_map
    using state by (metis (no_types, lifting) imageE imageI)
qed

lemma delete_start_no_entries:
  assumes queueing: "queueing state" and idle: "\<not> executing_deletion (deletions state)"
    and step: "sip_step state event state'" and started: "executing_deletion (deletions state')"
  shows "entries state' = []"
  using step
proof (cases rule: sip_step.cases)
  case (delete_snapshots_new_entry targets)
  from started idle delete_snapshots_new_entry
  have guard: "\<forall>entry \<in> set (abort_entries targets (entries state)). \<not> writing_to_repository entry"
    by (auto simp: executing_deletion_def split: if_splits)
  show ?thesis
  proof (rule ccontr)
    assume "entries state' \<noteq> []"
    with delete_snapshots_new_entry have "abort_entries targets (entries state) \<noteq> []" by simp
    then obtain remaining where remaining: "remaining \<in> set (abort_entries targets (entries state))"
      by (cases "abort_entries targets (entries state)") auto
    from not_writing_has_queued[of remaining] guard remaining
    obtain key
      where "shards remaining key = Some Shard_queued" by auto
    with remaining obtain original where original: "original \<in> set (entries state)"
      and "shards original key = Some Shard_queued"
      by (auto dest!: abort_entries_member abort_entry_shards)
    then have "Shard_queued \<in> set (chain key (entries state))" by (auto simp: chain_members)
    from queueing_follow[OF queueing idle this] obtain generation
      where "Shard_init generation \<in> set (chain key (entries state))" by blast
    then obtain init_entry where "init_entry \<in> set (entries state)" "shards init_entry key = Some (Shard_init generation)"
      by (auto simp: chain_members)
    then have "has_init init_entry" and "init_entry \<in> set (entries state)"
      unfolding has_init_def by blast+
    from abort_entries_keep_init[OF this(2) this(1), of targets] guard
    show False
      by (auto simp: writing_to_repository_def)
  qed
next
  case (delete_snapshots_aborted_only targets)
  with started idle show ?thesis by simp
next
  case (finalize_snapshot_done snapshot_id generation before entry after)
  let ?remaining = "map (rewrite_generations entry) before @ after"
  have unchanged: "\<not> (\<forall>other_entry \<in> set ?remaining. \<not> writing_to_repository other_entry) \<Longrightarrow> False"
  proof -
    assume not_all: "\<not> (\<forall>other_entry \<in> set ?remaining. \<not> writing_to_repository other_entry)"
    have "executing_deletion (deletions state') \<longleftrightarrow> executing_deletion (deletions state)"
      using not_all finalize_snapshot_done start_ready_deletions_same executing_rebase_deletions_iff
      by (simp add: finalize_snapshot_state_def Let_def)
    with started idle show False by simp
  qed
  from unchanged have guard: "\<forall>other_entry \<in> set ?remaining. \<not> writing_to_repository other_entry" by blast
  have old_guard: "\<forall>other_entry \<in> set (before @ after). \<not> writing_to_repository other_entry"
  proof
    fix other_entry assume "other_entry \<in> set (before @ after)"
    then consider (earlier) "other_entry \<in> set before" | (later) "other_entry \<in> set after" by auto
    then show "\<not> writing_to_repository other_entry"
    proof cases
      case earlier
      then have "rewrite_generations entry other_entry \<in> set ?remaining" by simp
      with guard have "\<not> writing_to_repository (rewrite_generations entry other_entry)" by blast
      then show ?thesis by (simp add: rewrite_generations_writing)
    next
      case later
      then show ?thesis using guard by simp
    qed
  qed
  from only_writing_entry_other_empty[OF queueing idle _ _ old_guard] finalize_snapshot_done
  show ?thesis by (simp add: finalize_snapshot_state_def Let_def rebase_entries_def)
  next
  case (finalize_snapshot_failed snapshot_id expected before entry after)
  let ?remaining = "map (rewrite_generations entry) before @ after"
  have unchanged: "\<not> (\<forall>other_entry \<in> set ?remaining. \<not> writing_to_repository other_entry) \<Longrightarrow> False"
  proof -
    assume not_all: "\<not> (\<forall>other_entry \<in> set ?remaining. \<not> writing_to_repository other_entry)"
    have "executing_deletion (deletions state') \<longleftrightarrow> executing_deletion (deletions state)"
      using not_all finalize_snapshot_failed start_ready_deletions_same executing_rebase_deletions_iff
      by (simp add: finalize_snapshot_state_def Let_def)
    with started idle show False by simp
  qed
  from unchanged have guard: "\<forall>other_entry \<in> set ?remaining. \<not> writing_to_repository other_entry" by blast
  have old_guard: "\<forall>other_entry \<in> set (before @ after). \<not> writing_to_repository other_entry"
  proof
    fix other_entry assume "other_entry \<in> set (before @ after)"
    then consider (earlier) "other_entry \<in> set before" | (later) "other_entry \<in> set after" by auto
    then show "\<not> writing_to_repository other_entry"
    proof cases
      case earlier
      then have "rewrite_generations entry other_entry \<in> set ?remaining" by simp
      with guard have "\<not> writing_to_repository (rewrite_generations entry other_entry)" by blast
      then show ?thesis by (simp add: rewrite_generations_writing)
    next
      case later
      then show ?thesis using guard by simp
    qed
  qed
  from only_writing_entry_other_empty[OF queueing idle _ _ old_guard] finalize_snapshot_failed
  show ?thesis by (simp add: finalize_snapshot_state_def Let_def rebase_entries_def)
next
  case (publish_delete_snapshots generation new_shard_generations)
  with idle show ?thesis by (auto simp: executing_deletion_def)
next
  case (finish_delete_snapshots generation before deletion after)
  with idle show ?thesis by (auto simp: executing_deletion_def)
  next
  case (finish_delete_failed expected before deletion after)
  with idle show ?thesis by (auto simp: executing_deletion_def)
next
  case (resolve_safe_generation generation)
  with started idle show ?thesis by (simp add: executing_rebase_deletions_same)
qed (use started idle in \<open>auto simp: executing_deletion_def\<close>)

section \<open>The generations stay ordered and fresh over the steps of the SIP\<close>

lemma sorted_nonsuccess:
  "\<forall>status \<in> set statuses. \<forall>generation. status \<noteq> Shard_success generation
   \<Longrightarrow> sorted_wrt (success_pair repository_generation) statuses"
  by (induction statuses) (auto intro: success_pair_left)

lemma sorted_all_related:
  "\<forall>first \<in> set xs. \<forall>second \<in> set xs. relation first second \<Longrightarrow> sorted_wrt relation xs"
  by (induction xs) auto

lemma generations_fresh_sorted:
  assumes "generations_fresh used state"
  shows "sorted_wrt (success_pair (repository_shard_generations state key)) (chain key (entries state))"
proof -
  from assms have "\<forall>key. sorted_wrt (success_pair (repository_shard_generations state key)) (chain key (entries state))"
    unfolding generations_fresh_def success_chain_ordered_def by blast
  then show ?thesis by (rule spec)
qed

lemma generations_fresh_success_used:
  assumes "generations_fresh used state" and "Shard_success generation \<in> set (chain key (entries state))"
  shows "generation \<in> used"
proof -
  from assms(1) have "\<forall>key generation. Shard_success generation \<in> set (chain key (entries state)) \<longrightarrow> generation \<in> used"
    unfolding generations_fresh_def generations_used_def by blast
  with assms(2) show ?thesis by blast
qed

lemma generations_fresh_repository_used:
  assumes "generations_fresh used state"
  shows "repository_shard_generations state key \<in> used"
proof -
  from assms have "\<forall>key. repository_shard_generations state key \<in> used"
    unfolding generations_fresh_def generations_used_def by blast
  then show ?thesis by (rule spec)
qed

lemma generations_fresh_same:
  assumes "generations_fresh used state" and "entries state' = entries state"
    and "repository_shard_generations state' = repository_shard_generations state" and "used \<subseteq> used'"
  shows "generations_fresh used' state'"
  using assms unfolding generations_fresh_def success_chain_ordered_def generations_used_def by auto

lemma generations_fresh_abort:
  assumes "generations_fresh used state" and "entries state' = abort_entries targets (entries state)"
    and "repository_shard_generations state' = repository_shard_generations state" and "used \<subseteq> used'"
  shows "generations_fresh used' state'"
proof -
  from assms(1) have ordered: "success_chain_ordered state" and used: "generations_used used state"
    by (simp_all add: generations_fresh_def)
  have "success_chain_ordered state'"
    unfolding success_chain_ordered_def
  proof
    fix key
    from drops_queued_sorted[OF abort_entries_chain[of key "entries state" targets]
        ordered[unfolded success_chain_ordered_def, rule_format, of key]] assms(2,3)
    show "sorted_wrt (success_pair (repository_shard_generations state' key)) (chain key (entries state'))" by simp
  qed
  moreover have "generations_used used' state'"
  proof -
    from used have u: "(\<forall>key generation. Shard_success generation \<in> set (chain key (entries state)) \<longrightarrow> generation \<in> used)
                       \<and> (\<forall>key. repository_shard_generations state key \<in> used)"
      unfolding generations_used_def .
    have first: "\<forall>key generation. Shard_success generation \<in> set (chain key (entries state')) \<longrightarrow> generation \<in> used'"
    proof (intro allI impI)
      fix key generation
      assume "Shard_success generation \<in> set (chain key (entries state'))"
      with drops_queued_subset[OF abort_entries_chain[of key "entries state" targets]] assms(2)
      have "Shard_success generation \<in> set (chain key (entries state))" by auto
      with conjunct1[OF u] have "generation \<in> used" by blast
      with assms(4) show "generation \<in> used'" by (rule subsetD)
    qed
    have second: "\<forall>key. repository_shard_generations state' key \<in> used'"
    proof
      fix key
      from conjunct2[OF u] assms(3,4) show "repository_shard_generations state' key \<in> used'"
        by (metis subsetD)
    qed
    from first second show ?thesis unfolding generations_used_def by blast
  qed
  ultimately show ?thesis by (simp add: generations_fresh_def)
qed

lemma generations_fresh_rebase:
  assumes "generations_fresh used state"
    and "entries state' = rebase_entries old_generation new_generation (entries state)"
    and "repository_shard_generations state' = repository_shard_generations state" and "used \<subseteq> used'"
  shows "generations_fresh used' state'"
  using assms
  unfolding generations_fresh_def success_chain_ordered_def generations_used_def
  by (auto simp: chain_rebase_entries)

lemma generations_fresh_create:
  assumes fresh: "generations_fresh used state"
    and added: "\<forall>key status. shards added key = Some status \<longrightarrow> (\<forall>generation. status \<noteq> Shard_success generation)"
  shows "generations_fresh used (state\<lparr>entries := entries state @ [added]\<rparr>)"
proof -
  have tail: "\<And>key. \<exists>tail. chain key (entries state @ [added]) = chain key (entries state) @ tail
                           \<and> (\<forall>status \<in> set tail. \<forall>generation. status \<noteq> Shard_success generation)"
  proof -
    fix key
    show "\<exists>tail. chain key (entries state @ [added]) = chain key (entries state) @ tail
                 \<and> (\<forall>status \<in> set tail. \<forall>generation. status \<noteq> Shard_success generation)"
    proof (cases "shards added key")
      case None
      then show ?thesis by (intro exI[of _ "[]"]) (simp add: chain_append)
    next
      case (Some status)
      with added have nonsuccess: "\<forall>generation. status \<noteq> Shard_success generation" by blast
      show ?thesis
      proof (cases "chain_status status")
        case None
        with Some show ?thesis by (intro exI[of _ "[]"]) (simp add: chain_append)
      next
        case (Some link)
        have "\<forall>generation. link \<noteq> Shard_success generation"
        proof (intro allI notI)
          fix generation assume "link = Shard_success generation"
          with Some have "chain_status status = Some (Shard_success generation)" by simp
          then show False using nonsuccess by simp
        qed
        with Some \<open>shards added key = Some status\<close>
        show ?thesis
          by (intro exI[of _ "[link]"]) (simp add: chain_append)
      qed
    qed
  qed
  show ?thesis
    unfolding generations_fresh_def success_chain_ordered_def generations_used_def
  proof (intro conjI allI impI)
    fix key
    from tail[of key] obtain tail where eq: "chain key (entries state @ [added]) = chain key (entries state) @ tail"
      and nonsuccess: "\<forall>status \<in> set tail. \<forall>generation. status \<noteq> Shard_success generation" by blast
    from generations_fresh_sorted[OF fresh, of key]
    have old: "sorted_wrt (success_pair (repository_shard_generations state key)) (chain key (entries state))" .
    show "sorted_wrt (success_pair (repository_shard_generations (state\<lparr>entries := entries state @ [added]\<rparr>) key))
            (chain key (entries (state\<lparr>entries := entries state @ [added]\<rparr>)))"
      using old nonsuccess eq
      by (simp add: sorted_wrt_append sorted_nonsuccess success_pair_right)
  next
    fix key generation
    assume "Shard_success generation \<in> set (chain key (entries (state\<lparr>entries := entries state @ [added]\<rparr>)))"
    with tail[of key] obtain tail where "Shard_success generation \<in> set (chain key (entries state) @ tail)"
      and "\<forall>status \<in> set tail. \<forall>generation. status \<noteq> Shard_success generation" by auto
    then have "Shard_success generation \<in> set (chain key (entries state))" by auto
    with generations_fresh_success_used[OF fresh] show "generation \<in> used" by blast
  next
    fix key
    from generations_fresh_repository_used[OF fresh, of key]
    show "repository_shard_generations (state\<lparr>entries := entries state @ [added]\<rparr>) key \<in> used" by simp
  qed
qed

lemma generations_fresh_update:
  assumes queueing: "queueing state" and fresh: "generations_fresh used state"
    and split: "entries state = before @ entry # after"
    and init: "shards entry key = Some (Shard_init previous)"
    and new: "generation \<notin> used" and sub: "used \<subseteq> used'" and member: "generation \<in> used'"
  shows "generations_fresh used'
    (state\<lparr>entries := before @ entry\<lparr>shards := (shards entry)(key \<mapsto> Shard_success generation)\<rparr>
       # hand_over_shard key generation after\<rparr>)"
proof -
  let ?new_entries = "before @ entry\<lparr>shards := (shards entry)(key \<mapsto> Shard_success generation)\<rparr>
        # hand_over_shard key generation after"
  have chain_other: "\<And>other. other \<noteq> key \<Longrightarrow> chain other ?new_entries = chain other (entries state)"
  proof -
    fix other assume other: "other \<noteq> key"
    from chain_hand_over_other[OF other, of generation after] split
    show "chain other ?new_entries = chain other (entries state)"
      by (simp add: chain_append other split: option.splits)
  qed
  have chain_key_old: "chain key (entries state) = chain key before @ Shard_init previous # chain key after"
    using split init by (simp add: chain_append)
  have chain_key_new: "chain key ?new_entries =
      chain key before @ Shard_success generation # start_first_queued generation (chain key after)"
    by (simp add: chain_append chain_hand_over)
  have sorted_old: "sorted_wrt chain_before (chain key before @ Shard_init previous # chain key after)"
    using queueing_sorted[OF queueing, of key] chain_key_old by simp
  from chain_around_init[OF sorted_old]
  have before_completed: "\<forall>status \<in> set (chain key before). completed_link status"
    and after_queued: "set (chain key after) \<subseteq> {Shard_queued}" by blast+
  have rest_nonsuccess: "\<forall>status \<in> set (start_first_queued generation (chain key after)).
                          \<forall>other_generation. status \<noteq> Shard_success other_generation"
    using queued_tail_cases[OF after_queued, of generation] by auto
  from generations_fresh_sorted[OF fresh, of key] chain_key_old
  have order_old: "sorted_wrt (success_pair (repository_shard_generations state key))
                     (chain key before @ Shard_init previous # chain key after)" by simp
  have order_before: "sorted_wrt (success_pair (repository_shard_generations state key)) (chain key before)"
    using order_old by (simp add: sorted_wrt_append)
  show ?thesis
    unfolding generations_fresh_def success_chain_ordered_def generations_used_def
  proof (intro conjI allI impI)
    fix other
    show "sorted_wrt (success_pair (repository_shard_generations (state\<lparr>entries := ?new_entries\<rparr>) other))
            (chain other (entries (state\<lparr>entries := ?new_entries\<rparr>)))"
    proof (cases "other = key")
      case False
      with chain_other generations_fresh_sorted[OF fresh, of other]
      show ?thesis by simp
    next
      case True
      have cross: "\<forall>earlier \<in> set (chain key before).
                     \<forall>later \<in> set (Shard_success generation # start_first_queued generation (chain key after)).
                       success_pair (repository_shard_generations state key) earlier later"
      proof (intro ballI)
        fix earlier later
        assume earlier: "earlier \<in> set (chain key before)"
          and later: "later \<in> set (Shard_success generation # start_first_queued generation (chain key after))"
        show "success_pair (repository_shard_generations state key) earlier later"
        proof (cases "\<exists>earlier_generation. earlier = Shard_success earlier_generation")
          case False
          then show ?thesis by (intro success_pair_left) simp
        next
          case True
          then obtain earlier_generation where other_entry: "earlier = Shard_success earlier_generation" by blast
        from earlier other_entry have "earlier_generation \<in> used"
          using generations_fresh_success_used[OF fresh, of earlier_generation key] chain_key_old by simp
        moreover have "repository_shard_generations state key \<in> used" by (rule generations_fresh_repository_used[OF fresh])
        ultimately have differ: "generation \<noteq> earlier_generation" "generation \<noteq> repository_shard_generations state key"
          using new by auto
        from later consider (reported) "later = Shard_success generation"
          | (started) "later \<in> set (start_first_queued generation (chain key after))" by auto
        then show ?thesis
        proof cases
          case reported
          with other_entry differ show ?thesis by (simp add: success_pair_success)
        next
          case started
          with rest_nonsuccess show ?thesis by (intro success_pair_right) blast
        qed
        qed
      qed
      have tail_sorted: "sorted_wrt (success_pair (repository_shard_generations state key))
                           (Shard_success generation # start_first_queued generation (chain key after))"
        using rest_nonsuccess by (auto intro: success_pair_right sorted_nonsuccess)
      from True show ?thesis
        using chain_key_new order_before cross tail_sorted by (simp add: sorted_wrt_append)
    qed
  next
    fix other other_generation
    assume "Shard_success other_generation
              \<in> set (chain other (entries (state\<lparr>entries := ?new_entries\<rparr>)))"
    then have member_new: "Shard_success other_generation \<in> set (chain other ?new_entries)" by simp
    show "other_generation \<in> used'"
    proof (cases "other = key")
      case False
      with member_new chain_other have "Shard_success other_generation \<in> set (chain other (entries state))" by simp
      with generations_fresh_success_used[OF fresh] sub
      show ?thesis by blast
    next
      case True
      with member_new chain_key_new rest_nonsuccess
      have "Shard_success other_generation \<in> set (chain key before) \<or> other_generation = generation" by auto
      then show ?thesis
      proof (elim disjE)
        assume "Shard_success other_generation \<in> set (chain key before)"
        then have "Shard_success other_generation \<in> set (chain key (entries state))" using chain_key_old by simp
        with generations_fresh_success_used[OF fresh] sub True
        show ?thesis by blast
      next
        assume "other_generation = generation"
        with member show ?thesis by simp
      qed
    qed
  next
    fix other
    from generations_fresh_repository_used[OF fresh, of other] sub
    show "repository_shard_generations (state\<lparr>entries := ?new_entries\<rparr>) other \<in> used'" by auto
  qed
qed

lemma generations_fresh_missing:
  assumes fresh: "generations_fresh used state"
    and split: "entries state = before @ entry # after"
    and queued: "shards entry key = Some Shard_queued"
  shows "generations_fresh used
    (state\<lparr>entries := before @ entry\<lparr>shards := (shards entry)(key \<mapsto> Shard_missing)\<rparr> # after\<rparr>)"
proof -
  have chain_key_old: "chain key (entries state) = chain key before @ Shard_queued # chain key after"
    using split queued by (simp add: chain_append)
  from generations_fresh_sorted[OF fresh, of key] chain_key_old
  have order_old: "sorted_wrt (success_pair (repository_shard_generations state key))
                     (chain key before @ Shard_queued # chain key after)" by simp
  have order_new: "sorted_wrt (success_pair (repository_shard_generations state key))
                     (chain key before @ chain key after)"
    using order_old by (auto simp: sorted_wrt_append)
  show ?thesis
    unfolding generations_fresh_def success_chain_ordered_def generations_used_def
  proof (intro conjI allI impI)
    fix other
    show "sorted_wrt (success_pair (repository_shard_generations (state\<lparr>entries := before @
              entry\<lparr>shards := (shards entry)(key \<mapsto> Shard_missing)\<rparr> # after\<rparr>) other))
            (chain other (entries (state\<lparr>entries := before @
              entry\<lparr>shards := (shards entry)(key \<mapsto> Shard_missing)\<rparr> # after\<rparr>)))"
    proof (cases "other = key")
      case True
      then show ?thesis using order_new chain_missing[OF queued] by simp
    next
      case False
      with generations_fresh_sorted[OF fresh, of other] chain_missing[OF queued] split
      show ?thesis by simp
    qed
  next
    fix other other_generation
    assume member: "Shard_success other_generation \<in> set (chain other (entries (state\<lparr>entries := before @
              entry\<lparr>shards := (shards entry)(key \<mapsto> Shard_missing)\<rparr> # after\<rparr>)))"
    show "other_generation \<in> used"
    proof (cases "other = key")
      case True
      with member chain_missing[OF queued] have "Shard_success other_generation \<in> set (chain key before @ chain key after)"
        by simp
      then have "Shard_success other_generation \<in> set (chain key (entries state))" using chain_key_old by auto
      with fresh show ?thesis
        unfolding generations_fresh_def generations_used_def by blast
    next
      case False
      with member chain_missing[OF queued, of other before after] split
      have "Shard_success other_generation \<in> set (chain other (entries state))" by simp
      with fresh show ?thesis
        unfolding generations_fresh_def generations_used_def by blast
    qed
  next
    fix other
    from fresh show "repository_shard_generations (state\<lparr>entries := before @
              entry\<lparr>shards := (shards entry)(key \<mapsto> Shard_missing)\<rparr> # after\<rparr>) other \<in> used"
      unfolding generations_fresh_def generations_used_def by (simp, blast)
  qed
qed

lemma generations_fresh_failed:
  assumes queueing: "queueing state" and fresh: "generations_fresh used state"
    and split: "entries state = before @ entry # after"
    and init: "shards entry key = Some (Shard_init previous)"
  shows "generations_fresh used
    (state\<lparr>entries := before @ entry\<lparr>shards := (shards entry)(key \<mapsto> Shard_failed)\<rparr>
       # hand_over_shard key previous after\<rparr>)"
proof -
  let ?new_entries = "before @ entry\<lparr>shards := (shards entry)(key \<mapsto> Shard_failed)\<rparr>
        # hand_over_shard key previous after"
  have chain_other: "\<And>other. other \<noteq> key \<Longrightarrow> chain other ?new_entries = chain other (entries state)"
  proof -
    fix other assume other: "other \<noteq> key"
    from chain_hand_over_other[OF other, of previous after] split
    show "chain other ?new_entries = chain other (entries state)"
      by (simp add: chain_append other split: option.splits)
  qed
  have chain_key_old: "chain key (entries state) = chain key before @ Shard_init previous # chain key after"
    using split init by (simp add: chain_append)
  have chain_key_new: "chain key ?new_entries =
      chain key before @ Shard_failed # start_first_queued previous (chain key after)"
    by (simp add: chain_append chain_hand_over)
  have sorted_old: "sorted_wrt chain_before (chain key before @ Shard_init previous # chain key after)"
    using queueing_sorted[OF queueing, of key] chain_key_old by simp
  from chain_around_init[OF sorted_old]
  have after_queued: "set (chain key after) \<subseteq> {Shard_queued}" by blast
  have rest_nonsuccess: "\<forall>status \<in> set (Shard_failed # start_first_queued previous (chain key after)).
                          \<forall>other_generation. status \<noteq> Shard_success other_generation"
    using queued_tail_cases[OF after_queued, of previous] by auto
  from generations_fresh_sorted[OF fresh, of key] chain_key_old
  have order_old: "sorted_wrt (success_pair (repository_shard_generations state key))
                     (chain key before @ Shard_init previous # chain key after)" by simp
  have order_before: "sorted_wrt (success_pair (repository_shard_generations state key)) (chain key before)"
    using order_old by (simp add: sorted_wrt_append)
  show ?thesis
    unfolding generations_fresh_def success_chain_ordered_def generations_used_def
  proof (intro conjI allI impI)
    fix other
    show "sorted_wrt (success_pair (repository_shard_generations (state\<lparr>entries := ?new_entries\<rparr>) other))
            (chain other (entries (state\<lparr>entries := ?new_entries\<rparr>)))"
    proof (cases "other = key")
      case False
      with chain_other generations_fresh_sorted[OF fresh, of other]
      show ?thesis by simp
    next
      case True
      have cross: "\<forall>earlier \<in> set (chain key before).
                     \<forall>later \<in> set (Shard_failed # start_first_queued previous (chain key after)).
                       success_pair (repository_shard_generations state key) earlier later"
      proof (intro ballI)
        fix earlier later
        assume "later \<in> set (Shard_failed # start_first_queued previous (chain key after))"
        with rest_nonsuccess have "\<forall>other_generation. later \<noteq> Shard_success other_generation" by blast
        then show "success_pair (repository_shard_generations state key) earlier later" by (rule success_pair_right)
      qed
      have tail_sorted: "sorted_wrt (success_pair (repository_shard_generations state key))
                           (Shard_failed # start_first_queued previous (chain key after))"
        by (rule sorted_nonsuccess[OF rest_nonsuccess])
      from True show ?thesis
        using chain_key_new order_before cross tail_sorted by (simp add: sorted_wrt_append)
    qed
  next
    fix other other_generation
    assume "Shard_success other_generation
              \<in> set (chain other (entries (state\<lparr>entries := ?new_entries\<rparr>)))"
    then have member_new: "Shard_success other_generation \<in> set (chain other ?new_entries)" by simp
    show "other_generation \<in> used"
    proof (cases "other = key")
      case False
      with member_new chain_other have "Shard_success other_generation \<in> set (chain other (entries state))" by simp
      with generations_fresh_success_used[OF fresh]
      show ?thesis by blast
    next
      case True
      from member_new chain_key_new True
      have "Shard_success other_generation \<in> set (chain key before)
            \<or> Shard_success other_generation \<in> set (start_first_queued previous (chain key after))" by simp
      then have before_member: "Shard_success other_generation \<in> set (chain key before)"
      proof
        assume "Shard_success other_generation \<in> set (start_first_queued previous (chain key after))"
        then have "Shard_success other_generation \<in> set (Shard_failed # start_first_queued previous (chain key after))"
          by simp
        with rest_nonsuccess show ?thesis by blast
      qed
      from before_member have "Shard_success other_generation \<in> set (chain key (entries state))" using chain_key_old by simp
      with generations_fresh_success_used[OF fresh] True
      show ?thesis by blast
    qed
  next
    fix other
    from generations_fresh_repository_used[OF fresh, of other]
    show "repository_shard_generations (state\<lparr>entries := ?new_entries\<rparr>) other \<in> used" by auto
  qed
qed

lemma success_pair_rebase:
  assumes "success_pair old_generation (Shard_success finished_generation) first"
    and "success_pair old_generation (Shard_success finished_generation) second"
    and "success_pair old_generation first second"
  shows "success_pair finished_generation first second"
proof (cases "\<exists>first_generation second_generation. first = Shard_success first_generation
                                                   \<and> second = Shard_success second_generation")
  case True
  then obtain first_generation second_generation where ab: "first = Shard_success first_generation" "second = Shard_success second_generation" by blast
  from assms have h1: "success_pair
                           old_generation
                           (Shard_success finished_generation)
                           (Shard_success first_generation)"
    and h2: "success_pair
                 old_generation
                 (Shard_success finished_generation)
                 (Shard_success second_generation)"
    and h3: "success_pair
                 old_generation
                 (Shard_success first_generation)
                 (Shard_success second_generation)" using ab by simp_all
  have "success_pair
            finished_generation
            (Shard_success first_generation)
            (Shard_success second_generation)"
    using h1 h2 h3 unfolding success_pair_success by metis
  then show ?thesis using ab by simp
next
  case False
  then show ?thesis by (cases first; cases second) (simp_all add: success_pair_def)
qed

lemma chain_rebase_entries:
  "chain key (rebase_entries old_generation new_generation entry_list) = chain key entry_list"
  unfolding rebase_entries_def by (rule chain_map_same[rule_format]) simp

lemma chain_members_split:
  assumes "entries state = before @ finished # after"
    and "member \<in> set (chain key before) \<or> member \<in> set (chain key after)"
  shows "member \<in> set (chain key (entries state))"
  using assms by (auto simp: chain_append split: option.splits)

lemma generations_fresh_commit:
  assumes queueing: "queueing state" and fresh: "generations_fresh used state"
    and split: "entries state = before @ finished # after" and completed: "completed finished"
  shows "generations_fresh used (finalize_snapshot_state state before finished after new_generation)"
proof -
  let ?remaining = "map (rewrite_generations finished) before @ after"
  have chain_new: "\<And>key. chain key (entries (finalize_snapshot_state
                                                 state
                                                 before
                                                 finished
                                                 after
                                                 new_generation))
                         =
                          map (rewrite_status finished key) (chain key before) @ chain key after"
    by (simp add: finalize_snapshot_state_def Let_def chain_rebase_entries chain_append chain_rewrite_generations)
  have repository_new: "\<And>key. repository_shard_generations
          (finalize_snapshot_state state before finished after new_generation) key
        = (case shards finished key of
             Some (Shard_success finished_generation) \<Rightarrow> finished_generation
           | _ \<Rightarrow> repository_shard_generations state key)"
    by (simp add: finalize_snapshot_state_def Let_def)
  have terminal_cases: "\<And>key. (\<forall>generation. shards finished key \<noteq> Some (Shard_success generation))
                              \<or> (\<exists>generation. shards finished key = Some (Shard_success generation))"
    by blast
  have inert_old: "\<And>key. (\<forall>generation. shards finished key \<noteq> Some (Shard_success generation)) \<Longrightarrow>
      \<exists>middle. (middle = [] \<or> middle = [Shard_failed])
               \<and> chain key (entries state) = chain key before @ middle @ chain key after"
  proof -
    fix key assume inert: "\<forall>generation. shards finished key \<noteq> Some (Shard_success generation)"
    show "\<exists>middle. (middle = [] \<or> middle = [Shard_failed])
                   \<and> chain key (entries state) = chain key before @ middle @ chain key after"
    proof (cases "shards finished key")
      case None
      then show ?thesis using split by (intro exI[of _ "[]"]) (simp add: chain_append)
    next
      case (Some status)
      with completed[unfolded completed_def] have "terminal_status status" by blast
      with Some inert show ?thesis using split
        by (cases status) (auto simp: terminal_status_def chain_append intro: exI[of _ "[]"] exI[of _ "[Shard_failed]"])
    qed
  qed
  have inert_new: "\<And>key. (\<forall>generation. shards finished key \<noteq> Some (Shard_success generation)) \<Longrightarrow>
      chain key (entries (finalize_snapshot_state state before finished after new_generation)) = chain key before @ chain key after
      \<and> repository_shard_generations (finalize_snapshot_state
                                          state
                                          before
                                          finished
                                          after
                                          new_generation) key
        =
         repository_shard_generations state key"
  proof -
    fix key assume inert: "\<forall>generation. shards finished key \<noteq> Some (Shard_success generation)"
    have "\<And>status. rewrite_status finished key status = status"
      using inert by (auto simp: rewrite_status_def split: option.splits Shard_Snapshot_Status.shard_snapshot_status.splits)
    then have "map (rewrite_status finished key) (chain key before) = chain key before" by (intro map_idI) simp
    moreover have "repository_shard_generations (finalize_snapshot_state
                                                     state
                                                     before
                                                     finished
                                                     after
                                                     new_generation) key
                   =
                    repository_shard_generations state key"
      using inert by (auto simp: repository_new split: option.splits Shard_Snapshot_Status.shard_snapshot_status.splits)
    ultimately show "chain key (entries (finalize_snapshot_state
                                             state
                                             before
                                             finished
                                             after
                                             new_generation))
                     =
                      chain key before @ chain key after
                     \<and> repository_shard_generations (finalize_snapshot_state
                                                         state
                                                         before
                                                         finished
                                                         after
                                                         new_generation) key
                       =
                        repository_shard_generations state key"
      by (simp add: chain_new)
  qed
  show ?thesis
    unfolding generations_fresh_def success_chain_ordered_def generations_used_def
  proof (intro conjI allI impI)
    fix key
    have old: "sorted_wrt (success_pair (repository_shard_generations state key)) (chain key (entries state))"
      by (rule generations_fresh_sorted[OF fresh])
    show "sorted_wrt (success_pair (repository_shard_generations
              (finalize_snapshot_state state before finished after new_generation) key))
            (chain key (entries (finalize_snapshot_state state before finished after new_generation)))"
    proof (cases "\<exists>generation. shards finished key = Some (Shard_success generation)")
      case False
      then have inert: "\<forall>generation. shards finished key \<noteq> Some (Shard_success generation)" by blast
      from inert_old[OF inert] obtain middle where "chain key (entries state) = chain key before @ middle @ chain key after" by blast
      with old have "sorted_wrt (success_pair (repository_shard_generations state key)) (chain key before @ middle @ chain key after)"
        by simp
      then have "sorted_wrt (success_pair (repository_shard_generations state key)) (chain key before @ chain key after)"
        by (simp add: sorted_wrt_append)
      then show ?thesis using inert_new[OF inert] by simp
    next
      case True
      then obtain finished_generation where success: "shards finished key = Some (Shard_success finished_generation)" by blast
      have chain_old: "chain key (entries state) = chain key before @ Shard_success finished_generation # chain key after"
        using split success by (simp add: chain_append)
      have sorted_chain: "sorted_wrt chain_before (chain key before @ Shard_success finished_generation # chain key after)"
        using queueing_sorted[OF queueing, of key] chain_old by simp
      from chain_around_success(1)[OF sorted_chain]
      have before_done: "\<forall>status \<in> set (chain key before). completed_link status" .
      have rewritten: "\<forall>status \<in> set (map (rewrite_status finished key) (chain key before)).
                         status = Shard_success finished_generation \<or> status = Shard_failed"
        using before_done success
        by (auto simp: rewrite_status_def completed_link_def)
      from old chain_old have order: "sorted_wrt (success_pair (repository_shard_generations state key))
            (chain key before @ Shard_success finished_generation # chain key after)" by simp
      then have order_tail: "sorted_wrt (success_pair (repository_shard_generations state key))
            (Shard_success finished_generation # chain key after)" by (simp only: sorted_wrt_append)
      have both: "(\<forall>later \<in> set (chain key after).
            success_pair
                (repository_shard_generations state key)
                (Shard_success finished_generation)
                later)
                  \<and> sorted_wrt (success_pair (repository_shard_generations state key)) (chain key after)"
        by (rule iffD1[OF sorted_wrt.simps(2) order_tail])
      from both have finished_before: "\<forall>later \<in> set (chain key after).
            success_pair
                (repository_shard_generations state key)
                (Shard_success finished_generation)
                later"
        by (rule conjunct1)
      from both have after_sorted: "sorted_wrt (success_pair (repository_shard_generations state key)) (chain key after)"
        by (rule conjunct2)
      have after_rebased: "sorted_wrt (success_pair finished_generation) (chain key after)"
      proof (rule sorted_wrt_mono_rel[OF _ after_sorted])
        fix first second
        assume first: "first \<in> set (chain key after)" and second: "second \<in> set (chain key after)"
          and related: "success_pair (repository_shard_generations state key) first second"
        from finished_before first have a1: "success_pair
                                                 (repository_shard_generations state key)
                                                 (Shard_success finished_generation)
                                                 first" by blast
        from finished_before second have a2: "success_pair
                                                  (repository_shard_generations state key)
                                                  (Shard_success finished_generation)
                                                  second" by blast
        show "success_pair finished_generation first second" by (rule success_pair_rebase[OF a1 a2 related])
      qed
      have before_sorted: "sorted_wrt (success_pair finished_generation)
                             (map (rewrite_status finished key) (chain key before))"
      proof (rule sorted_all_related, intro ballI)
        fix first second
        assume "first \<in> set (map (rewrite_status finished key) (chain key before))"
          "second \<in> set (map (rewrite_status finished key) (chain key before))"
        with rewritten have "first = Shard_success finished_generation \<or> first = Shard_failed"
          "second = Shard_success finished_generation \<or> second = Shard_failed" by blast+
        then show "success_pair finished_generation first second" by (auto simp: success_pair_success success_pair_def)
      qed
      have cross: "\<forall>first \<in> set (map (rewrite_status finished key) (chain key before)).
                    \<forall>second \<in> set (chain key after). success_pair finished_generation first second"
      proof (intro ballI)
        fix first second
        assume "first \<in> set (map (rewrite_status finished key) (chain key before))"
        with rewritten have first: "first = Shard_success finished_generation \<or> first = Shard_failed" by blast
        then show "success_pair finished_generation first second"
          by (cases second) (auto simp: success_pair_def)
      qed
      have ordered_new: "sorted_wrt (success_pair finished_generation)
            (map (rewrite_status finished key) (chain key before) @ chain key after)"
        unfolding sorted_wrt_append using before_sorted after_rebased cross by blast
      show ?thesis using success ordered_new by (simp add: chain_new repository_new)
    qed
  next
    fix key generation
    assume "Shard_success generation \<in> set (chain key (entries (finalize_snapshot_state
                                                                    state
                                                                    before
                                                                    finished
                                                                    after
                                                                    new_generation)))"
    then have member: "Shard_success generation \<in> set (map (rewrite_status finished key) (chain key before) @ chain key after)"
      by (simp add: chain_new)
    show "generation \<in> used"
    proof (cases "Shard_success generation \<in> set (chain key after)")
      case True
      then have "Shard_success generation \<in> set (chain key (entries state))"
        by (intro chain_members_split[OF split]) simp
      with generations_fresh_success_used[OF fresh]
      show ?thesis by blast
    next
      case False
      with member obtain status where status: "status \<in> set (chain key before)"
        and rewritten: "rewrite_status finished key status = Shard_success generation" by auto
      show ?thesis
      proof (cases "\<exists>finished_generation. shards finished key = Some (Shard_success finished_generation)")
        case False
        then have "\<And>other. rewrite_status finished key other = other"
          by (auto simp: rewrite_status_def split: option.splits Shard_Snapshot_Status.shard_snapshot_status.splits)
        with rewritten have "status = Shard_success generation" by simp
        with status have "Shard_success generation \<in> set (chain key (entries state))"
          by (intro chain_members_split[OF split]) simp
        with generations_fresh_success_used[OF fresh]
        show ?thesis by blast
      next
        case True
        then obtain finished_generation where success: "shards finished key = Some (Shard_success finished_generation)" by blast
        have "Shard_success finished_generation \<in> set (chain key (entries state))"
          using split success by (simp add: chain_append)
        with generations_fresh_success_used[OF fresh]
        have "finished_generation \<in> used" by blast
        moreover from rewritten success status have "generation = finished_generation
                                                     \<or> status = Shard_success generation"
          by (cases status) (auto simp: rewrite_status_def)
        ultimately show ?thesis
        proof (elim disjE)
          assume "generation = finished_generation" "finished_generation \<in> used"
          then show ?thesis by simp
        next
          assume "status = Shard_success generation"
          with status have "Shard_success generation \<in> set (chain key (entries state))"
          by (intro chain_members_split[OF split]) simp
          with generations_fresh_success_used[OF fresh]
          show ?thesis by blast
        qed
      qed
    qed
  next
    fix key
    show "repository_shard_generations (finalize_snapshot_state
                                            state
                                            before
                                            finished
                                            after
                                            new_generation) key \<in> used"
    proof (cases "\<exists>finished_generation. shards finished key = Some (Shard_success finished_generation)")
      case False
      then have "\<forall>generation. shards finished key \<noteq> Some (Shard_success generation)" by blast
      from inert_new[OF this] generations_fresh_repository_used[OF fresh, of key]
      show ?thesis by simp
    next
      case True
      then obtain finished_generation where success: "shards finished key = Some (Shard_success finished_generation)" by blast
      have "Shard_success finished_generation \<in> set (chain key (entries state))"
        using split success by (simp add: chain_append)
      with generations_fresh_success_used[OF fresh]
      show ?thesis by (simp add: repository_new success)
    qed
  qed
qed

lemma start_queued_shards_nonsuccess:
  assumes "\<forall>entry \<in> set entry_list. \<forall>key status. shards entry key = Some status \<longrightarrow> status = Shard_queued"
  shows "\<forall>entry \<in> set (start_queued_shards start_generation started entry_list).
           \<forall>key status. shards entry key = Some status \<longrightarrow> (\<forall>generation. status \<noteq> Shard_success generation)"
  using assms
proof (induction entry_list arbitrary: started)
  case Nil
  then show ?case by simp
next
  case (Cons first rest)
  have head: "\<forall>key status. shards (first\<lparr>shards := \<lambda>key. if key \<in> {key. shards first key = Some Shard_queued
                                                                   \<and> key \<notin> started}
                  then Some (Shard_init (start_generation key)) else shards first key\<rparr>) key = Some status
                \<longrightarrow> (\<forall>generation. status \<noteq> Shard_success generation)"
    using Cons.prems by (auto split: if_splits)
  from Cons.IH Cons.prems show ?case by (simp add: Let_def head)
qed

lemma generations_fresh_no_success:
  assumes "\<forall>entry \<in> set (entries state'). \<forall>key status. shards entry key = Some status
             \<longrightarrow> (\<forall>generation. status \<noteq> Shard_success generation)"
    and "\<forall>key. repository_shard_generations state' key \<in> used'"
  shows "generations_fresh used' state'"
proof -
  have no_success: "\<And>key. \<forall>status \<in> set (chain key (entries state')). \<forall>generation. status \<noteq> Shard_success generation"
  proof (intro ballI allI)
    fix key status generation
    assume "status \<in> set (chain key (entries state'))"
    then obtain entry shard_status where "entry \<in> set (entries state')" "shards entry key = Some shard_status"
      and link: "chain_status shard_status = Some status"
      by (auto simp: chain_members)
    with assms(1) have "\<forall>generation. shard_status \<noteq> Shard_success generation" by blast
    with link show "status \<noteq> Shard_success generation" by (auto simp: chain_status_success)
  qed
  show ?thesis
    unfolding generations_fresh_def success_chain_ordered_def generations_used_def
  proof (intro conjI allI impI)
    fix key
    show "sorted_wrt (success_pair (repository_shard_generations state' key)) (chain key (entries state'))"
      using no_success by (intro sorted_nonsuccess)
  next
    fix key generation
    assume "Shard_success generation \<in> set (chain key (entries state'))"
    with no_success[of key] show "generation \<in> used'" by blast
  next
    fix key
    from assms(2) show "repository_shard_generations state' key \<in> used'" by (cases key) simp
  qed
qed

lemma generations_fresh_publish_delete:
  assumes queued: "\<forall>entry \<in> set (entries state). \<forall>key status. shards entry key = Some status \<longrightarrow> status = Shard_queued"
    and written: "\<forall>key. new_shard_generations key \<in> used'"
  shows "generations_fresh used' (publish_delete_state state new_generation new_shard_generations)"
proof (rule generations_fresh_no_success)
  show "\<forall>entry \<in> set (entries (publish_delete_state state new_generation new_shard_generations)). \<forall>key status.
          shards entry key = Some status \<longrightarrow> (\<forall>generation. status \<noteq> Shard_success generation)"
  proof (intro ballI allI impI)
    fix entry key status generation
    assume "entry \<in> set (entries (publish_delete_state state new_generation new_shard_generations))"
      and "shards entry key = Some status"
    then have "entry \<in> set (rebase_entries (safe_generation state) new_generation (entries state))"
      by (simp add: publish_delete_state_def Let_def)
    from rebase_entries_held[OF this] obtain other where "other \<in> set (entries state)" "shards other = shards entry"
      by blast
    with queued \<open>shards entry key = Some status\<close> show "status \<noteq> Shard_success generation" by fastforce
  qed
  show "\<forall>key. repository_shard_generations (publish_delete_state
                                                state
                                                new_generation
                                                new_shard_generations) key \<in> used'"
    using written by (simp add: publish_delete_state_def Let_def)
qed

lemma generations_fresh_finish_delete:
  assumes queued: "\<forall>entry \<in> set (entries state). \<forall>key status. shards entry key = Some status \<longrightarrow> status = Shard_queued"
    and fresh: "generations_fresh used state" and sub: "used \<subseteq> used'"
  shows "generations_fresh used' (finish_delete_state state before deleted after)"
proof (rule generations_fresh_no_success)
  show "\<forall>entry \<in> set (entries (finish_delete_state state before deleted after)). \<forall>key status.
          shards entry key = Some status \<longrightarrow> (\<forall>generation. status \<noteq> Shard_success generation)"
    using start_queued_shards_nonsuccess[OF queued] by (simp add: finish_delete_state_def Let_def)
  from fresh have "\<forall>key. repository_shard_generations state key \<in> used"
    unfolding generations_fresh_def success_chain_ordered_def generations_used_def by blast
  with sub show "\<forall>key. repository_shard_generations (finish_delete_state state before deleted after) key \<in> used'"
    by (auto simp: finish_delete_state_def Let_def)
qed

lemma generations_fresh_fail_delete:
  assumes queued: "\<forall>entry \<in> set (entries state). \<forall>key status. shards entry key = Some status \<longrightarrow> status = Shard_queued"
    and fresh: "generations_fresh used state" and sub: "used \<subseteq> used'"
  shows "generations_fresh used' (fail_delete_state state before after)"
proof (rule generations_fresh_no_success)
  show "\<forall>entry \<in> set (entries (fail_delete_state state before after)). \<forall>key status.
          shards entry key = Some status \<longrightarrow> (\<forall>generation. status \<noteq> Shard_success generation)"
    using start_queued_shards_nonsuccess[OF queued] by (simp add: fail_delete_state_def Let_def)
  from fresh have "\<forall>key. repository_shard_generations state key \<in> used"
    unfolding generations_fresh_def success_chain_ordered_def generations_used_def by blast
  with sub show "\<forall>key. repository_shard_generations (fail_delete_state state before after) key \<in> used'"
    by (auto simp: fail_delete_state_def Let_def)
qed

lemma generations_fresh_step:
  assumes step: "sip_step state event state'" and queueing: "queueing state"
    and queued: "executing_queued state" and fresh: "generations_fresh used state" and sub: "used \<subseteq> used'"
    and reported: "\<And>snapshot_id index shard generation.
        event = Some (Receive_shard_result (Shard_snapshot_result
                                                snapshot_id
                                                index
                                                shard
                                                (Shard_snapshot_success generation)))
        \<Longrightarrow> generation \<notin> used \<and> generation \<in> used'"
    and deleted: "\<And>generation new_shard_generations.
        event = Some (Receive_delete_published generation new_shard_generations)
        \<Longrightarrow> \<forall>key. new_shard_generations key \<in> used'"
  shows "generations_fresh used' state'"
  using step
proof (cases rule: sip_step.cases)
  case (create_snapshot snapshot_id source keys)
  have added: "\<forall>key status. (\<lambda>key. if key \<in> keys then Some (initial_shard_status state key) else None) key = Some status
                 \<longrightarrow> (\<forall>generation. status \<noteq> Shard_success generation)"
    by (auto simp: initial_shard_status_def split: if_splits)
  from generations_fresh_create[OF fresh, of "\<lparr>
    snapshot            = snapshot_id,
    shards              = \<lambda>key. if key \<in> keys then Some (initial_shard_status state key) else None,
    repository_state_id = safe_generation state,
    aborted             = False,
    clone_source             = source
  \<rparr>"] added
  have "generations_fresh used (state\<lparr>entries := entries state @ [\<lparr>
    snapshot            = snapshot_id,
    shards              = \<lambda>key. if key \<in> keys then Some (initial_shard_status state key) else None,
    repository_state_id = safe_generation state,
    aborted             = False,
    clone_source             = source
  \<rparr>]\<rparr>)" by simp
  then show ?thesis using create_snapshot sub by (auto intro: generations_fresh_same)
next
  case (update_shard_snapshot_status snapshot_id index shard generation before entry after previous)
  note rule = update_shard_snapshot_status
  from reported[of snapshot_id index shard generation] rule
  have new: "generation \<notin> used" "generation \<in> used'" by simp_all
  from rule have split: "entries state = before @ entry # after"
    and init: "shards entry (index, shard) = Some (Shard_init previous)" by blast+
  from generations_fresh_update[OF queueing fresh split init new(1) sub new(2)]
  show ?thesis using rule by simp
  next
  case (update_shard_snapshot_failed snapshot_id index shard before entry after previous)
  note rule = update_shard_snapshot_failed
  from rule have split: "entries state = before @ entry # after"
    and init: "shards entry (index, shard) = Some (Shard_init previous)" by blast+
  from generations_fresh_failed[OF queueing fresh split init]
  have "generations_fresh used state'" using rule by simp
  then show ?thesis using sub by (auto intro: generations_fresh_same)
next
  case (mark_shard_missing before entry after index shard)
  note rule = mark_shard_missing
  from rule have split: "entries state = before @ entry # after"
    and queued: "shards entry (index, shard) = Some Shard_queued" by blast+
  from generations_fresh_missing[OF fresh split queued]
  have "generations_fresh used state'" using rule by simp
  then show ?thesis using sub by (auto intro: generations_fresh_same)
next
  case (finalize_snapshot_done snapshot_id generation before entry after)
  note rule = finalize_snapshot_done
  from rule have split: "entries state = before @ entry # after" and completed: "completed entry" by blast+
  from generations_fresh_commit[OF queueing fresh split completed]
  have "generations_fresh used state'" using rule by simp
  then show ?thesis using sub by (auto intro: generations_fresh_same)
  next
  case (finalize_snapshot_failed snapshot_id expected before entry after)
  note rule = finalize_snapshot_failed
  from rule have split: "entries state = before @ entry # after" and completed: "completed entry" by blast+
  from generations_fresh_commit[OF queueing fresh split completed]
  have "generations_fresh used state'" using rule by simp
  then show ?thesis using sub by (auto intro: generations_fresh_same)
next
  case (publish_delete_snapshots generation new_shard_generations)
  from queued publish_delete_snapshots have all_queued:
    "\<forall>entry \<in> set (entries state). \<forall>key status. shards entry key = Some status \<longrightarrow> status = Shard_queued"
    by (auto simp: executing_queued_def)
  from deleted[of generation new_shard_generations] publish_delete_snapshots
  have "\<forall>key. new_shard_generations key \<in> used'" by simp
  from generations_fresh_publish_delete[OF all_queued this]
  show ?thesis using publish_delete_snapshots by simp
next
  case (finish_delete_snapshots generation before deletion after)
  from queued finish_delete_snapshots have all_queued:
    "\<forall>entry \<in> set (entries state). \<forall>key status. shards entry key = Some status \<longrightarrow> status = Shard_queued"
    by (auto simp: executing_queued_def executing_deletion_def)
  from generations_fresh_finish_delete[OF all_queued fresh sub]
  show ?thesis using finish_delete_snapshots by simp
  next
  case (finish_delete_failed expected before deletion after)
  from queued finish_delete_failed have all_queued:
    "\<forall>entry \<in> set (entries state). \<forall>key status. shards entry key = Some status \<longrightarrow> status = Shard_queued"
    by (auto simp: executing_queued_def executing_deletion_def)
  from generations_fresh_fail_delete[OF all_queued fresh sub]
  show ?thesis using finish_delete_failed by simp
next
  case (resolve_safe_generation generation)
  with fresh sub show ?thesis by (intro generations_fresh_rebase[OF fresh _ _ sub]) simp_all
next
  case (delete_snapshots_add_to_waiting targets before deletion after)
  show ?thesis by (rule generations_fresh_abort[OF fresh]) (use delete_snapshots_add_to_waiting sub in \<open>simp_all\<close>)
next
  case (delete_snapshots_new_entry targets)
  show ?thesis by (rule generations_fresh_abort[OF fresh]) (use delete_snapshots_new_entry sub in \<open>simp_all\<close>)
next
  case (delete_snapshots_aborted_only targets)
  show ?thesis by (rule generations_fresh_abort[OF fresh]) (use delete_snapshots_aborted_only sub in \<open>simp_all\<close>)
qed (use fresh sub in \<open>auto intro: generations_fresh_same\<close>)

end
