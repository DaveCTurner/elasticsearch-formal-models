theory Snapshots_In_Progress_Queueing
  imports Snapshots_In_Progress
begin

section \<open>Queueing of shard snapshots and the hand-over of generations (SIP-G1, SIP-G2)\<close>

text \<open>
  For each shard, the statuses across the entries in start order (@{text chain}) have the shape
  @{text "Shard_success* Shard_init? Shard_queued*"} (a failed shard stands where a success does and a missing
  shard is left out, see @{const chain_status}), except that while a delete is executing no
  shard is started, so the shape is @{text "Shard_success* Shard_queued*"}. Three clauses say it.

  \<^item> @{text shard_queueing} (SIP-G1): a shard whose status is started or queued is followed only
    by queued statuses. So at most one shard snapshot of a shard is active, and the later ones are
    queued in start order.
  \<^item> @{text queued_shards_follow_active}: when no delete is executing, a queued shard has an active
    shard snapshot of the same shard before it. This is what lets a new snapshot be started
    when no entry has the shard active: nothing is queued ahead of it.
  \<^item> @{text generation_hand_over} (SIP-G2): the generation in a started shard's status is the
    generation of the latest completed shard snapshot of that shard before it, and the generation
    of the repository data when there is none. By @{text shard_queueing} everything before a started
    shard is a success.

  The preservation lemmas below use one more fact, which the exclusion clauses prove: while a delete
  is executing, no entry has an active shard. Each lemma takes it as a hypothesis.
\<close>

definition chain_before :: "Shard_Snapshot_Status.shard_snapshot_status \<Rightarrow> Shard_Snapshot_Status.shard_snapshot_status \<Rightarrow> bool"
  where "chain_before status next_status \<longleftrightarrow>
    (chain_status status = Some status
     \<and> ((status = Shard_queued \<or> (\<exists>generation. status = Shard_init generation)) \<longrightarrow> next_status = Shard_queued))"

definition shard_queueing :: "sip_state \<Rightarrow> bool"
  where "shard_queueing state \<longleftrightarrow> (\<forall>key. sorted_wrt chain_before (chain key (entries state)))"

definition queued_shards_follow_active :: "sip_state \<Rightarrow> bool"
  where "queued_shards_follow_active state \<longleftrightarrow>
    (\<not> executing_deletion (deletions state) \<longrightarrow>
      (\<forall>key. Shard_queued \<in> set (chain key (entries state))
         \<longrightarrow> (\<exists>generation. Shard_init generation \<in> set (chain key (entries state)))))"

definition generation_hand_over :: "sip_state \<Rightarrow> bool"
  where "generation_hand_over state \<longleftrightarrow>
    (\<forall>key before generation after. chain key (entries state) = before @ Shard_init generation # after
      \<longrightarrow> generation = latest_generation (repository_shard_generations state key) before)"

definition no_active_shard_while_executing :: "sip_state \<Rightarrow> bool"
  where "no_active_shard_while_executing state \<longleftrightarrow>
    (executing_deletion (deletions state) \<longrightarrow> (\<forall>entry \<in> set (entries state). \<not> has_init entry))"

subsection \<open>Facts about chains\<close>

lemma chain_status_queued [simp]: "chain_status status = Some Shard_queued \<longleftrightarrow> status = Shard_queued"
  by (cases status) auto

lemma chain_status_init [simp]: "chain_status status = Some (Shard_init generation) \<longleftrightarrow> status = Shard_init generation"
  by (cases status) auto

lemma chain_status_success [simp]:
  "chain_status status = Some (Shard_success generation) \<longleftrightarrow> status = Shard_success generation"
  by (cases status) auto

lemma chain_status_failed [simp]: "chain_status status = Some Shard_failed \<longleftrightarrow> status = Shard_failed"
  by (cases status) auto

lemma chain_members:
  "status \<in> set (chain key entry_list) \<longleftrightarrow>
    (\<exists>entry \<in> set entry_list. \<exists>shard_status. shards entry key = Some shard_status
                                             \<and> chain_status shard_status = Some status)"
  by (induction entry_list) (auto split: option.splits)

lemma chain_status_idem: "chain_status status = Some link \<Longrightarrow> chain_status link = Some link"
  by (cases status) auto

lemma chain_valid: "link \<in> set (chain key entry_list) \<Longrightarrow> chain_status link = Some link"
  by (induction entry_list) (auto split: option.splits dest: chain_status_idem)

lemma chain_map_same:
  "(\<forall>entry \<in> set entry_list. shards (transform entry) key = shards entry key) \<longrightarrow>
    chain key (map transform entry_list) = chain key entry_list"
  by (induction entry_list) (auto split: option.splits)

lemma chain_map_status:
  assumes "\<forall>entry \<in> set entry_list. shards (transform entry) key = map_option update_status (shards entry key)"
    and "\<And>status. chain_status (update_status status) = map_option update_status (chain_status status)"
  shows "chain key (map transform entry_list) = map update_status (chain key entry_list)"
  using assms
  by (induction entry_list) (auto split: option.splits)

lemma latest_generation_append:
  "latest_generation base (xs @ ys) = latest_generation (latest_generation base xs) ys"
  by (induction xs arbitrary: base) auto

lemma latest_generation_no_success:
  "(\<And>generation. Shard_success generation \<notin> set xs) \<Longrightarrow> latest_generation base xs = base"
  by (induction xs arbitrary: base) (auto split: Shard_Snapshot_Status.shard_snapshot_status.splits)

lemma sorted_success_prefix:
  "(\<forall>status \<in> set prefix. \<exists>generation. status = Shard_success generation) \<longrightarrow>
    sorted_wrt chain_before rest \<longrightarrow> sorted_wrt chain_before (prefix @ rest)"
  by (induction prefix) (auto simp: chain_before_def)

lemma sorted_chain_before_all_queued:
  "set statuses \<subseteq> {Shard_queued} \<Longrightarrow> sorted_wrt chain_before statuses"
  by (induction statuses) (auto simp: chain_before_def)

text \<open>A link of a chain that is behind a started shard: a success or a failure.\<close>

definition completed_link :: "Shard_Snapshot_Status.shard_snapshot_status \<Rightarrow> bool"
  where "completed_link status \<longleftrightarrow> (\<exists>generation. status = Shard_success generation)
                                 \<or> status = Shard_failed"

text \<open>The shape of a chain around a started shard.\<close>

lemma chain_around_init:
  assumes "sorted_wrt chain_before (before @ Shard_init generation # after)"
  shows "(\<forall>status \<in> set before. completed_link status)"
    and "set after \<subseteq> {Shard_queued}" and "sorted_wrt chain_before before"
    and "sorted_wrt chain_before after"
proof -
  from assms have order: "\<forall>status \<in> set before. chain_before status (Shard_init generation)"
    and order_after: "\<forall>status \<in> set after. chain_before (Shard_init generation) status"
    and "sorted_wrt chain_before before" and "sorted_wrt chain_before after"
    by (auto simp: sorted_wrt_append)
  then show "sorted_wrt chain_before before" "sorted_wrt chain_before after" by simp_all
  show "\<forall>status \<in> set before. completed_link status"
  proof
    fix status assume "status \<in> set before"
    with order have "chain_before status (Shard_init generation)" by simp
    then show "completed_link status"
      by (cases status) (auto simp: chain_before_def completed_link_def)
  qed
  show "set after \<subseteq> {Shard_queued}" using order_after by (auto simp: chain_before_def)
qed

lemma chain_around_success:
  assumes "sorted_wrt chain_before (before @ Shard_success generation # after)"
  shows "\<forall>status \<in> set before. completed_link status"
    and "sorted_wrt chain_before after"
proof -
  from assms have order: "\<forall>status \<in> set before. chain_before status (Shard_success generation)"
    and "sorted_wrt chain_before after"
    by (auto simp: sorted_wrt_append)
  then show "sorted_wrt chain_before after" by simp
  show "\<forall>status \<in> set before. completed_link status"
  proof
    fix status assume "status \<in> set before"
    with order have "chain_before status (Shard_success generation)" by simp
    then show "completed_link status"
      by (cases status) (auto simp: chain_before_def completed_link_def)
  qed
qed

text \<open>If the part before has no started shard, a decomposition around a started shard is unique.\<close>

lemma split_at_init:
  assumes "xs @ ys = before @ Shard_init generation # after"
    and "\<forall>other. Shard_init other \<notin> set xs"
  shows "\<exists>ys_before. ys = ys_before @ Shard_init generation # after \<and> before = xs @ ys_before"
  using assms
proof (induction xs arbitrary: before)
  case Nil
  then show ?case by auto
next
  case (Cons first rest)
  show ?case
  proof (cases before)
    case Nil
    with Cons.prems have "first = Shard_init generation" by simp
    with Cons.prems show ?thesis by auto
  next
    case (Cons first_before rest_before)
    with Cons.prems have "first = first_before" and "rest @ ys = rest_before @ Shard_init generation # after"
      by simp_all
    with Cons.IH[of rest_before] Cons.prems show ?thesis by (auto simp: Cons)
  qed
qed

subsection \<open>Starting the first queued shard of a chain\<close>

text \<open>
  Proof aid, not a Java concept: what the hand-over and the start of queued shards do to one
  chain. The first queued status becomes started with the given generation.
\<close>

primrec start_first_queued :: "shard_generation \<Rightarrow> Shard_Snapshot_Status.shard_snapshot_status list \<Rightarrow> Shard_Snapshot_Status.shard_snapshot_status list"
  where
    "start_first_queued generation [] = []"
  | "start_first_queued generation (status # rest) =
      (if status = Shard_queued then Shard_init generation # rest else status # start_first_queued generation rest)"

lemma start_first_queued_none:
  "Shard_queued \<notin> set statuses \<Longrightarrow> start_first_queued generation statuses = statuses"
  by (induction statuses) auto

lemma start_first_queued_split:
  "Shard_queued \<in> set statuses \<Longrightarrow>
    \<exists>before after. statuses = before @ Shard_queued # after
                   \<and> Shard_queued \<notin> set before
                   \<and> start_first_queued generation statuses = before @ Shard_init generation # after"
proof (induction statuses)
  case Nil
  then show ?case by simp
next
  case (Cons status rest)
  show ?case
  proof (cases "status = Shard_queued")
    case True
    then show ?thesis by (intro exI[of _ "[]"] exI[of _ rest]) simp
  next
    case False
    with Cons.prems have "Shard_queued \<in> set rest" by simp
    from Cons.IH[OF this] obtain before after where
      "rest = before @ Shard_queued # after" "Shard_queued \<notin> set before"
      "start_first_queued generation rest = before @ Shard_init generation # after" by blast
    with False show ?thesis by (intro exI[of _ "status # before"] exI[of _ after]) simp
  qed
qed

lemma queued_in_start_first_queued:
  "Shard_queued \<in> set (start_first_queued generation statuses) \<longrightarrow> Shard_queued \<in> set statuses"
  by (induction statuses) auto

lemma init_in_start_first_queued:
  "Shard_queued \<in> set statuses \<Longrightarrow> Shard_init generation \<in> set (start_first_queued generation statuses)"
  by (induction statuses) auto

lemma sorted_start_first_queued:
  assumes "sorted_wrt chain_before statuses" and "\<And>generation. Shard_init generation \<notin> set statuses"
  shows "sorted_wrt chain_before (start_first_queued new_generation statuses)"
  using assms
proof (induction statuses)
  case Nil
  then show ?case by simp
next
  case (Cons status rest)
  show ?case
  proof (cases status)
    case Shard_queued
    from Cons.prems have "sorted_wrt chain_before rest"
      and "\<forall>next_status \<in> set rest. chain_before Shard_queued next_status"
      using Shard_queued by auto
    then have "\<forall>next_status \<in> set rest. chain_before (Shard_init new_generation) next_status"
      by (auto simp: chain_before_def)
    with \<open>sorted_wrt chain_before rest\<close> show ?thesis using Shard_queued by simp
  next
    case (Shard_init generation)
    with Cons.prems(2)[of generation] show ?thesis by simp
  next
    case (Shard_success generation)
    from Cons.prems have "sorted_wrt chain_before rest" and "\<And>generation. Shard_init generation \<notin> set rest"
      by auto
    from Cons.IH[OF this] show ?thesis using Shard_success by (simp add: chain_before_def)
  next
    case Shard_failed
    from Cons.prems have "sorted_wrt chain_before rest" and "\<And>generation. Shard_init generation \<notin> set rest"
      by auto
    from Cons.IH[OF this] show ?thesis using Shard_failed by (simp add: chain_before_def)
  next
    case Shard_missing
    with Cons.prems(1) show ?thesis by (cases rest) (auto simp: chain_before_def)
  qed
qed

subsection \<open>Chains under the operations on entries\<close>

lemma chain_hand_over_other:
  "other_key \<noteq> key \<Longrightarrow>
    chain other_key (hand_over_shard key generation entry_list) = chain other_key entry_list"
  by (induction entry_list) (auto split: option.splits)

lemma chain_hand_over:
  "chain key (hand_over_shard key generation entry_list) = start_first_queued generation (chain key entry_list)"
  by (induction entry_list) (auto split: option.splits)

lemma chain_start_queued_shards:
  "chain key (start_queued_shards start_generation started_keys entry_list) =
    (if key \<in> started_keys then chain key entry_list
     else start_first_queued (start_generation key) (chain key entry_list))"
proof (induction entry_list arbitrary: started_keys)
  case Nil
  then show ?case by simp
next
  case (Cons entry rest)
  let ?newly_started = "{key. shards entry key = Some Shard_queued \<and> key \<notin> started_keys}"
  show ?case
  proof (cases "key \<in> started_keys")
    case True
    then show ?thesis using Cons.IH by (auto split: option.splits)
  next
    case False
    show ?thesis
    proof (cases "shards entry key = Some Shard_queued")
      case True
      with False show ?thesis using Cons.IH by (simp add: Let_def)
    next
      case not_queued: False
      with False have "key \<notin> started_keys \<union> ?newly_started" by simp
      then show ?thesis using False not_queued Cons.IH
        by (auto simp: Let_def split: option.splits)
    qed
  qed
qed

definition rewrite_status :: "snapshot_entry \<Rightarrow> shard_key \<Rightarrow> Shard_Snapshot_Status.shard_snapshot_status \<Rightarrow> Shard_Snapshot_Status.shard_snapshot_status"
  where "rewrite_status finished key status =
    (case (shards finished key, status) of
      (Some (Shard_success new_generation), Shard_success _) \<Rightarrow> Shard_success new_generation
    | _ \<Rightarrow> status)"

lemma shards_rewrite_generations:
  "shards (rewrite_generations finished entry) key = map_option (rewrite_status finished key) (shards entry key)"
  by (cases "shards entry key")
    (auto simp: rewrite_generations_def rewrite_status_def split: option.splits Shard_Snapshot_Status.shard_snapshot_status.splits)

lemma chain_status_rewrite:
  "chain_status (rewrite_status finished key status) = map_option (rewrite_status finished key) (chain_status status)"
  by (cases status) (auto simp: rewrite_status_def split: option.splits Shard_Snapshot_Status.shard_snapshot_status.splits)

lemma chain_rewrite_generations:
  "chain key (map (rewrite_generations finished) entry_list) =
    map (rewrite_status finished key) (chain key entry_list)"
  using chain_map_status[of entry_list "rewrite_generations finished" key "rewrite_status finished key"]
    shards_rewrite_generations chain_status_rewrite
  by blast

lemma executing_start_ready_deletions:
  "executing_deletion deletion_list \<Longrightarrow>
    executing_deletion (start_ready_deletions entry_list deletion_list)"
  by (cases deletion_list) (auto simp: executing_deletion_def start_ready_deletions_def)

lemma executing_rebase_deletions:
  "executing_deletion (rebase_deletions old_generation new_generation deletion_list) \<longleftrightarrow>
    executing_deletion deletion_list"
proof -
  have state_same: "\<And>deletion. deletion_state
      (if deletion_repository_state_id deletion = old_generation
       then deletion\<lparr>deletion_repository_state_id := new_generation\<rparr> else deletion) = deletion_state deletion"
    by simp
  show ?thesis
    unfolding executing_deletion_def rebase_deletions_def set_map
    by (simp add: image_iff Bex_def, metis state_same)
qed

lemma split_last_at_init:
  "xs @ [last_item] = before @ middle_item # after \<Longrightarrow>
    (after = [] \<and> before = xs \<and> last_item = middle_item)
    \<or> (\<exists>after_init. after = after_init @ [last_item] \<and> xs = before @ middle_item # after_init)"
  by (cases after rule: rev_cases) (auto simp: append_eq_append_conv2 Cons_eq_append_conv)

subsection \<open>The clauses together\<close>

definition queueing :: "sip_state \<Rightarrow> bool"
  where "queueing state \<longleftrightarrow>
    shard_queueing state \<and> queued_shards_follow_active state \<and> generation_hand_over state"

text \<open>The three clauses of @{text queueing}, one shard at a time.\<close>

lemma queueing_sorted: "queueing state \<Longrightarrow> sorted_wrt chain_before (chain key (entries state))"
  unfolding queueing_def shard_queueing_def by blast

lemma queueing_follow:
  "queueing state \<Longrightarrow> \<not> executing_deletion (deletions state) \<Longrightarrow>
    Shard_queued \<in> set (chain key (entries state)) \<Longrightarrow>
      \<exists>generation. Shard_init generation \<in> set (chain key (entries state))"
  unfolding queueing_def queued_shards_follow_active_def by blast

lemma queueing_hand_over:
  "queueing state \<Longrightarrow> chain key (entries state) = before @ Shard_init generation # after \<Longrightarrow>
    generation = latest_generation (repository_shard_generations state key) before"
  unfolding queueing_def generation_hand_over_def by blast

lemma queueing_initial: "queueing initial_sip_state"
  by (simp add: queueing_def shard_queueing_def queued_shards_follow_active_def generation_hand_over_def
      initial_sip_state_def)

text \<open>
  A snapshot created now: its shards have the status @{text initial_shard_status} says. This is
  the rule @{text create_snapshot}, for any new entry that has those statuses.
\<close>

lemma queueing_append_entry:
  assumes "queueing state"
    and "\<And>key status. shards new_entry key = Some status \<Longrightarrow> status = initial_shard_status state key"
  shows "queueing (state\<lparr>entries := entries state @ [new_entry]\<rparr>)"
proof -
  note queueing = queueing_sorted[OF assms(1)] and follow = queueing_follow[OF assms(1)]
    and hand_over = queueing_hand_over[OF assms(1)]
  have initial_link: "\<And>key status. shards new_entry key = Some status \<Longrightarrow> chain_status status = Some status"
  proof -
    fix key status assume known: "shards new_entry key = Some status"
    from assms(2)[OF known] show "chain_status status = Some status"
      by (simp add: initial_shard_status_def split: if_splits)
  qed
  have chain_new: "\<And>key. chain key (entries state @ [new_entry]) =
      chain key (entries state) @ (case shards new_entry key of None \<Rightarrow> [] | Some status \<Rightarrow> [status])"
    using initial_link by (auto simp: chain_append split: option.splits)
  show ?thesis
    unfolding queueing_def shard_queueing_def queued_shards_follow_active_def generation_hand_over_def
  proof (intro conjI allI impI)
    fix key
    show "sorted_wrt chain_before (chain key (entries (state\<lparr>entries := entries state @ [new_entry]\<rparr>)))"
    proof (cases "shards new_entry key")
      case None
      then show ?thesis using queueing chain_new by simp
    next
      case (Some status)
      with assms(2) have status: "status = initial_shard_status state key" by simp
      have "\<forall>previous \<in> set (chain key (entries state)). chain_before previous status"
      proof (cases "executing_deletion (deletions state)
                    \<or> (\<exists>entry \<in> set (entries state). \<exists>generation. shards entry key = Some (Shard_init generation))")
        case True
        with status show ?thesis using chain_valid by (auto simp: initial_shard_status_def chain_before_def)
      next
        case False
        then have not_executing: "\<not> executing_deletion (deletions state)"
          and no_init: "\<forall>entry \<in> set (entries state). \<forall>generation. shards entry key \<noteq> Some (Shard_init generation)"
          by auto
        show ?thesis
        proof
          fix previous assume previous: "previous \<in> set (chain key (entries state))"
          have "previous \<noteq> Shard_queued"
          proof
            assume "previous = Shard_queued"
            with previous have "Shard_queued \<in> set (chain key (entries state))" by simp
            from follow[OF not_executing this] obtain generation where
              "Shard_init generation \<in> set (chain key (entries state))" by auto
            with no_init show False by (auto simp: chain_members)
          qed
          moreover have "\<forall>generation. previous \<noteq> Shard_init generation"
            using previous no_init by (auto simp: chain_members)
          ultimately show "chain_before previous status"
            using chain_valid[OF previous] by (auto simp: chain_before_def)
        qed
      qed
      then show ?thesis using Some queueing[of key] chain_new[of key]
        by (simp add: sorted_wrt_append)
    qed
  next
    fix key
    assume not_executing: "\<not> executing_deletion (deletions (state\<lparr>entries := entries state @ [new_entry]\<rparr>))"
      and queued: "Shard_queued \<in> set (chain key (entries (state\<lparr>entries := entries state @ [new_entry]\<rparr>)))"
    from not_executing have not_executing_before: "\<not> executing_deletion (deletions state)" by simp
    show "\<exists>generation. Shard_init generation \<in> set (chain key (entries (state\<lparr>entries := entries state @ [new_entry]\<rparr>)))"
    proof (cases "shards new_entry key")
      case None
      with queued chain_new have "Shard_queued \<in> set (chain key (entries state))" by simp
      from follow[OF not_executing_before this] show ?thesis using None chain_new by auto
    next
      case (Some status)
      with assms(2) have status: "status = initial_shard_status state key" by simp
      show ?thesis
      proof (cases status)
        case Shard_queued
        with status not_executing_before have
          "\<exists>entry \<in> set (entries state). \<exists>generation. shards entry key = Some (Shard_init generation)"
          by (auto simp: initial_shard_status_def split: if_splits)
        then show ?thesis using chain_new by (auto simp: chain_members)
      next
        case (Shard_init generation)
        then show ?thesis using Some chain_new by auto
      next
        case (Shard_success generation)
        with status show ?thesis by (simp add: initial_shard_status_def split: if_splits)
      next
        case Shard_failed
        with status show ?thesis by (simp add: initial_shard_status_def split: if_splits)
      next
        case Shard_missing
        with status show ?thesis by (simp add: initial_shard_status_def split: if_splits)
      qed
    qed
  next
    fix key before generation after
    assume "chain key (entries (state\<lparr>entries := entries state @ [new_entry]\<rparr>)) = before @ Shard_init generation # after"
    then have eq: "chain key (entries state @ [new_entry]) = before @ Shard_init generation # after" by simp
    show "generation = latest_generation (repository_shard_generations (state\<lparr>entries := entries state @ [new_entry]\<rparr>) key) before"
    proof (cases "shards new_entry key")
      case None
      with eq chain_new have "chain key (entries state) = before @ Shard_init generation # after" by simp
      from hand_over[OF this] show ?thesis by simp
    next
      case (Some status)
      with assms(2) have status: "status = initial_shard_status state key" by simp
      from eq chain_new Some have "chain key (entries state) @ [status] = before @ Shard_init generation # after"
        by simp
      from split_last_at_init[OF this] show ?thesis
      proof
        assume "after = [] \<and> before = chain key (entries state) \<and> status = Shard_init generation"
        with status show ?thesis
          by (auto simp: initial_shard_status_def inflight_generation_def split: if_splits)
      next
        assume "\<exists>after_init. after = after_init @ [status]
                             \<and> chain key (entries state) = before @ Shard_init generation # after_init"
        then obtain after_init where "chain key (entries state) = before @ Shard_init generation # after_init"
          by blast
        from hand_over[OF this] show ?thesis by simp
      qed
    qed
  qed
qed

subsection \<open>A shard snapshot completes and the next one is started\<close>

text \<open>
  Chain level: the started status of a shard becomes a success, and the first queued status after
  it becomes started with the reported generation.
\<close>

lemma queued_tail_cases:
  assumes "set after \<subseteq> {Shard_queued}"
  shows "(after = [] \<and> start_first_queued generation after = [])
         \<or> (\<exists>rest. after = Shard_queued # rest
                   \<and> set rest \<subseteq> {Shard_queued}
                   \<and> start_first_queued generation after = Shard_init generation # rest)"
  using assms by (cases after) auto

lemma sorted_after_update:
  assumes "sorted_wrt chain_before (before @ Shard_init previous # after)"
  shows "sorted_wrt chain_before (before @ Shard_success generation # start_first_queued generation after)"
proof -
  from chain_around_init[OF assms] have before_success: "\<forall>status \<in> set before. completed_link status"
    and after_queued: "set after \<subseteq> {Shard_queued}" and sorted_before: "sorted_wrt chain_before before" by blast+
  have before_ok: "\<forall>status \<in> set before. \<forall>next_status. chain_before status next_status"
    using before_success by (auto simp: chain_before_def completed_link_def)
  from queued_tail_cases[OF after_queued, of generation]
  have "sorted_wrt chain_before (Shard_success generation # start_first_queued generation after)"
  proof
    assume "after = [] \<and> start_first_queued generation after = []"
    then show ?thesis by simp
  next
    assume "\<exists>rest. after = Shard_queued # rest
                   \<and> set rest \<subseteq> {Shard_queued}
                   \<and> start_first_queued generation after = Shard_init generation # rest"
    then obtain rest where "set rest \<subseteq> {Shard_queued}" "start_first_queued generation after = Shard_init generation # rest"
      by blast
    then show ?thesis
      by (auto simp: chain_before_def sorted_chain_before_all_queued)
  qed
  with sorted_before before_ok show ?thesis by (auto simp: sorted_wrt_append)
qed

lemma queued_or_init_after_update:
  assumes "sorted_wrt chain_before (before @ Shard_init previous # after)"
    and "Shard_queued \<in> set (before @ Shard_success generation # start_first_queued generation after)"
  shows "\<exists>other. Shard_init other \<in> set (before @ Shard_success generation # start_first_queued generation after)"
proof -
  from chain_around_init[OF assms(1)] have before_success: "\<forall>status \<in> set before. completed_link status"
    and after_queued: "set after \<subseteq> {Shard_queued}" by blast+
  from assms(2) before_success have "Shard_queued \<in> set (start_first_queued generation after)" by (force simp: completed_link_def)
  with queued_tail_cases[OF after_queued, of generation]
  show ?thesis by auto
qed

lemma init_after_update:
  assumes "sorted_wrt chain_before (before @ Shard_init previous # after)"
    and "before @ Shard_success generation # start_first_queued generation after = pre @ Shard_init other # post"
  shows "other = latest_generation base pre"
proof -
  from chain_around_init[OF assms(1)] have before_success: "\<forall>status \<in> set before. completed_link status"
    and after_queued: "set after \<subseteq> {Shard_queued}" by blast+
  have no_init_prefix: "\<forall>generation_other. Shard_init generation_other \<notin> set (before @ [Shard_success generation])"
    using before_success by (force simp: completed_link_def)
  from queued_tail_cases[OF after_queued, of generation]
  show ?thesis
  proof
    assume "after = [] \<and> start_first_queued generation after = []"
    with assms(2) have "before @ [Shard_success generation] = pre @ Shard_init other # post" by simp
    then have "Shard_init other \<in> set (before @ [Shard_success generation])" by (auto dest: arg_cong[of _ _ set])
    with no_init_prefix show ?thesis by blast
  next
    assume "\<exists>rest. after = Shard_queued # rest
                   \<and> set rest \<subseteq> {Shard_queued}
                   \<and> start_first_queued generation after = Shard_init generation # rest"
    then obtain rest where rest: "set rest \<subseteq> {Shard_queued}"
      and started: "start_first_queued generation after = Shard_init generation # rest" by blast
    from assms(2) started have "(before @ [Shard_success generation]) @ Shard_init generation # rest = pre @ Shard_init other # post"
      by simp
    from split_at_init[OF this no_init_prefix] obtain ys_before where
      ys: "Shard_init generation # rest = ys_before @ Shard_init other # post"
      and pre: "pre = (before @ [Shard_success generation]) @ ys_before" by blast
    show ?thesis
    proof (cases ys_before)
      case Nil
      with ys pre show ?thesis by (simp add: latest_generation_append)
    next
      case (Cons first remaining)
      with ys have "Shard_init other \<in> set rest" by (auto simp: Cons_eq_append_conv)
      with rest show ?thesis by auto
    qed
  qed
qed

text \<open>A started shard that fails: the shard is failed and the first queued status after it starts from the same generation.\<close>

lemma sorted_after_failure:
  assumes "sorted_wrt chain_before (before @ Shard_init previous # after)"
  shows "sorted_wrt chain_before (before @ Shard_failed # start_first_queued generation after)"
proof -
  from chain_around_init[OF assms] have before_success: "\<forall>status \<in> set before. completed_link status"
    and after_queued: "set after \<subseteq> {Shard_queued}" and sorted_before: "sorted_wrt chain_before before" by blast+
  have before_ok: "\<forall>status \<in> set before. \<forall>next_status. chain_before status next_status"
    using before_success by (auto simp: chain_before_def completed_link_def)
  from queued_tail_cases[OF after_queued, of generation]
  have "sorted_wrt chain_before (Shard_failed # start_first_queued generation after)"
  proof
    assume "after = [] \<and> start_first_queued generation after = []"
    then show ?thesis by simp
  next
    assume "\<exists>rest. after = Shard_queued # rest
                   \<and> set rest \<subseteq> {Shard_queued}
                   \<and> start_first_queued generation after = Shard_init generation # rest"
    then obtain rest where "set rest \<subseteq> {Shard_queued}" "start_first_queued generation after = Shard_init generation # rest"
      by blast
    then show ?thesis
      by (auto simp: chain_before_def sorted_chain_before_all_queued)
  qed
  with sorted_before before_ok show ?thesis by (auto simp: sorted_wrt_append)
qed

lemma queued_or_init_after_failure:
  assumes "sorted_wrt chain_before (before @ Shard_init previous # after)"
    and "Shard_queued \<in> set (before @ Shard_failed # start_first_queued generation after)"
  shows "\<exists>other. Shard_init other \<in> set (before @ Shard_failed # start_first_queued generation after)"
proof -
  from chain_around_init[OF assms(1)] have before_success: "\<forall>status \<in> set before. completed_link status"
    and after_queued: "set after \<subseteq> {Shard_queued}" by blast+
  from assms(2) before_success have "Shard_queued \<in> set (start_first_queued generation after)" by (force simp: completed_link_def)
  with queued_tail_cases[OF after_queued, of generation]
  show ?thesis by auto
qed

lemma init_after_failure:
  assumes "sorted_wrt chain_before (before @ Shard_init previous # after)"
    and "before @ Shard_failed # start_first_queued generation after = pre @ Shard_init other # post"
    and "generation = latest_generation base before"
  shows "other = latest_generation base pre"
proof -
  from chain_around_init[OF assms(1)] have before_success: "\<forall>status \<in> set before. completed_link status"
    and after_queued: "set after \<subseteq> {Shard_queued}" by blast+
  have no_init_prefix: "\<forall>generation_other. Shard_init generation_other \<notin> set (before @ [Shard_failed])"
    using before_success by (force simp: completed_link_def)
  from queued_tail_cases[OF after_queued, of generation]
  show ?thesis
  proof
    assume "after = [] \<and> start_first_queued generation after = []"
    with assms(2) have "before @ [Shard_failed] = pre @ Shard_init other # post" by simp
    then have "Shard_init other \<in> set (before @ [Shard_failed])" by (auto dest: arg_cong[of _ _ set])
    with no_init_prefix show ?thesis by blast
  next
    assume "\<exists>rest. after = Shard_queued # rest
                   \<and> set rest \<subseteq> {Shard_queued}
                   \<and> start_first_queued generation after = Shard_init generation # rest"
    then obtain rest where rest: "set rest \<subseteq> {Shard_queued}"
      and started: "start_first_queued generation after = Shard_init generation # rest" by blast
    from assms(2) started have "(before @ [Shard_failed]) @ Shard_init generation # rest = pre @ Shard_init other # post"
      by simp
    from split_at_init[OF this no_init_prefix] obtain ys_before where
      ys: "Shard_init generation # rest = ys_before @ Shard_init other # post"
      and pre: "pre = (before @ [Shard_failed]) @ ys_before" by blast
    show ?thesis
    proof (cases ys_before)
      case Nil
      with ys pre assms(3) show ?thesis by (simp add: latest_generation_append)
    next
      case (Cons first remaining)
      with ys have "Shard_init other \<in> set rest" by (auto simp: Cons_eq_append_conv)
      with rest show ?thesis by auto
    qed
  qed
qed

lemma queueing_update_shard:
  assumes "queueing state" and "entries state = before @ entry # after"
    and "shards entry key = Some (Shard_init previous)"
  shows "queueing (state\<lparr>entries := before
      @ entry\<lparr>shards := (shards entry)(key \<mapsto> Shard_success generation)\<rparr>
        # hand_over_shard key generation after\<rparr>)"
proof -
  let ?new_entries = "before @ entry\<lparr>shards := (shards entry)(key \<mapsto> Shard_success generation)\<rparr>
        # hand_over_shard key generation after"
  have chain_other: "\<And>other. other \<noteq> key \<Longrightarrow> chain other ?new_entries = chain other (entries state)"
  proof -
    fix other assume other: "other \<noteq> key"
    from chain_hand_over_other[OF other, of generation after] assms(2)
    show "chain other ?new_entries = chain other (entries state)"
      by (simp add: chain_append other split: option.splits)
  qed
  have chain_key_old: "chain key (entries state) = chain key before @ Shard_init previous # chain key after"
    using assms(2,3) by (simp add: chain_append)
  have chain_key_new: "chain key ?new_entries =
      chain key before @ Shard_success generation # start_first_queued generation (chain key after)"
    by (simp add: chain_append chain_hand_over)
  note queueing = queueing_sorted[OF assms(1)] and follow = queueing_follow[OF assms(1)]
    and hand_over = queueing_hand_over[OF assms(1)]
  show ?thesis
    unfolding queueing_def shard_queueing_def queued_shards_follow_active_def generation_hand_over_def
  proof (intro conjI allI impI)
    fix other
    show "sorted_wrt chain_before (chain other (entries (state\<lparr>entries := ?new_entries\<rparr>)))"
    proof (cases "other = key")
      case True
      with chain_key_old queueing[of key] have "sorted_wrt chain_before (chain key before @ Shard_init previous # chain key after)"
        by simp
      from sorted_after_update[OF this, of generation]
      show ?thesis using True chain_key_new by simp
    next
      case False
      with chain_other queueing[of other] show ?thesis by simp
    qed
  next
    fix other
    assume not_executing: "\<not> executing_deletion (deletions (state\<lparr>entries := ?new_entries\<rparr>))"
      and queued: "Shard_queued \<in> set (chain other (entries (state\<lparr>entries := ?new_entries\<rparr>)))"
    show "\<exists>generation. Shard_init generation \<in> set (chain other (entries (state\<lparr>entries := ?new_entries\<rparr>)))"
    proof (cases "other = key")
      case True
      with chain_key_old queueing[of key] have sorted_old: "sorted_wrt chain_before (chain key before @ Shard_init previous # chain key after)"
        by simp
      from queued True chain_key_new have "Shard_queued \<in> set (chain key before @ Shard_success generation # start_first_queued generation (chain key after))"
        by simp
      from queued_or_init_after_update[OF sorted_old this]
      show ?thesis using True chain_key_new by simp
    next
      case False
      with queued chain_other have "Shard_queued \<in> set (chain other (entries state))" by simp
      from follow[OF _ this] not_executing have "\<exists>generation. Shard_init generation \<in> set (chain other (entries state))"
        by simp
      then show ?thesis using False chain_other by simp
    qed
  next
    fix other before_other generation_other after_other
    assume "chain other (entries (state\<lparr>entries := ?new_entries\<rparr>)) = before_other @ Shard_init generation_other # after_other"
    then have eq: "chain other ?new_entries = before_other @ Shard_init generation_other # after_other" by simp
    show "generation_other = latest_generation (repository_shard_generations (state\<lparr>entries := ?new_entries\<rparr>) other) before_other"
    proof (cases "other = key")
      case True
      with chain_key_old queueing[of key] have sorted_old: "sorted_wrt chain_before (chain key before @ Shard_init previous # chain key after)"
        by simp
      from eq True chain_key_new have "chain key before @ Shard_success generation # start_first_queued generation (chain key after)
          = before_other @ Shard_init generation_other # after_other" by simp
      from init_after_update[OF sorted_old this, of "repository_shard_generations state key"] True show ?thesis
        by simp
    next
      case False
      with eq chain_other have "chain other (entries state) = before_other @ Shard_init generation_other # after_other"
        by simp
      from hand_over[OF this] show ?thesis by simp
    qed
  qed
qed

lemma queueing_update_failed:
  assumes "queueing state" and "entries state = before @ entry # after"
    and "shards entry key = Some (Shard_init previous)"
  shows "queueing (state\<lparr>entries := before
      @ entry\<lparr>shards := (shards entry)(key \<mapsto> Shard_failed)\<rparr>
        # hand_over_shard key previous after\<rparr>)"
proof -
  let ?new_entries = "before @ entry\<lparr>shards := (shards entry)(key \<mapsto> Shard_failed)\<rparr>
        # hand_over_shard key previous after"
  have chain_other: "\<And>other. other \<noteq> key \<Longrightarrow> chain other ?new_entries = chain other (entries state)"
  proof -
    fix other assume other: "other \<noteq> key"
    from chain_hand_over_other[OF other, of previous after] assms(2)
    show "chain other ?new_entries = chain other (entries state)"
      by (simp add: chain_append other split: option.splits)
  qed
  have chain_key_old: "chain key (entries state) = chain key before @ Shard_init previous # chain key after"
    using assms(2,3) by (simp add: chain_append)
  have chain_key_new: "chain key ?new_entries =
      chain key before @ Shard_failed # start_first_queued previous (chain key after)"
    by (simp add: chain_append chain_hand_over)
  note queueing = queueing_sorted[OF assms(1)] and follow = queueing_follow[OF assms(1)]
    and hand_over = queueing_hand_over[OF assms(1)]
  show ?thesis
    unfolding queueing_def shard_queueing_def queued_shards_follow_active_def generation_hand_over_def
  proof (intro conjI allI impI)
    fix other
    show "sorted_wrt chain_before (chain other (entries (state\<lparr>entries := ?new_entries\<rparr>)))"
    proof (cases "other = key")
      case True
      with chain_key_old queueing[of key] have "sorted_wrt chain_before (chain key before @ Shard_init previous # chain key after)"
        by simp
      from sorted_after_failure[OF this, of previous]
      show ?thesis using True chain_key_new by simp
    next
      case False
      with chain_other queueing[of other] show ?thesis by simp
    qed
  next
    fix other
    assume not_executing: "\<not> executing_deletion (deletions (state\<lparr>entries := ?new_entries\<rparr>))"
      and queued: "Shard_queued \<in> set (chain other (entries (state\<lparr>entries := ?new_entries\<rparr>)))"
    show "\<exists>generation. Shard_init generation \<in> set (chain other (entries (state\<lparr>entries := ?new_entries\<rparr>)))"
    proof (cases "other = key")
      case True
      with chain_key_old queueing[of key] have sorted_old: "sorted_wrt chain_before (chain key before @ Shard_init previous # chain key after)"
        by simp
      from queued True chain_key_new have "Shard_queued \<in> set (chain key before @ Shard_failed # start_first_queued previous (chain key after))"
        by simp
      from queued_or_init_after_failure[OF sorted_old this]
      show ?thesis using True chain_key_new by simp
    next
      case False
      with queued chain_other have "Shard_queued \<in> set (chain other (entries state))" by simp
      from follow[OF _ this] not_executing have "\<exists>generation. Shard_init generation \<in> set (chain other (entries state))"
        by simp
      then show ?thesis using False chain_other by simp
    qed
  next
    fix other before_other generation_other after_other
    assume "chain other (entries (state\<lparr>entries := ?new_entries\<rparr>)) = before_other @ Shard_init generation_other # after_other"
    then have eq: "chain other ?new_entries = before_other @ Shard_init generation_other # after_other" by simp
    show "generation_other = latest_generation (repository_shard_generations (state\<lparr>entries := ?new_entries\<rparr>) other) before_other"
    proof (cases "other = key")
      case True
      with chain_key_old queueing[of key] have sorted_old: "sorted_wrt chain_before (chain key before @ Shard_init previous # chain key after)"
        by simp
      have previous: "previous = latest_generation (repository_shard_generations state key) (chain key before)"
        by (rule hand_over[of key "chain key before" previous "chain key after"]) (use chain_key_old in simp)
      from eq True chain_key_new have "chain key before @ Shard_failed # start_first_queued previous (chain key after)
          = before_other @ Shard_init generation_other # after_other" by simp
      from init_after_failure[OF sorted_old this previous] True
      show ?thesis
        by simp
    next
      case False
      with eq chain_other have "chain other (entries state) = before_other @ Shard_init generation_other # after_other"
        by simp
      from hand_over[OF this] show ?thesis by simp
    qed
  qed
qed


lemma chain_missing:
  assumes queued: "shards entry key = Some Shard_queued"
  shows "chain other (before @ entry\<lparr>shards := (shards entry)(key \<mapsto> Shard_missing)\<rparr> # after)
         = (if other = key then chain key before @ chain key after
            else chain other (before @ entry # after))"
  using queued by (cases "other = key") (simp_all add: chain_append)

lemma queueing_update_missing:
  assumes "queueing state" and split: "entries state = before @ entry # after"
    and queued: "shards entry key = Some Shard_queued"
  shows "queueing (state\<lparr>entries := before
      @ entry\<lparr>shards := (shards entry)(key \<mapsto> Shard_missing)\<rparr> # after\<rparr>)"
proof -
  let ?new_entries = "before @ entry\<lparr>shards := (shards entry)(key \<mapsto> Shard_missing)\<rparr> # after"
  have chain_other: "\<And>other. other \<noteq> key \<Longrightarrow> chain other ?new_entries = chain other (entries state)"
    using chain_missing[OF queued] split by simp
  have chain_key_old: "chain key (entries state) = chain key before @ Shard_queued # chain key after"
    using split queued by (simp add: chain_append)
  have chain_key_new: "chain key ?new_entries = chain key before @ chain key after"
    using chain_missing[OF queued] by simp
  note queueing = queueing_sorted[OF assms(1)] and follow = queueing_follow[OF assms(1)]
    and hand_over = queueing_hand_over[OF assms(1)]
  from queueing[of key] chain_key_old
  have sorted_old: "sorted_wrt chain_before (chain key before @ Shard_queued # chain key after)" by simp
  then have after_queued: "set (chain key after) \<subseteq> {Shard_queued}"
    by (auto simp: sorted_wrt_append chain_before_def)
  show ?thesis
    unfolding queueing_def shard_queueing_def queued_shards_follow_active_def generation_hand_over_def
  proof (intro conjI allI impI)
    fix other
    show "sorted_wrt chain_before (chain other (entries (state\<lparr>entries := ?new_entries\<rparr>)))"
    proof (cases "other = key")
      case True
      with sorted_old chain_key_new show ?thesis by (auto simp: sorted_wrt_append)
    next
      case False
      with chain_other queueing[of other] show ?thesis by simp
    qed
  next
    fix other
    assume not_executing: "\<not> executing_deletion (deletions (state\<lparr>entries := ?new_entries\<rparr>))"
      and member: "Shard_queued \<in> set (chain other (entries (state\<lparr>entries := ?new_entries\<rparr>)))"
    show "\<exists>generation. Shard_init generation \<in> set (chain other (entries (state\<lparr>entries := ?new_entries\<rparr>)))"
    proof (cases "other = key")
      case True
      from follow[of key] not_executing chain_key_old
      obtain generation where "Shard_init generation \<in> set (chain key before @ Shard_queued # chain key after)"
        by simp (meson list.set_intros(1))
      then have "Shard_init generation \<in> set (chain key before @ chain key after)" by auto
      then show ?thesis using True chain_key_new by auto
    next
      case False
      with member chain_other have "Shard_queued \<in> set (chain other (entries state))" by simp
      from follow[OF _ this] not_executing have "\<exists>generation. Shard_init generation \<in> set (chain other (entries state))"
        by simp
      then show ?thesis using False chain_other by simp
    qed
  next
    fix other before_other generation_other after_other
    assume "chain other (entries (state\<lparr>entries := ?new_entries\<rparr>)) = before_other @ Shard_init generation_other # after_other"
    then have eq: "chain other ?new_entries = before_other @ Shard_init generation_other # after_other" by simp
    show "generation_other = latest_generation (repository_shard_generations (state\<lparr>entries := ?new_entries\<rparr>) other) before_other"
    proof (cases "other = key")
      case True
      with eq chain_key_new have eq2: "before_other @ Shard_init generation_other # after_other
          = chain key before @ chain key after" by simp
      from eq2[symmetric] have "chain key before @ chain key after = before_other @ Shard_init generation_other # after_other" .
      from this[unfolded append_eq_append_conv2] show ?thesis
      proof (elim exE disjE conjE)
        fix us
        assume before_eq: "chain key before = before_other @ us"
          and rest_eq: "us @ chain key after = Shard_init generation_other # after_other"
        show ?thesis
        proof (cases us)
          case Nil
          with rest_eq after_queued show ?thesis by auto
        next
          case (Cons head tail)
          with rest_eq have "head = Shard_init generation_other" and "after_other = tail @ chain key after" by simp_all
          with before_eq Cons chain_key_old
          have "chain key (entries state) = before_other @ Shard_init generation_other # (tail @ Shard_queued # chain key after)"
            by simp
          from hand_over[OF this] True show ?thesis by simp
        qed
      next
        fix us
        assume "chain key before @ us = before_other" and "chain key after = us @ Shard_init generation_other # after_other"
        with after_queued show ?thesis by auto
      qed
    next
      case False
      with eq chain_other have "chain other (entries state) = before_other @ Shard_init generation_other # after_other"
        by simp
      from hand_over[OF this] show ?thesis by simp
    qed
  qed
qed



subsection \<open>The abort drops queued links\<close>

text \<open>
  The abort of a snapshot removes queued shards from the chains (an entry with only queued shards,
  and the queued shards of an aborted entry) and changes nothing else. @{const drops_queued} says that
  one chain is the other with some queued links dropped. The queueing clauses survive that.
\<close>

lemma drops_queued_subset: "drops_queued xs ys \<Longrightarrow> set ys \<subseteq> set xs"
  by (induction rule: drops_queued.induct) auto

lemma drops_queued_kept: "drops_queued xs ys \<Longrightarrow> x \<in> set xs \<Longrightarrow> x \<noteq> Shard_queued \<Longrightarrow> x \<in> set ys"
  by (induction rule: drops_queued.induct) auto

lemma drops_queued_sorted: "drops_queued xs ys \<Longrightarrow> sorted_wrt relation xs \<Longrightarrow> sorted_wrt relation ys"
proof (induction rule: drops_queued.induct)
  case (drops_keep xs ys x)
  then show ?case using drops_queued_subset[OF drops_keep.hyps(1)] by (auto simp: sorted_wrt.simps)
next
  case (drops_drop xs ys)
  then show ?case by (auto simp: sorted_wrt.simps)
qed simp

lemma drops_queued_latest:
  "drops_queued xs ys \<Longrightarrow> latest_generation base xs = latest_generation base ys"
  by (induction arbitrary: base rule: drops_queued.induct) auto

lemma drops_queued_split:
  "drops_queued xs ys \<Longrightarrow> ys = before' @ item # after' \<Longrightarrow> item \<noteq> Shard_queued \<Longrightarrow>
    \<exists>before after. xs = before @ item # after
                   \<and> drops_queued before before'
                   \<and> drops_queued after after'"
proof (induction arbitrary: before' rule: drops_queued.induct)
  case drops_nil
  then show ?case by simp
next
  case (drops_keep xs ys x)
  show ?case
  proof (cases before')
    case Nil
    with drops_keep show ?thesis by (auto intro: drops_queued.intros)
  next
    case (Cons first rest)
    with drops_keep.prems have "ys = rest @ item # after'" "x = first" by simp_all
    from drops_keep.IH[OF this(1) drops_keep.prems(2)]
    obtain before after
      where "xs = before @ item # after" "drops_queued before rest" "drops_queued after after'" by blast
    with Cons \<open>x = first\<close> show ?thesis
      by (intro exI[of _ "first # before"] exI[of _ after]) (auto intro: drops_queued.intros)
  qed
next
  case (drops_drop xs ys)
  from drops_drop.IH[OF drops_drop.prems] obtain before after
    where "xs = before @ item # after" "drops_queued before before'" "drops_queued after after'" by blast
  then show ?case
    by (intro exI[of _ "Shard_queued # before"] exI[of _ after]) (auto intro: drops_queued.intros)
qed

lemma queueing_drop_queued:
  assumes queueing: "queueing state"
    and drops: "\<And>key. drops_queued (chain key (entries state)) (chain key (entries state'))"
    and generations: "repository_shard_generations state' = repository_shard_generations state"
    and executing: "\<not> executing_deletion (deletions state') \<Longrightarrow> \<not> executing_deletion (deletions state)"
  shows "queueing state'"
  unfolding queueing_def shard_queueing_def queued_shards_follow_active_def generation_hand_over_def
proof (intro conjI allI impI)
  fix key
  from drops_queued_sorted[OF drops[of key] queueing_sorted[OF queueing]]
  show
    "sorted_wrt chain_before (chain key (entries state'))" .
next
  fix key
  assume not_executing: "\<not> executing_deletion (deletions state')"
    and member: "Shard_queued \<in> set (chain key (entries state'))"
  from member drops_queued_subset[OF drops[of key]]
  have "Shard_queued \<in> set (chain key (entries state))" by blast
  from queueing_follow[OF queueing executing[OF not_executing] this]
  obtain generation
    where "Shard_init generation \<in> set (chain key (entries state))" by blast
  from drops_queued_kept[OF drops[of key] this] show "\<exists>generation. Shard_init generation \<in> set (chain key (entries state'))"
    by blast
next
  fix key before' generation after'
  assume new_chain: "chain key (entries state') = before' @ Shard_init generation # after'"
  have "Shard_init generation \<noteq> Shard_queued" by simp
  from drops_queued_split[OF drops[of key] new_chain this]
  obtain before after
    where old_chain: "chain key (entries state) = before @ Shard_init generation # after"
      and before: "drops_queued before before'"
    by blast
  from queueing_hand_over[OF queueing old_chain] drops_queued_latest[OF before] generations
  show "generation = latest_generation (repository_shard_generations state' key) before'" by simp
qed

end
