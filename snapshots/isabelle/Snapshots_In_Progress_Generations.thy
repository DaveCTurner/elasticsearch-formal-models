theory Snapshots_In_Progress_Generations
  imports Snapshots_In_Progress_Queueing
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

definition success_chain_ordered :: "sip_state \<Rightarrow> bool"
  where "success_chain_ordered state \<longleftrightarrow>
    (\<forall>key before first_generation middle second_generation after.
       chain key (entries state)
         = before @ Shard_success first_generation # middle @ Shard_success second_generation # after
       \<longrightarrow> (second_generation \<noteq> first_generation
          \<or> first_generation = repository_shard_generations state key)
         \<and> (second_generation = repository_shard_generations state key
            \<longrightarrow> first_generation = repository_shard_generations state key))"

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
      moreover from sorted chain_split have "\<forall>x \<in> set (chain key before). chain_before x (Shard_success new_generation)"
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
      from ordered[unfolded success_chain_ordered_def, rule_format, OF this] differs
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
      from sorted whole have middle_success: "\<forall>status \<in> set middle. \<exists>generation. status = Shard_success generation"
        using chain_around_init(1)[of "chain key before @ Shard_success new_generation # middle"] by auto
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
        from ordered[unfolded success_chain_ordered_def, rule_format, OF this] differs held_eq latest
        show ?thesis by auto
      qed
    qed
  qed
qed

end
