theory Values
  imports "../Java/Caller_Contract"
begin

section \<open>Where the values of nodes come from\<close>

text \<open>
  The values that the model carries are opaque, and the protocol never inspects them. This theory shows that the
  value a node holds is never invented: the last accepted state of a node, in memory and on disk, is either the
  initial one, or it is the state of a publish request that was sent. The caller contract is what gives a node a
  value of a message it was sent, so no call makes a node accept a value that nobody published.

  There is one exception, which is a placeholder: a coordinating-only node replaces its persisted state, once, with a state
  that has an empty value and the stale configuration (\<open>replaced_on_disk_state\<close>). A node that is later restarted from
  that persisted state, with another role, holds the placeholder value together with the stale configuration. The pairs that a
  node holds are therefore published, or they are the placeholder with the stale configuration; and the claim of
  a persistence worker, which does not know its configuration, is published or the initial value, because the
  worker writes the stale configuration with it.
\<close>

definition held_pair :: "message set \<Rightarrow> position \<Rightarrow> cluster_state \<Rightarrow> config \<Rightarrow> bool" where
  "held_pair messages position value accepted_config \<longleftrightarrow>
    published_pair messages position value
    \<or> (value = initial_value \<and> accepted_config = stale_config \<and> published_position messages position)"

definition values_published :: "java_state \<Rightarrow> bool" where
  "values_published state \<longleftrightarrow>
    (\<forall>node. java_started state node \<longrightarrow> held_pair
                                          (java_messages state)
                                          (last_accepted_position (java_memory state node))
                                          (last_accepted_value (java_memory state node))
                                          (last_accepted_configuration (java_memory state node))
                                      \<and> held_pair
                                            (java_messages state)
                                            (on_disk_position (java_persisted_state state node))
                                            (on_disk_value (java_persisted_state state node))
                                            (on_disk_accepted_configuration (java_persisted_state state node))
                                      \<and> (\<forall>position value. claimed_state (java_memory state node) = Some (position, value) \<longrightarrow>
                                            claim_pair (java_messages state) position value))"

lemma published_pair_mono:
  assumes "published_pair messages position value"
  assumes "messages \<subseteq> more_messages"
  shows "published_pair more_messages position value"
  using assms unfolding published_pair_def by blast

lemma held_pair_mono:
  assumes "held_pair messages position value accepted_config"
  assumes "messages \<subseteq> more_messages"
  shows "held_pair more_messages position value accepted_config"
  using assms published_pair_mono published_position_mono unfolding held_pair_def by blast

lemma claim_pair_mono:
  assumes "claim_pair messages position value"
  assumes "messages \<subseteq> more_messages"
  shows "claim_pair more_messages position value"
  using assms published_pair_mono published_position_mono unfolding claim_pair_def by blast

lemma held_pair_claim: "held_pair messages position value accepted_config \<Longrightarrow> claim_pair
                                                                                messages
                                                                                position
                                                                                value"
  unfolding held_pair_def claim_pair_def by blast

lemma held_pair_published: "held_pair messages position value accepted_config \<Longrightarrow> accepted_config \<noteq> stale_config \<Longrightarrow>
    published_pair messages position value"
  unfolding held_pair_def by blast

lemma java_put_values:
  assumes ok: "values_published state"
  assumes new: "java_started state node \<Longrightarrow> held_pair
                                              (java_messages state \<union> new_messages)
                                              (last_accepted_position new_memory)
                                              (last_accepted_value new_memory)
                                              (last_accepted_configuration new_memory)"
  assumes claims: "claimed_state new_memory = claimed_state (java_memory state node)"
  assumes keep: "java_started state node \<Longrightarrow> node_role new_memory \<noteq> Master_Eligible \<Longrightarrow>
                   node_role new_memory = node_role (java_memory state node)
                   \<and> completed_persisted_state new_memory = completed_persisted_state (java_memory state node)"
  shows "values_published (java_put state node condition new_memory new_messages)"
proof (cases "java_running state node \<and> condition")
  case False
  then have "java_put state node condition new_memory new_messages = state"
    unfolding java_put_def by (rule if_not_P)
  then show ?thesis using ok by simp
next
  case True
  then have started: "java_started state node" by simp
  have mono: "java_messages state \<subseteq> java_messages state \<union> new_messages" by blast
  show ?thesis unfolding values_published_def
  proof (intro allI impI)
    fix other
    assume other_started: "java_started (java_put state node condition new_memory new_messages) other"
    have started_other: "java_started state other"
      using other_started started True by (cases "other = node") (auto simp: java_put_def)
    from ok started_other have old: "held_pair
                                         (java_messages state)
                                         (last_accepted_position (java_memory state other))
                                         (last_accepted_value (java_memory state other))
                                         (last_accepted_configuration (java_memory state other))
                                     \<and> held_pair
                                           (java_messages state)
                                           (on_disk_position (java_persisted_state state other))
                                           (on_disk_value (java_persisted_state state other))
                                           (on_disk_accepted_configuration (java_persisted_state state other))
                                     \<and> (\<forall>position value. claimed_state (java_memory state other) = Some (position, value) \<longrightarrow>
                                           claim_pair (java_messages state) position value)"
      unfolding values_published_def by blast
    have old_claims: "\<forall>position value. claimed_state (java_memory state other) = Some (position, value) \<longrightarrow>
        claim_pair (java_messages state \<union> new_messages) position value"
      using old by (blast intro: claim_pair_mono[OF _ mono])
    have persisted_state_new: "held_pair
                                   (java_messages state \<union> new_messages)
                                   (on_disk_position (persisted_state_of new_memory))
                                   (on_disk_value (persisted_state_of new_memory))
                                   (on_disk_accepted_configuration (persisted_state_of new_memory))"
      using new started by (simp add: persisted_state_of_def)
    have running: "java_running state node" using True by simp
    have cond: condition using True by simp
    have mem: "java_memory (java_put state node condition new_memory new_messages) node = new_memory"
      using running cond by (simp add: java_put_def)
    have msgs: "java_messages (java_put state node condition new_memory new_messages) = java_messages state \<union> new_messages"
      using running cond by (simp add: java_put_def)
    have same_other: "other \<noteq> node \<Longrightarrow>
        java_memory (java_put state node condition new_memory new_messages) other = java_memory state other
        \<and> java_persisted_state (java_put state node condition new_memory new_messages) other = java_persisted_state state other"
      using running cond by (simp add: java_put_def)
    have nodecase: "java_persisted_state (java_put state node condition new_memory new_messages) node
                    = (if node_role new_memory = Master_Eligible then persisted_state_of new_memory else java_persisted_state state node)"
    proof (cases "node_role new_memory = Master_Eligible")
      case master: True
      then show ?thesis using java_put_persisted_state[of state node condition new_memory new_messages] running cond by simp
    next
      case nonmaster: False
      from keep[OF started nonmaster] have "node_role new_memory = node_role (java_memory state node)"
        "completed_persisted_state new_memory = completed_persisted_state (java_memory state node)" by simp_all
      then have "java_persisted_state (java_put state node condition new_memory new_messages) node = java_persisted_state state node"
        by (rule java_put_nonmaster_same[OF running cond nonmaster])
      then show ?thesis using nonmaster by simp
    qed
    show "held_pair
              (java_messages (java_put state node condition new_memory new_messages))
              (last_accepted_position (java_memory (java_put
                                                        state
                                                        node
                                                        condition
                                                        new_memory
                                                        new_messages) other))
              (last_accepted_value (java_memory (java_put
                                                     state
                                                     node
                                                     condition
                                                     new_memory
                                                     new_messages) other))
              (last_accepted_configuration (java_memory (java_put
                                                             state
                                                             node
                                                             condition
                                                             new_memory
                                                             new_messages) other))
          \<and> held_pair
                (java_messages (java_put state node condition new_memory new_messages))
                (on_disk_position (java_persisted_state (java_put
                                                             state
                                                             node
                                                             condition
                                                             new_memory
                                                             new_messages) other))
                (on_disk_value (java_persisted_state (java_put
                                                          state
                                                          node
                                                          condition
                                                          new_memory
                                                          new_messages) other))
                (on_disk_accepted_configuration (java_persisted_state (java_put
                                                                           state
                                                                           node
                                                                           condition
                                                                           new_memory
                                                                           new_messages) other))
          \<and> (\<forall>position value. claimed_state (java_memory (java_put
                                                              state
                                                              node
                                                              condition
                                                              new_memory
                                                              new_messages) other)
                              =
                               Some (position, value) \<longrightarrow>
                claim_pair
                    (java_messages (java_put state node condition new_memory new_messages))
                    position
                    value)"
      using True old new started persisted_state_new claims old_claims held_pair_mono[OF _ mono] mem msgs nodecase same_other
      by (cases "other = node") auto
  qed
qed

text \<open>
  Starting a node with a persisted state and an in-memory state whose pairs are published, and whose claim is, keeps the
  values published.
\<close>

lemma values_published_set:
  assumes ok: "values_published state"
    and memory: "held_pair
                     (java_messages state)
                     (last_accepted_position memory)
                     (last_accepted_value memory)
                     (last_accepted_configuration memory)"
    and persisted_state: "held_pair
                              (java_messages state)
                              (on_disk_position (java_persisted_state (java_set state node memory) node))
                              (on_disk_value (java_persisted_state (java_set state node memory) node))
                              (on_disk_accepted_configuration (java_persisted_state (java_set
                                                                                         state
                                                                                         node
                                                                                         memory) node))"
    and claims: "\<forall>position value. claimed_state memory = Some (position, value) \<longrightarrow>
      claim_pair (java_messages state) position value"
  shows "values_published (java_set state node memory)"
  unfolding values_published_def
proof (intro allI impI)
  fix other
  assume started: "java_started (java_set state node memory) other"
  show "held_pair
            (java_messages (java_set state node memory))
            (last_accepted_position (java_memory (java_set state node memory) other))
            (last_accepted_value (java_memory (java_set state node memory) other))
            (last_accepted_configuration (java_memory (java_set state node memory) other))
        \<and> held_pair
              (java_messages (java_set state node memory))
              (on_disk_position (java_persisted_state (java_set state node memory) other))
              (on_disk_value (java_persisted_state (java_set state node memory) other))
              (on_disk_accepted_configuration (java_persisted_state (java_set state node memory) other))
        \<and> (\<forall>position value. claimed_state (java_memory (java_set state node memory) other) = Some (position, value) \<longrightarrow>
              claim_pair (java_messages (java_set state node memory)) position value)"
  proof (cases "other = node")
    case True
    then show ?thesis using memory persisted_state claims by (simp add: persisted_state_of_def)
  next
    case False
    with started have "java_started state other" by simp
    then show ?thesis using ok False unfolding values_published_def by simp
  qed
qed

text \<open>
  Setting the in-memory state of a running node that is not master-eligible, with the role and the completed persisted state that it has, and the persisted
  state that it persists, leaves the values published if the in-memory state holds published pairs.
\<close>

lemma values_published_set_same:
  assumes ok: "values_published state" and running: "java_running state node"
    and nonmaster: "node_role memory \<noteq> Master_Eligible"
    and role: "node_role memory = node_role (java_memory state node)"
    and completed: "completed_persisted_state memory = completed_persisted_state (java_memory state node)"
    and memory: "held_pair
                     (java_messages state)
                     (last_accepted_position memory)
                     (last_accepted_value memory)
                     (last_accepted_configuration memory)"
    and claims: "\<forall>position value. claimed_state memory = Some (position, value) \<longrightarrow>
      claim_pair (java_messages state) position value"
  shows "values_published (java_set state node memory)"
proof (rule values_published_set[OF ok memory _ claims])
  have old: "held_pair
                 (java_messages state)
                 (on_disk_position (java_persisted_state state node))
                 (on_disk_value (java_persisted_state state node))
                 (on_disk_accepted_configuration (java_persisted_state state node))"
    using ok running unfolding values_published_def by auto
  show "held_pair
            (java_messages state)
            (on_disk_position (java_persisted_state (java_set state node memory) node))
            (on_disk_value (java_persisted_state (java_set state node memory) node))
            (on_disk_accepted_configuration (java_persisted_state (java_set state node memory) node))"
    unfolding java_set_nonmaster_same[OF running nonmaster role completed] by (rule old)
qed

lemma values_published_start:
  assumes ok: "values_published state"
    and memory: "held_pair
                     (java_messages state)
                     (last_accepted_position memory)
                     (last_accepted_value memory)
                     (last_accepted_configuration memory)"
    and persisted_state: "held_pair
                              (java_messages state)
                              (on_disk_position (java_persisted_state (java_start
                                                                           state
                                                                           node
                                                                           memory
                                                                           paths
                                                                           recorded) node))
                              (on_disk_value (java_persisted_state (java_start
                                                                        state
                                                                        node
                                                                        memory
                                                                        paths
                                                                        recorded) node))
                              (on_disk_accepted_configuration (java_persisted_state (java_start
                                                                                         state
                                                                                         node
                                                                                         memory
                                                                                         paths
                                                                                         recorded) node))"
    and claims: "\<forall>position value. claimed_state memory = Some (position, value) \<longrightarrow>
      claim_pair (java_messages state) position value"
  shows "values_published (java_start state node memory paths recorded)"
  unfolding values_published_def
proof (intro allI impI)
  fix other
  assume started: "java_started (java_start state node memory paths recorded) other"
  show "held_pair
            (java_messages (java_start state node memory paths recorded))
            (last_accepted_position (java_memory (java_start state node memory paths recorded) other))
            (last_accepted_value (java_memory (java_start state node memory paths recorded) other))
            (last_accepted_configuration (java_memory (java_start state node memory paths recorded) other))
        \<and> held_pair
              (java_messages (java_start state node memory paths recorded))
              (on_disk_position (java_persisted_state (java_start state node memory paths recorded) other))
              (on_disk_value (java_persisted_state (java_start state node memory paths recorded) other))
              (on_disk_accepted_configuration (java_persisted_state (java_start
                                                                         state
                                                                         node
                                                                         memory
                                                                         paths
                                                                         recorded) other))
        \<and> (\<forall>position value. claimed_state (java_memory (java_start state node memory paths recorded) other)
                            =
                             Some (position, value) \<longrightarrow>
              claim_pair
                  (java_messages (java_start state node memory paths recorded))
                  position
                  value)"
  proof (cases "other = node")
    case True
    then show ?thesis using memory persisted_state claims by (simp add: persisted_state_of_def)
  next
    case False
    with started have "java_started state other" by simp
    then show ?thesis using ok False unfolding values_published_def by simp
  qed
qed

text \<open>
  A write of the persisted state through \<open>java_persist\<close>, which has the same effect.
\<close>

lemma java_persist_values:
  assumes ok: "values_published state"
    and memory: "java_started state node \<Longrightarrow> held_pair
                                               (java_messages state)
                                               (last_accepted_position new_memory)
                                               (last_accepted_value new_memory)
                                               (last_accepted_configuration new_memory)"
    and persisted_state: "held_pair
                              (java_messages state)
                              (on_disk_position new_persisted_state)
                              (on_disk_value new_persisted_state)
                              (on_disk_accepted_configuration new_persisted_state)"
    and claims: "claimed_state new_memory = claimed_state (java_memory state node)"
    and data: "node_role new_memory = Data_Only \<Longrightarrow> completed_persisted_state new_memory = Some new_persisted_state"
    and role: "java_started state node \<Longrightarrow> node_role new_memory = node_role (java_memory state node)"
  shows "values_published (java_persist state node condition new_memory)"
proof (cases "java_running state node \<and> condition")
  case True
  then have started: "java_started state node" by simp
  have cl: "\<forall>position value. claimed_state new_memory = Some (position, value) \<longrightarrow>
      claim_pair (java_messages state) position value"
    using ok started claims unfolding values_published_def by metis
  have after: "held_pair
                   (java_messages state)
                   (on_disk_position (java_persisted_state (java_set state node new_memory) node))
                   (on_disk_value (java_persisted_state (java_set state node new_memory) node))
                   (on_disk_accepted_configuration (java_persisted_state (java_set
                                                                              state
                                                                              node
                                                                              new_memory) node))"
  proof (cases "node_role new_memory = Coordinating_Only")
    case coord: True
    have running: "java_running state node" using True by simp
    have "node_role (java_memory state node) = Coordinating_Only" using role[OF started] coord by simp
    then have "java_persisted_state (java_set state node new_memory) node = java_persisted_state state node"
      using coord running by simp
    then show ?thesis using ok started unfolding values_published_def by simp
  next
    case noncoord: False
    then show ?thesis
      using memory[OF started] persisted_state data by (cases "node_role new_memory") (simp_all add: persisted_state_of_def)
  qed
  show ?thesis
    unfolding java_persist_def using True cl values_published_set[OF ok memory[OF started] after] by simp
next
  case False
  then have "java_persist state node condition new_memory = state"
    unfolding java_persist_def by (rule if_not_P)
  then show ?thesis using ok by simp
qed

lemma queue_accepted[simp]:
  "last_accepted_position (queue_term node_memory_state) = last_accepted_position node_memory_state"
  "last_accepted_value (queue_term node_memory_state) = last_accepted_value node_memory_state"
  "last_accepted_position (queue_state node_memory_state) = last_accepted_position node_memory_state"
  "last_accepted_value (queue_state node_memory_state) = last_accepted_value node_memory_state"
  "last_accepted_configuration (queue_term node_memory_state) = last_accepted_configuration node_memory_state"
  "last_accepted_configuration (queue_state node_memory_state) = last_accepted_configuration node_memory_state"
  by (simp_all add: queue_term_def queue_state_def)

lemma values_published_initial: "values_published java_initial"
  by (simp add: values_published_def java_started_def java_initial_def)

lemma values_published_with_copies:
  assumes "\<not> stored_node other_state node"
  shows "values_published (java_with_copies other_state node copies) = values_published other_state"
  unfolding values_published_def using assms by simp

text \<open>
  An on-disk state that is ahead of a held pair (\<open>ahead_ok\<close>) is a held pair, and so a node that reads its stored persisted state (\<open>stored_node\<close>) and replaces it by one that is ahead of
  it keeps the values published.
\<close>

lemma held_pair_ahead_ok:
  assumes kinds: "ahead_ok initial_configuration messages persisted ahead"
  assumes old: "held_pair
                    messages
                    (on_disk_position persisted)
                    (on_disk_value persisted)
                    (on_disk_accepted_configuration persisted)"
  shows "held_pair
             messages
             (on_disk_position ahead)
             (on_disk_value ahead)
             (on_disk_accepted_configuration ahead)"
proof -
  from kinds obtain base later where base: "ahead_base initial_configuration messages persisted base"
    and old_eq: "ahead = base\<lparr>on_disk_term := later\<rparr>"
    unfolding ahead_ok_def by blast
  from base show ?thesis unfolding ahead_base_def
  proof (elim disjE)
    assume base_eq: "base = persisted"
    show ?thesis using old by (simp add: old_eq base_eq)
  next
    assume "\<exists>sender destination request payload.
              Publish_Msg sender destination request payload \<in> messages
              \<and> position_term (publication_position request) \<le> on_disk_term persisted
              \<and> on_disk_position persisted < publication_position request
              \<and> base = \<lparr>
                on_disk_term                    = on_disk_term persisted,
                on_disk_position                = publication_position request,
                on_disk_value                   = payload,
                on_disk_accepted_configuration  = publication_config request,
                on_disk_committed_configuration = publication_previous_config request
              \<rparr>
              \<and> 0 < position_term (publication_position request)
              \<and> publication_config request \<noteq> stale_config"
    then obtain sender destination request payload where
      msg: "Publish_Msg sender destination request payload \<in> messages"
      and base_eq: "base = \<lparr>
        on_disk_term                    = on_disk_term persisted,
        on_disk_position                = publication_position request,
        on_disk_value                   = payload,
        on_disk_accepted_configuration  = publication_config request,
        on_disk_committed_configuration = publication_previous_config request
      \<rparr>"
      by blast
    have fields: "on_disk_position ahead = publication_position request"
      "on_disk_value ahead = payload"
      by (simp_all add: old_eq base_eq)
    show ?thesis unfolding held_pair_def published_pair_def using msg fields by auto
  next
    assume "\<exists>leader destination commit_position.
              Commit_Msg leader destination commit_position \<in> messages
              \<and> commit_position = on_disk_position persisted
              \<and> position_term commit_position \<le> on_disk_term persisted
              \<and> on_disk_accepted_configuration persisted \<noteq> {}
              \<and> on_disk_accepted_configuration persisted \<noteq> stale_config
              \<and> base = persisted\<lparr>on_disk_committed_configuration := on_disk_accepted_configuration persisted\<rparr>"
    then obtain base_eq: "base = persisted\<lparr>on_disk_committed_configuration := on_disk_accepted_configuration persisted\<rparr>"
      by blast
    show ?thesis using old by (simp add: old_eq base_eq)
  next
    assume "on_disk_accepted_configuration persisted = {}
            \<and> on_disk_position persisted = position_zero
            \<and> base = persisted\<lparr>
              on_disk_value                   := initial_value,
              on_disk_accepted_configuration  := initial_configuration,
              on_disk_committed_configuration := initial_configuration
            \<rparr>"
    then have zero: "on_disk_position persisted = position_zero"
      and base_eq: "base = persisted\<lparr>
        on_disk_value                   := initial_value,
        on_disk_accepted_configuration  := initial_configuration,
        on_disk_committed_configuration := initial_configuration
      \<rparr>"
      by simp_all
    show ?thesis using zero by (simp add: old_eq base_eq held_pair_def published_pair_def)
  next
    assume "\<exists>other_position other_value.
               position_term other_position \<le> on_disk_term persisted
               \<and> on_disk_position persisted \<le> other_position
               \<and> claim_pair messages other_position other_value
               \<and> base = persisted\<lparr>
                 on_disk_position                := other_position,
                 on_disk_value                   := other_value,
                 on_disk_accepted_configuration  := stale_config,
                 on_disk_committed_configuration := stale_config
               \<rparr>"
    then obtain other_position other_value where
      claim: "claim_pair messages other_position other_value"
      and base_eq: "base = persisted\<lparr>
        on_disk_position                := other_position,
        on_disk_value                   := other_value,
        on_disk_accepted_configuration  := stale_config,
        on_disk_committed_configuration := stale_config
      \<rparr>"
      by blast
    show ?thesis using claim unfolding claim_pair_def held_pair_def by (auto simp: old_eq base_eq)
  qed
qed

text \<open>
  \<^bold>\<open>A step that changes the lifecycle of one node.\<close> The persisted state of a node that is starting up or running as a coordinating-only node is derived from its paths, so the steps that change them
  can change it in the same step. If \<open>state'\<close> differs from \<open>state\<close> in the lifecycle of \<open>node\<close> alone, and has no fewer messages, and the pairs that \<open>node\<close> holds in \<open>state'\<close> (in its memory and as its
  persisted state) are held there, then the values are published in \<open>state'\<close>. The other nodes' pairs stay held as the messages grow.
\<close>

lemma values_published_node_update:
  assumes ok: "values_published state"
  assumes other: "\<And>n. n \<noteq> node \<Longrightarrow> java_node state' n = java_node state n"
  assumes messages: "java_messages state \<subseteq> java_messages state'"
  assumes new: "java_started state' node \<Longrightarrow>
    held_pair
        (java_messages state')
        (last_accepted_position (java_memory state' node))
        (last_accepted_value (java_memory state' node))
        (last_accepted_configuration (java_memory state' node))
    \<and> held_pair
          (java_messages state')
          (on_disk_position (java_persisted_state state' node))
          (on_disk_value (java_persisted_state state' node))
          (on_disk_accepted_configuration (java_persisted_state state' node))
    \<and> (\<forall>position value. claimed_state (java_memory state' node) = Some (position, value) \<longrightarrow>
          claim_pair (java_messages state') position value)"
  shows "values_published state'"
  unfolding values_published_def
proof (intro allI impI)
  fix n
  assume n_started: "java_started state' n"
  show "held_pair
            (java_messages state')
            (last_accepted_position (java_memory state' n))
            (last_accepted_value (java_memory state' n))
            (last_accepted_configuration (java_memory state' n))
        \<and> held_pair
              (java_messages state')
              (on_disk_position (java_persisted_state state' n))
              (on_disk_value (java_persisted_state state' n))
              (on_disk_accepted_configuration (java_persisted_state state' n))
        \<and> (\<forall>position value. claimed_state (java_memory state' n) = Some (position, value) \<longrightarrow>
              claim_pair (java_messages state') position value)"
  proof (cases "n = node")
    case True
    then show ?thesis using new n_started by simp
  next
    case False
    then have same: "java_memory state' n = java_memory state n" "java_persisted_state state' n = java_persisted_state state n"
      "java_started state' n = java_started state n"
      using other by (simp_all add: java_memory_def java_persisted_state_def java_started_def)
    then have "java_started state n" using n_started by simp
    then have old: "held_pair
                        (java_messages state)
                        (last_accepted_position (java_memory state n))
                        (last_accepted_value (java_memory state n))
                        (last_accepted_configuration (java_memory state n))
                    \<and> held_pair
                          (java_messages state)
                          (on_disk_position (java_persisted_state state n))
                          (on_disk_value (java_persisted_state state n))
                          (on_disk_accepted_configuration (java_persisted_state state n))
                    \<and> (\<forall>position value. claimed_state (java_memory state n) = Some (position, value) \<longrightarrow>
                          claim_pair (java_messages state) position value)"
      using ok unfolding values_published_def by blast
    then show ?thesis using same held_pair_mono[OF _ messages] claim_pair_mono[OF _ messages] by metis
  qed
qed

lemma values_published_to_starting:
  assumes ok: "values_published state"
  assumes started: "java_started state node"
  assumes ahead: "ahead_ok
                      initial_configuration
                      (java_messages state)
                      (java_persisted_state state node)
                      (node_guarantee_state state node)"
  assumes read: "ahead_ok
                     initial_configuration
                     (java_messages state)
                     (java_persisted_state state node)
                     (start_on_disk_state action)"
  shows "values_published (java_to_starting state node action remaining)"
proof (rule values_published_node_update[OF ok])
  fix other
  assume "other \<noteq> node"
  then show "java_node (java_to_starting state node action remaining) other = java_node state other"
    by (simp add: java_node_to_starting)
next
  show "java_messages state \<subseteq> java_messages (java_to_starting state node action remaining)" by simp
next
  have old: "held_pair
                 (java_messages state)
                 (on_disk_position (java_persisted_state state node))
                 (on_disk_value (java_persisted_state state node))
                 (on_disk_accepted_configuration (java_persisted_state state node))"
    using ok started unfolding values_published_def by blast
  have read_held: "held_pair
                       (java_messages state)
                       (on_disk_position (start_on_disk_state action))
                       (on_disk_value (start_on_disk_state action))
                       (on_disk_accepted_configuration (start_on_disk_state action))"
    by (rule held_pair_ahead_ok[OF read old])
  have guarantee_held: "held_pair
                            (java_messages state)
                            (on_disk_position (node_guarantee_state state node))
                            (on_disk_value (node_guarantee_state state node))
                            (on_disk_accepted_configuration (node_guarantee_state state node))"
    by (rule held_pair_ahead_ok[OF ahead old])
  note ks = java_to_starting_same[OF started, of action remaining]
  show "java_started (java_to_starting state node action remaining) node \<Longrightarrow>
        held_pair
            (java_messages (java_to_starting state node action remaining))
            (last_accepted_position (java_memory (java_to_starting state node action remaining) node))
            (last_accepted_value (java_memory (java_to_starting state node action remaining) node))
            (last_accepted_configuration (java_memory (java_to_starting state node action remaining) node))
        \<and> held_pair
              (java_messages (java_to_starting state node action remaining))
              (on_disk_position (java_persisted_state (java_to_starting state node action remaining) node))
              (on_disk_value (java_persisted_state (java_to_starting state node action remaining) node))
              (on_disk_accepted_configuration (java_persisted_state (java_to_starting
                                                                         state
                                                                         node
                                                                         action
                                                                         remaining) node))
        \<and> (\<forall>position value. claimed_state (java_memory (java_to_starting state node action remaining) node) = Some (position, value) \<longrightarrow>
              claim_pair
                  (java_messages (java_to_starting state node action remaining))
                  position
                  value)"
    using ks read_held guarantee_held by (simp add: starting_memory_def memory_of_persisted_state_def)
qed

lemma values_published_with_recorded:
  assumes "\<not> stored_node other_state node"
  shows "values_published (java_with_recorded other_state node recorded) = values_published other_state"
  unfolding values_published_def using assms by simp

lemma values_published_with_write[simp]:
  "values_published (java_with_write other_state node pending remaining failed) = values_published other_state"
  unfolding values_published_def by simp

text \<open>
  A restart that reads the persisted state, or an empty on-disk state if it has not started, keeps the
  values published.
\<close>

lemma values_published_start_reads:
  assumes ok: "values_published state"
    and target: "start_target initial_configuration state node read_state"
    and recorded_eq: "new_role = Coordinating_Only \<Longrightarrow> recorded = java_recorded state node"
    and start_rise: "java_started state node \<Longrightarrow> ahead_ok
                                                   initial_configuration
                                                   (java_messages state)
                                                   (java_persisted_state state node)
                                                   (node_guarantee_state state node)"
  shows "values_published (java_start
                               state
                               node
                               ((memory_of_persisted_state new_role read_state)\<lparr>ephemeral_id := ephemeral\<rparr>)
                               paths
                               recorded)"
proof -
  let ?old_persisted_state = "read_state"
  have old: "java_started state node \<Longrightarrow> held_pair
                                           (java_messages state)
                                           (on_disk_position (java_persisted_state state node))
                                           (on_disk_value (java_persisted_state state node))
                                           (on_disk_accepted_configuration (java_persisted_state state node))"
    using ok unfolding values_published_def by blast
  have old_pair: "held_pair
                      (java_messages state)
                      (on_disk_position ?old_persisted_state)
                      (on_disk_value ?old_persisted_state)
                      (on_disk_accepted_configuration ?old_persisted_state)"
  proof (cases "java_started state node")
    case unstarted: False
    from target unstarted have "?old_persisted_state = no_on_disk_state" unfolding start_target_def by blast
    then show ?thesis by (simp add: no_on_disk_state_def held_pair_def published_pair_def)
  next
    case started: True
    from target started
    have kinds: "ahead_ok
                     initial_configuration
                     (java_messages state)
                     (java_persisted_state state node) ?old_persisted_state"
      unfolding start_target_def by blast
    then obtain base later where base: "ahead_base
                                            initial_configuration
                                            (java_messages state)
                                            (java_persisted_state state node)
                                            base"
      and old_eq: "?old_persisted_state = base\<lparr>on_disk_term := later\<rparr>"
      unfolding ahead_ok_def by blast
    from base show ?thesis unfolding ahead_base_def
    proof (elim disjE)
      assume base_eq: "base = java_persisted_state state node"
      show ?thesis using old[OF started] by (simp add: old_eq base_eq)
    next
      assume "\<exists>sender destination request payload.
                Publish_Msg sender destination request payload \<in> java_messages state
                \<and> position_term (publication_position request) \<le> on_disk_term (java_persisted_state state node)
                \<and> on_disk_position (java_persisted_state state node) < publication_position request
                \<and> base = \<lparr>
                  on_disk_term                    = on_disk_term (java_persisted_state state node),
                  on_disk_position                = publication_position request,
                  on_disk_value                   = payload,
                  on_disk_accepted_configuration  = publication_config request,
                  on_disk_committed_configuration = publication_previous_config request
                \<rparr>
                \<and> 0 < position_term (publication_position request)
                \<and> publication_config request \<noteq> stale_config"
      then obtain sender destination request payload where
        msg: "Publish_Msg sender destination request payload \<in> java_messages state"
        and base_eq: "base = \<lparr>
          on_disk_term                    = on_disk_term (java_persisted_state state node),
          on_disk_position                = publication_position request,
          on_disk_value                   = payload,
          on_disk_accepted_configuration  = publication_config request,
          on_disk_committed_configuration = publication_previous_config request
        \<rparr>"
        by blast
      have fields: "on_disk_position ?old_persisted_state = publication_position request"
        "on_disk_value ?old_persisted_state = payload"
        by (simp_all add: old_eq base_eq)
      show ?thesis unfolding held_pair_def published_pair_def using msg fields by auto
    next
      assume "\<exists>leader destination commit_position.
                Commit_Msg leader destination commit_position \<in> java_messages state
                \<and> commit_position = on_disk_position (java_persisted_state state node)
                \<and> position_term commit_position \<le> on_disk_term (java_persisted_state state node)
                \<and> on_disk_accepted_configuration (java_persisted_state state node) \<noteq> {}
                \<and> on_disk_accepted_configuration (java_persisted_state state node) \<noteq> stale_config
                \<and> base = (java_persisted_state state node)\<lparr>
                     on_disk_committed_configuration := on_disk_accepted_configuration (java_persisted_state state node)\<rparr>"
      then obtain base_eq: "base = (java_persisted_state state node)\<lparr>
                              on_disk_committed_configuration := on_disk_accepted_configuration (java_persisted_state state node)\<rparr>"
        by blast
      show ?thesis using old[OF started] by (simp add: old_eq base_eq)
    next
      assume "on_disk_accepted_configuration (java_persisted_state state node) = {}
              \<and> on_disk_position (java_persisted_state state node) = position_zero
              \<and> base = (java_persisted_state state node)\<lparr>
                on_disk_value                   := initial_value,
                on_disk_accepted_configuration  := initial_configuration,
                on_disk_committed_configuration := initial_configuration
              \<rparr>"
      then have zero: "on_disk_position (java_persisted_state state node) = position_zero"
        and base_eq: "base = (java_persisted_state state node)\<lparr>
          on_disk_value                   := initial_value,
          on_disk_accepted_configuration  := initial_configuration,
          on_disk_committed_configuration := initial_configuration
        \<rparr>"
        by simp_all
      show ?thesis using zero by (simp add: old_eq base_eq held_pair_def published_pair_def)
    next
      assume "\<exists>other_position other_value.
                 position_term other_position \<le> on_disk_term (java_persisted_state state node)
                 \<and> on_disk_position (java_persisted_state state node) \<le> other_position
                 \<and> claim_pair (java_messages state) other_position other_value
                 \<and> base = (java_persisted_state state node)\<lparr>
                   on_disk_position                := other_position,
                   on_disk_value                   := other_value,
                   on_disk_accepted_configuration  := stale_config,
                   on_disk_committed_configuration := stale_config
                 \<rparr>"
      then obtain other_position other_value where
        claim: "claim_pair (java_messages state) other_position other_value"
        and base_eq: "base = (java_persisted_state state node)\<lparr>
          on_disk_position                := other_position,
          on_disk_value                   := other_value,
          on_disk_accepted_configuration  := stale_config,
          on_disk_committed_configuration := stale_config
        \<rparr>"
        by blast
      show ?thesis using claim unfolding claim_pair_def held_pair_def by (auto simp: old_eq base_eq)
    qed
  qed
  have persisted_state_pair: "held_pair
                                  (java_messages state)
                                  (on_disk_position (if new_role = Coordinating_Only then node_guarantee_state state node else read_state))
                                  (on_disk_value (if new_role = Coordinating_Only then node_guarantee_state state node else read_state))
                                  (on_disk_accepted_configuration
                                     (if new_role = Coordinating_Only then node_guarantee_state state node else read_state))"
  proof (cases "new_role = Coordinating_Only")
    case False
    then show ?thesis using old_pair by simp
  next
    case True
    show ?thesis
    proof (cases "java_started state node")
      case started: True
      then show ?thesis using True held_pair_ahead_ok[OF start_rise[OF started] old[OF started]] by simp
    next
      case unstarted: False
      then have "node_guarantee_state state node = no_on_disk_state"
        by (cases "java_node state node") (simp_all add: node_guarantee_state_def java_copies_def java_recorded_def java_started_def)
      then show ?thesis using True by (simp add: no_on_disk_state_def held_pair_def published_pair_def)
    qed
  qed
  show ?thesis
    proof -
    let ?memory = "(memory_of_persisted_state new_role read_state)\<lparr>ephemeral_id := ephemeral\<rparr>"
    let ?stored = "if new_role = Coordinating_Only then node_guarantee_state state node else read_state"
    have memory_ok: "held_pair
                         (java_messages state)
                         (last_accepted_position ?memory)
                         (last_accepted_value ?memory)
                         (last_accepted_configuration ?memory)"
      using old_pair by (simp add: memory_of_persisted_state_def)
    have after_eq: "java_persisted_state (java_start state node ?memory paths recorded) node = ?stored"
      using recorded_eq by (cases new_role) (simp_all add: node_guarantee_state_def)
    have after_ok: "held_pair
                        (java_messages state)
                        (on_disk_position (java_persisted_state (java_start state node ?memory paths recorded) node))
                        (on_disk_value (java_persisted_state (java_start state node ?memory paths recorded) node))
                        (on_disk_accepted_configuration (java_persisted_state (java_start state node ?memory paths recorded) node))"
      unfolding after_eq by (rule persisted_state_pair)
    have claims_ok: "\<forall>position value. claimed_state ?memory = Some (position, value) \<longrightarrow>
                       claim_pair (java_messages state) position value"
      by (simp add: memory_of_persisted_state_def)
    show ?thesis by (rule values_published_start[OF ok memory_ok after_ok claims_ok])
    qed
qed

lemma values_published_restart_reads:
  assumes ok: "values_published state"
    and target: "start_target initial_configuration state node read_state"
    and start_rise: "java_started state node \<Longrightarrow> ahead_ok
                                                   initial_configuration
                                                   (java_messages state)
                                                   (java_persisted_state state node)
                                                   (node_guarantee_state state node)"
  shows "values_published (java_call state (Java_GatewayMetaState_start
                                                node
                                                new_role
                                                paths
                                                read_state))"
proof (cases "java_decommissioned state node")
  case True
  then show ?thesis using ok by simp
next
  case alive: False
  show ?thesis using values_published_start_reads[OF ok target _ start_rise] alive by simp
qed

lemma values_published_complete_reads:
  assumes ok: "values_published state"
    and target: "start_target initial_configuration state node read_state"
    and start_rise: "java_started state node \<Longrightarrow> ahead_ok
                                                   initial_configuration
                                                   (java_messages state)
                                                   (java_persisted_state state node)
                                                   (node_guarantee_state state node)"
  shows "values_published (java_complete state (Java_GatewayMetaState_start
                                                    node
                                                    new_role
                                                    paths
                                                    read_state))"
  using values_published_start_reads[OF ok target _ start_rise] by (simp add: java_complete_start)

lemma values_published_plain_call:
  assumes ok: "values_published state"
  assumes contract: "java_call state action \<noteq> state \<longrightarrow> action_contract
                                                          initial_configuration
                                                          state
                                                          action"
  assumes plain: "\<not> write_step action"
  assumes copies: "copies_ok initial_configuration state"
  assumes finite_copies: "copies_finite state"
  assumes start_rise: "\<And>node new_role paths read_state. action = Java_GatewayMetaState_start
                                                                     node
                                                                     new_role
                                                                     paths
                                                                     read_state \<Longrightarrow>
    guarantee_ahead_ok initial_configuration state"
  shows "values_published (java_call state action)"
proof (cases "java_call state action = state")
  case True
  with ok show ?thesis by simp
next
  case False
  with contract have contract: "action_contract initial_configuration state action" by simp
  have old: "\<And>node. java_started state node \<Longrightarrow> held_pair
                                                  (java_messages state)
                                                  (last_accepted_position (java_memory state node))
                                                  (last_accepted_value (java_memory state node))
                                                  (last_accepted_configuration (java_memory state node))
                                              \<and> held_pair
                                                    (java_messages state)
                                                    (on_disk_position (java_persisted_state state node))
                                                    (on_disk_value (java_persisted_state state node))
                                                    (on_disk_accepted_configuration (java_persisted_state state node))"
    using ok unfolding values_published_def by blast
  show ?thesis
  proof (cases action)
    case (Java_CoordinationState_setInitialState node initial_position new_value initial_accepted_config initial_committed_config)
    then have "initial_position = position_zero" "new_value = initial_value"
      using contract by (auto simp: Let_def)
    then show ?thesis unfolding Java_CoordinationState_setInitialState java_call.simps Let_def
      by (intro java_put_values[OF ok]; (simp add: held_pair_def published_pair_def | simp))
  next
    case (Java_CoordinationState_handleStartJoin voter candidate new_term)
    show ?thesis unfolding Java_CoordinationState_handleStartJoin java_call.simps Let_def
      by (rule java_put_values[OF ok]; ((simp, rule held_pair_mono[OF old[THEN conjunct1]], blast+) | simp))
  next
    case (Java_CoordinationState_handleJoin voter voter_role candidate join_term voter_position)
    show ?thesis unfolding Java_CoordinationState_handleJoin java_call.simps Let_def
      by (rule java_put_values[OF ok]; ((simp, rule held_pair_mono[OF old[THEN conjunct1]], blast+) | simp))
  next
    case (Java_CoordinationState_handleClientValue leader new_term version new_value new_config previous_config)
    show ?thesis unfolding Java_CoordinationState_handleClientValue java_call.simps Let_def
      by (rule java_put_values[OF ok]; ((simp, rule held_pair_mono[OF old[THEN conjunct1]], blast+) | simp))
  next
    case (Java_CoordinationState_handlePublishRequest node request new_value)
    with contract obtain sender where message: "Publish_Msg
                                                    sender
                                                    (address_of state node)
                                                    request
                                                    new_value \<in> java_messages state" by auto
    show ?thesis unfolding Java_CoordinationState_handlePublishRequest java_call.simps Let_def
      by (rule java_put_values[OF ok]; ((simp add: held_pair_def published_pair_def, blast intro: message) | simp))
  next
    case (Java_CoordinationState_handlePublishResponse voter voter_role leader position)
    show ?thesis unfolding Java_CoordinationState_handlePublishResponse java_call.simps Let_def
      by (rule java_put_values[OF ok]; ((simp split del: if_split, rule held_pair_mono[OF old[THEN conjunct1]], (rule Un_upper1 | assumption)+) | simp))
  next
    case (Java_CoordinationState_handleCommit node leader position)
    let ?memory = "java_memory state node"
    let ?new = "queue_state (?memory\<lparr>last_committed_configuration := last_accepted_configuration ?memory\<rparr>)"
    have put: "\<And>condition. values_published (java_put state node condition ?new {})"
      by (rule java_put_values[OF ok]; ((simp, rule held_pair_mono[OF old[THEN conjunct1]], blast+) | simp))
    have persist: "\<And>condition t p. node_role ?memory = Coordinating_Only \<Longrightarrow> startup_persisted ?memory = Some (t, p) \<Longrightarrow> values_published
        (java_persist state node condition (?new\<lparr>startup_persisted := None\<rparr>))"
    proof -
      fix condition t p
      assume coordinating: "node_role ?memory = Coordinating_Only" and startup: "startup_persisted ?memory = Some (t, p)"
      have started: "java_started state node"
        using startup by (cases "java_node state node") (auto simp: java_memory_def unstarted_memory_def java_started_def)
      from copies startup started have published: "published_position (java_messages state) p"
        unfolding copies_ok_def by blast
      show "values_published (java_persist state node condition (?new\<lparr>startup_persisted := None\<rparr>))"
        by (rule java_persist_values[OF ok, where new_persisted_state = "replaced_on_disk_state t p"])
           (use old[THEN conjunct1] published coordinating in \<open>auto simp: held_pair_def replaced_on_disk_state_def queue_state_def\<close>)
    qed
    show ?thesis
    proof (cases "startup_persisted ?memory")
      case None
      then show ?thesis unfolding Java_CoordinationState_handleCommit java_call.simps Let_def using put by simp
    next
      case (Some tp)
      then obtain t p where startup: "startup_persisted ?memory = Some (t, p)" by (cases tp) simp
      then show ?thesis
        unfolding Java_CoordinationState_handleCommit java_call.simps Let_def using put persist[OF _ startup] by (simp split: if_splits)
    qed
  next
    case (Java_GatewayMetaState_start node new_role paths read_state)
    have "start_target initial_configuration state node read_state"
      using contract unfolding Java_GatewayMetaState_start by simp
    moreover have "java_started state node \<Longrightarrow> ahead_ok
                                                 initial_configuration
                                                 (java_messages state)
                                                 (java_persisted_state state node)
                                                 (node_guarantee_state state node)"
      using start_rise[OF Java_GatewayMetaState_start] unfolding guarantee_ahead_ok_def by blast
    ultimately show ?thesis unfolding Java_GatewayMetaState_start by (rule values_published_restart_reads[OF ok])
  next
    case (Java_Writer_prepareCommit inner)
    then show ?thesis using plain by simp
  next
    case (Java_Writer_completeCommit inner path)
    then show ?thesis using plain by simp
  next
    case (Java_Writer_completeCommit_fails inner)
    then show ?thesis using plain by simp
  next
    case (Java_Decommission node)
    show ?thesis unfolding Java_Decommission java_call.simps
      using ok by (auto simp: values_published_def java_started_def java_memory_def java_persisted_state_def split: if_splits)
  next
    case (Java_AsyncPersistedState_doRun_claim node)
    show ?thesis
    proof (cases "java_running state node
                  \<and> node_role (java_memory state node) = Data_Only
                  \<and> claimed_term (java_memory state node) = None
                  \<and> claimed_state (java_memory state node) = None
                  \<and> (new_current_term_queued (java_memory state node)
                     \<or> new_state_queued (java_memory state node))")
      case False
      have "java_call state action = state"
        unfolding Java_AsyncPersistedState_doRun_claim java_call.simps Let_def java_put_def by (rule if_not_P[OF False])
      then show ?thesis using ok by simp
    next
      case True
      then have started: "java_started state node" and data: "node_role (java_memory state node) = Data_Only" by simp_all
      from old[OF started] have memory_pair: "held_pair
                                                  (java_messages state)
                                                  (last_accepted_position (java_memory state node))
                                                  (last_accepted_value (java_memory state node))
                                                  (last_accepted_configuration (java_memory state node))"
        and persisted_state_pair: "held_pair
                                       (java_messages state)
                                       (on_disk_position (java_persisted_state state node))
                                       (on_disk_value (java_persisted_state state node))
                                       (on_disk_accepted_configuration (java_persisted_state state node))"
        by blast+
      have claim_pair: "claim_pair
                            (java_messages state)
                            (last_accepted_position (java_memory state node))
                            (last_accepted_value (java_memory state node))"
        by (rule held_pair_claim[OF memory_pair])
      have eq: "java_call state action = java_set
                                             state
                                             node
                                             ((java_memory state node)\<lparr>
                                               new_current_term_queued := False,
                                               new_state_queued        := False,
                                               claimed_term            := (if new_current_term_queued (java_memory state node) then Some (current_term (java_memory state node)) else None),
                                               claimed_state           := (if new_state_queued (java_memory state node)
                                                                           then Some (last_accepted_position (java_memory state node), last_accepted_value (java_memory state node))
                                                                           else None)
                                             \<rparr>)"
        using True data unfolding Java_AsyncPersistedState_doRun_claim java_call.simps Let_def java_put_def by simp
      have running: "java_running state node" using True by simp
      show ?thesis unfolding eq
        by (rule values_published_set_same[OF ok running]) (use data memory_pair claim_pair in simp_all)
    qed
  next
    case (Java_AsyncPersistedState_doRun_setCurrentTerm node)
    show ?thesis
    proof (cases "java_running state node
                  \<and> node_role (java_memory state node) = Data_Only
                  \<and> claimed_term (java_memory state node) \<noteq> None")
      case False
      have "java_call state action = state"
        unfolding Java_AsyncPersistedState_doRun_setCurrentTerm java_call.simps Let_def java_persist_def by (rule if_not_P[OF False])
      then show ?thesis using ok by simp
    next
      case True
      then have started: "java_started state node" by simp
      from ok started have pairs: "held_pair
                                       (java_messages state)
                                       (last_accepted_position (java_memory state node))
                                       (last_accepted_value (java_memory state node))
                                       (last_accepted_configuration (java_memory state node))"
        "held_pair
             (java_messages state)
             (on_disk_position (java_persisted_state state node))
             (on_disk_value (java_persisted_state state node))
             (on_disk_accepted_configuration (java_persisted_state state node))"
        "\<forall>position value. claimed_state (java_memory state node) = Some (position, value) \<longrightarrow>
            claim_pair (java_messages state) position value"
        unfolding values_published_def by blast+
      have eq: "java_call state action = java_set
                                             state
                                             node
                                             ((java_memory state node)\<lparr>
                                               claimed_term              := None,
                                               completed_persisted_state := Some ((java_persisted_state state node)\<lparr>
                                                 on_disk_term := the (claimed_term (java_memory state node))
                                               \<rparr>)
                                             \<rparr>)"
        using True unfolding Java_AsyncPersistedState_doRun_setCurrentTerm java_call.simps Let_def java_persist_def by simp
      show ?thesis unfolding eq
        by (rule values_published_set[OF ok _ _ _]) (use pairs True in simp_all)
    qed
  next
    case (Java_AsyncPersistedState_doRun_setLastAcceptedState node)
    show ?thesis
    proof (cases "java_running state node
                  \<and> node_role (java_memory state node) = Data_Only
                  \<and> claimed_term (java_memory state node) = None
                  \<and> claimed_state (java_memory state node) \<noteq> None")
      case False
      have "java_call state action = state"
        unfolding Java_AsyncPersistedState_doRun_setLastAcceptedState java_call.simps Let_def java_persist_def by (rule if_not_P[OF False])
      then show ?thesis using ok by simp
    next
      case True
      then have started: "java_started state node" by simp
      from True obtain claimed_position claimed_value where claimed: "claimed_state (java_memory state node) = Some (claimed_position, claimed_value)"
        by auto
      from ok started have pairs: "held_pair
                                       (java_messages state)
                                       (last_accepted_position (java_memory state node))
                                       (last_accepted_value (java_memory state node))
                                       (last_accepted_configuration (java_memory state node))"
        "\<forall>position value. claimed_state (java_memory state node) = Some (position, value) \<longrightarrow>
            claim_pair (java_messages state) position value"
        unfolding values_published_def by blast+
      have eq: "java_call state action = java_set
                                             state
                                             node
                                             ((java_memory state node)\<lparr>
                                               claimed_state             := None,
                                               completed_persisted_state := Some ((java_persisted_state state node)\<lparr>
                                                 on_disk_position                := claimed_position,
                                                 on_disk_value                   := claimed_value,
                                                 on_disk_accepted_configuration  := stale_config,
                                                 on_disk_committed_configuration := stale_config
                                               \<rparr>)
                                             \<rparr>)"
        using True claimed unfolding Java_AsyncPersistedState_doRun_setLastAcceptedState java_call.simps Let_def java_persist_def by simp
      show ?thesis unfolding eq
        by (rule values_published_set[OF ok]) (use pairs claimed True in \<open>simp_all add: held_pair_def claim_pair_def\<close>)
    qed
  qed
qed

text \<open>
  The steps of a write only change what the paths of the node hold, and which call it is writing, and its last step
  returns the call. A restart in the middle of a write keeps the values published (\<open>values_published_restart_reads\<close>):
  the node starts from the persisted state of the call, or from the persisted state before it.
\<close>

lemma values_published_return:
  assumes ok: "values_published state"
  assumes inner_write: "write_action inner"
  assumes nonstart: "\<not> is_start inner"
  assumes inner_contract: "action_contract initial_configuration state inner"
  assumes copies: "copies_ok initial_configuration state"
  assumes finite_copies: "copies_finite state"
  shows "values_published (java_with_write (java_call state inner) node None {} False)"
proof -
  have plain_inner: "\<not> write_step inner" using inner_write by (cases inner) simp_all
  have contract_inner: "java_call state inner \<noteq> state \<longrightarrow> action_contract
                                                            initial_configuration
                                                            state
                                                            inner"
    using inner_contract by simp
  have "values_published (java_call state inner)"
    by (rule values_published_plain_call[OF ok contract_inner plain_inner copies finite_copies])
       (use nonstart in simp)
  then show ?thesis by simp
qed

lemma values_published_complete:
  assumes ok: "values_published state"
  assumes inner_write: "write_action inner"
  assumes inner_contract: "action_contract initial_configuration state inner"
  assumes started: "java_started state (action_node inner)"
  assumes copies: "copies_ok initial_configuration state"
  assumes finite_copies: "copies_finite state"
  assumes start_rise: "guarantee_ahead_ok initial_configuration state"
  shows "values_published (java_with_write (java_complete state inner) node None {} False)"
proof (cases "is_start inner")
  case False
  then show ?thesis
    using values_published_return[OF ok inner_write False inner_contract copies finite_copies, of node]
    by (simp add: java_complete_nonstart)
next
  case True
  then obtain start_node new_role paths read_state where inner_def:
    "inner = Java_GatewayMetaState_start start_node new_role paths read_state" by (cases inner) simp_all
  have target: "start_target initial_configuration state start_node read_state"
    using inner_contract inner_def by simp
  have rise: "java_started state start_node \<Longrightarrow> ahead_ok
                                                  initial_configuration
                                                  (java_messages state)
                                                  (java_persisted_state state start_node)
                                                  (node_guarantee_state state start_node)"
    using start_rise unfolding guarantee_ahead_ok_def by blast
  show ?thesis using values_published_complete_reads[OF ok target rise] inner_def by simp
qed

lemma call_messages_mono: "java_messages state \<subseteq> java_messages (java_call state action)"
  by (induction action)
     (auto simp: java_put_def java_persist_def Let_def split: if_splits option.splits prod.splits)

lemma values_published_call:
  assumes ok: "values_published state"
  assumes contract: "java_call state action \<noteq> state \<longrightarrow> caller_contract
                                                          initial_configuration
                                                          state
                                                          action"
  assumes copies: "copies_ok initial_configuration state"
  assumes recorded: "recorded_ok state"
  assumes writer: "writer_target_ok state"
  assumes finite_copies: "copies_finite state"
  assumes rise: "\<And>inner path. action = Java_Writer_completeCommit inner path \<Longrightarrow>
    write_action inner \<Longrightarrow> action_contract initial_configuration state inner \<Longrightarrow>
    java_pending state (action_node inner) = Some inner
    \<and> \<not> java_failed state (action_node inner)
    \<and> path \<in> java_remaining state (action_node inner) \<Longrightarrow>
    java_remaining state (action_node inner) \<noteq> {path} \<Longrightarrow>
    stored_node state (action_node inner) \<longrightarrow> more_rise initial_configuration state inner path"
  assumes rise_last: "\<And>inner path. action = Java_Writer_completeCommit inner path \<Longrightarrow>
    write_action inner \<Longrightarrow> action_contract initial_configuration state inner \<Longrightarrow>
    java_pending state (action_node inner) = Some inner
    \<and> \<not> java_failed state (action_node inner)
    \<and> path \<in> java_remaining state (action_node inner) \<Longrightarrow>
    java_remaining state (action_node inner) = {path} \<Longrightarrow>
    last_rise initial_configuration state inner path"
  assumes start_rise: "guarantee_ahead_ok initial_configuration state"
  shows "values_published (java_call state action)"
proof (cases "write_step action")
  case False
  have "java_call state action \<noteq> state \<longrightarrow> action_contract initial_configuration state action"
    using contract False caller_contract_action[OF False _ copies recorded] by blast
  then show ?thesis by (rule values_published_plain_call[OF ok _ False copies finite_copies]) (use start_rise in simp)
next
  case step: True
  show ?thesis
  proof (cases "java_call state action = state")
    case True
    with ok show ?thesis by simp
  next
    case changed: False
    with contract have cc: "caller_contract initial_configuration state action" by simp
    show ?thesis
      using step
    proof (cases rule: write_step_cases)
      case (Java_Writer_prepareCommit inner)
      from cc have prepare_contract: "caller_contract
                                          initial_configuration
                                          state
                                          (Java_Writer_prepareCommit inner)"
        using Java_Writer_prepareCommit by simp
      from caller_contract_prepare[OF prepare_contract copies recorded]
      have inner_write: "write_action inner" and inner_contract: "action_contract
                                                                      initial_configuration
                                                                      state
                                                                      inner"
        by simp_all
      have "java_call state action = state
            \<or> (\<exists>target. java_call state action
                = java_with_write
                      state
                      (action_node inner)
                      (Some (inner, target))
                      (writer_paths state inner)
                      False)
            \<or> (is_start inner
               \<and> java_started state (action_node inner)
               \<and> java_call state action
                 = java_to_starting state (action_node inner) inner (writer_paths state inner))"
        using Java_Writer_prepareCommit by (auto simp: Let_def split: if_splits)
      moreover have "is_start inner \<Longrightarrow> java_started state (action_node inner) \<Longrightarrow>
                     values_published (java_to_starting
                                           state
                                           (action_node inner)
                                           inner
                                           (writer_paths state inner))"
      proof -
        assume st: "is_start inner" and sd: "java_started state (action_node inner)"
        from st obtain node new_role paths read_state where inner_def:
          "inner = Java_GatewayMetaState_start node new_role paths read_state" by (cases inner) simp_all
        have target: "start_target initial_configuration state node read_state"
          using inner_contract inner_def by simp
        have sd': "java_started state node" using sd inner_def by simp
        have read: "ahead_ok
                        initial_configuration
                        (java_messages state)
                        (java_persisted_state state node)
                        (start_on_disk_state inner)"
          using target sd' inner_def unfolding start_target_def by simp
        have guarantee: "ahead_ok
                             initial_configuration
                             (java_messages state)
                             (java_persisted_state state node)
                             (node_guarantee_state state node)"
          using start_rise sd' unfolding guarantee_ahead_ok_def by blast
        have "values_published (java_to_starting state node inner (writer_paths state inner))"
          by (rule values_published_to_starting[OF ok sd' guarantee read])
        then show ?thesis using inner_def by simp
      qed
      ultimately show ?thesis using ok by auto
    next
      case (Java_Writer_completeCommit inner path)
      from cc have inner_write: "write_action inner" and inner_contract: "action_contract
                                                                              initial_configuration
                                                                              state
                                                                              inner"
        and pending: "java_pending state (action_node inner) = Some inner"
        using Java_Writer_completeCommit by simp_all
      have started: "java_started state (action_node inner)" by (rule java_pending_started) (simp add: pending)
      show ?thesis
      proof (cases "java_pending state (action_node inner) = Some inner
                    \<and> \<not> java_failed state (action_node inner)
                    \<and> path \<in> java_remaining state (action_node inner)")
        case False
        then have "java_call state (Java_Writer_completeCommit inner path) = state" by (auto simp: Let_def)
        then show ?thesis using Java_Writer_completeCommit ok by simp
      next
        case True
        then have nf: "\<not> java_failed state (action_node inner)" and pa: "path \<in> java_remaining state (action_node inner)"
          using pending by simp_all
        show ?thesis
        proof (cases "java_remaining state (action_node inner) = {path}")
          case last: True
          have call: "java_call state action = last_state state inner path"
            unfolding Java_Writer_completeCommit by (rule complete_commit_last_state[OF writer pending nf pa last])
          have lr: "last_rise initial_configuration state inner path"
            by (rule rise_last[OF Java_Writer_completeCommit inner_write inner_contract True last])
          have complete_ok: "values_published (java_with_write
                                                   (java_complete state inner)
                                                   (action_node inner)
                                                   None
                                                   {}
                                                   False)"
            by (rule values_published_complete[OF ok inner_write inner_contract started copies finite_copies start_rise])
          have old: "held_pair
                         (java_messages state)
                         (on_disk_position (java_persisted_state state (action_node inner)))
                         (on_disk_value (java_persisted_state state (action_node inner)))
                         (on_disk_accepted_configuration (java_persisted_state state (action_node inner)))"
            using ok started unfolding values_published_def by blast
          have target_held: "held_pair
                                 (java_messages state)
                                 (on_disk_position (complete_target state inner))
                                 (on_disk_value (complete_target state inner))
                                 (on_disk_accepted_configuration (complete_target state inner))"
            by (rule held_pair_ahead_ok[OF lr[unfolded last_rise_def, THEN conjunct1] old])
          have mono: "java_messages state \<subseteq> java_messages (last_state state inner path)"
            using call call_messages_mono[of state action] by simp
          show ?thesis unfolding call
          proof (rule values_published_node_update[OF ok _ mono])
            fix other
            assume other: "other \<noteq> action_node inner"
            then have "java_node (java_complete state inner) other = java_node state other"
              by (intro java_complete_other_node) (simp_all add: java_call_other_node)
            then show "java_node (last_state state inner path) other = java_node state other"
              using other by (simp add: last_state_def java_node_with_recorded java_node_with_copies java_node_with_write)
          next
            have lr_all: "java_persisted_state (last_state state inner path) (action_node inner) = complete_target state inner"
              "java_started (last_state state inner path) (action_node inner)"
              using lr unfolding last_rise_def by simp_all
            have complete_started: "java_started (java_with_write
                                                      (java_complete state inner)
                                                      (action_node inner)
                                                      None
                                                      {}
                                                      False) (action_node inner)"
              using lr_all(2) by (simp add: last_state_def)
            have node_ok: "held_pair
                               (java_messages (java_with_write
                                                   (java_complete state inner)
                                                   (action_node inner)
                                                   None
                                                   {}
                                                   False))
                               (last_accepted_position (java_memory
                                  (java_with_write
                                       (java_complete state inner)
                                       (action_node inner)
                                       None
                                       {}
                                       False) (action_node inner)))
                               (last_accepted_value (java_memory
                                  (java_with_write
                                       (java_complete state inner)
                                       (action_node inner)
                                       None
                                       {}
                                       False) (action_node inner)))
                               (last_accepted_configuration (java_memory
                                  (java_with_write
                                       (java_complete state inner)
                                       (action_node inner)
                                       None
                                       {}
                                       False) (action_node inner)))
                           \<and> (\<forall>position value. claimed_state (java_memory
                                  (java_with_write
                                       (java_complete state inner)
                                       (action_node inner)
                                       None
                                       {}
                                       False) (action_node inner))
                                               =
                                                Some (position, value) \<longrightarrow>
                                claim_pair
                                    (java_messages (java_with_write
                                                        (java_complete state inner)
                                                        (action_node inner)
                                                        None
                                                        {}
                                                        False))
                                    position
                                    value)"
              using complete_ok complete_started unfolding values_published_def by blast
            have msg_eq: "java_messages (last_state state inner path)
                          = java_messages (java_with_write
                                               (java_complete state inner)
                                               (action_node inner)
                                               None
                                               {}
                                               False)"
              by (simp add: last_state_def)
            have mem_eq: "java_memory (last_state state inner path) (action_node inner)
                          = java_memory (java_with_write
                                             (java_complete state inner)
                                             (action_node inner)
                                             None
                                             {}
                                             False) (action_node inner)"
              by (simp add: last_state_def)
            have target_held': "held_pair
                                    (java_messages (last_state state inner path))
                                    (on_disk_position (complete_target state inner))
                                    (on_disk_value (complete_target state inner))
                                    (on_disk_accepted_configuration (complete_target state inner))"
              using held_pair_mono[OF target_held mono] .
            show "java_started (last_state state inner path) (action_node inner) \<Longrightarrow>
                  held_pair
                      (java_messages (last_state state inner path))
                      (last_accepted_position (java_memory (last_state state inner path) (action_node inner)))
                      (last_accepted_value (java_memory (last_state state inner path) (action_node inner)))
                      (last_accepted_configuration (java_memory (last_state state inner path) (action_node inner)))
                  \<and> held_pair
                        (java_messages (last_state state inner path))
                        (on_disk_position (java_persisted_state (last_state state inner path) (action_node inner)))
                        (on_disk_value (java_persisted_state (last_state state inner path) (action_node inner)))
                        (on_disk_accepted_configuration (java_persisted_state (last_state
                                                                                   state
                                                                                   inner
                                                                                   path) (action_node inner)))
                  \<and> (\<forall>position value. claimed_state (java_memory (last_state state inner path) (action_node inner)) = Some (position, value) \<longrightarrow>
                        claim_pair (java_messages (last_state state inner path)) position value)"
              using node_ok msg_eq mem_eq lr_all(1) target_held' by simp
          qed
        next
          case more: False
          have call: "java_call state action
                      = java_with_write
                            (java_with_copies
                                 state
                                 (action_node inner)
                                 ((java_copies state (action_node inner))(path \<mapsto> complete_target state inner)))
                            (action_node inner)
                            (Some (inner, complete_target state inner))
                            (java_remaining state (action_node inner) - {path})
                            False"
            unfolding Java_Writer_completeCommit using complete_commit_more[OF writer pending nf pa more] by simp
          have rise_ok: "stored_node state (action_node inner) \<longrightarrow> more_rise
                                                                     initial_configuration
                                                                     state
                                                                     inner
                                                                     path"
            using rise[OF Java_Writer_completeCommit inner_write inner_contract True more] .
          let ?stepped = "java_call state action"
          show ?thesis
          proof (rule values_published_node_update[OF ok, where node = "action_node inner"])
            fix other
            assume "other \<noteq> action_node inner"
            then show "java_node ?stepped other = java_node state other"
              unfolding call by (simp add: java_node_with_write java_node_with_copies)
          next
            show "java_messages state \<subseteq> java_messages ?stepped" unfolding call by simp
          next
            have old: "held_pair
                           (java_messages state)
                           (last_accepted_position (java_memory state (action_node inner)))
                           (last_accepted_value (java_memory state (action_node inner)))
                           (last_accepted_configuration (java_memory state (action_node inner)))
                       \<and> held_pair
                             (java_messages state)
                             (on_disk_position (java_persisted_state state (action_node inner)))
                             (on_disk_value (java_persisted_state state (action_node inner)))
                             (on_disk_accepted_configuration (java_persisted_state state (action_node inner)))
                       \<and> (\<forall>position value. claimed_state (java_memory state (action_node inner)) = Some (position, value) \<longrightarrow>
                             claim_pair (java_messages state) position value)"
              using ok started unfolding values_published_def by blast
            show "java_started ?stepped (action_node inner) \<Longrightarrow>
                  held_pair
                      (java_messages ?stepped)
                      (last_accepted_position (java_memory ?stepped (action_node inner)))
                      (last_accepted_value (java_memory ?stepped (action_node inner)))
                      (last_accepted_configuration (java_memory ?stepped (action_node inner)))
                  \<and> held_pair
                        (java_messages ?stepped)
                        (on_disk_position (java_persisted_state ?stepped (action_node inner)))
                        (on_disk_value (java_persisted_state ?stepped (action_node inner)))
                        (on_disk_accepted_configuration (java_persisted_state ?stepped (action_node inner)))
                  \<and> (\<forall>position value. claimed_state (java_memory ?stepped (action_node inner)) = Some (position, value) \<longrightarrow>
                        claim_pair (java_messages ?stepped) position value)"
            proof (cases "stored_node state (action_node inner)")
              case stored: True
              have ahead: "ahead_ok
                               initial_configuration
                               (java_messages state)
                               (java_persisted_state state (action_node inner))
                               (guarantee_state ((java_copies state (action_node inner))(path \<mapsto> complete_target state inner))
                                                (java_recorded state (action_node inner)))"
                using rise_ok stored unfolding more_rise_def by simp
              have held_new: "held_pair
                                  (java_messages state)
                                  (on_disk_position (guarantee_state ((java_copies state (action_node inner))(path \<mapsto> complete_target state inner))
                                                                      (java_recorded state (action_node inner))))
                                  (on_disk_value (guarantee_state ((java_copies state (action_node inner))(path \<mapsto> complete_target state inner))
                                                                   (java_recorded state (action_node inner))))
                                  (on_disk_accepted_configuration (guarantee_state ((java_copies state (action_node inner))(path \<mapsto> complete_target state inner))
                                                                                   (java_recorded state (action_node inner))))"
                by (rule held_pair_ahead_ok[OF ahead old[THEN conjunct2, THEN conjunct1]])
              show ?thesis using old held_new stored unfolding call by simp
            next
              case unstored: False
              show ?thesis using old unstored unfolding call by simp
            qed
          qed
        qed
      qed
    next
      case (Java_Writer_completeCommit_fails inner)
      show ?thesis using ok unfolding Java_Writer_completeCommit_fails java_call.simps Let_def by (simp split: if_splits)
    qed
  qed
qed

text \<open>
  The messages of a state only grow, and a call other than a call to \<open>handleClientValue\<close> that changes the state
  never sends a publish request.
\<close>

lemma call_no_publish_messages_plain:
  assumes not_publish: "\<And>leader new_term version new_value new_config previous_config.
    action = Java_CoordinationState_handleClientValue
                 leader
                 new_term
                 version
                 new_value
                 new_config
                 previous_config \<Longrightarrow>
    java_call state action = state"
  assumes plain: "\<not> write_step action"
  assumes sent: "Publish_Msg sender destination request value \<in> java_messages (java_call state action)"
  shows "Publish_Msg sender destination request value \<in> java_messages state"
  using sent plain
proof (cases action)
  case (Java_CoordinationState_handleClientValue leader new_term version new_value new_config previous_config)
  with not_publish have "java_call state action = state" by blast
  with sent show ?thesis by simp
qed (auto simp: java_put_def java_persist_def Let_def split: if_splits option.splits prod.splits)

lemma call_no_publish_messages:
  assumes not_publish: "\<And>leader new_term version new_value new_config previous_config.
    action = Java_CoordinationState_handleClientValue
                 leader
                 new_term
                 version
                 new_value
                 new_config
                 previous_config \<Longrightarrow>
    java_call state action = state"
  assumes contract: "java_call state action \<noteq> state \<longrightarrow> caller_contract
                                                          initial_configuration
                                                          state
                                                          action"
  assumes sent: "Publish_Msg sender destination request value \<in> java_messages (java_call state action)"
  shows "Publish_Msg sender destination request value \<in> java_messages state"
proof (cases "write_step action")
  case False
  show ?thesis by (rule call_no_publish_messages_plain[where action = action, OF not_publish False sent])
next
  case step: True
  show ?thesis
  proof (cases "java_call state action = state")
    case True
    with sent show ?thesis by simp
  next
    case changed: False
    with contract have contract_step: "caller_contract initial_configuration state action" by simp
    show ?thesis
      using step
    proof (cases rule: write_step_cases)
      case (Java_Writer_prepareCommit inner)
      from contract_step have inner_write: "write_action inner" using Java_Writer_prepareCommit by simp
      have plain_inner: "\<not> write_step inner" using inner_write by (cases inner) simp_all
      have not_publish_inner: "\<And>leader new_term version new_value new_config previous_config.
          inner
          = Java_CoordinationState_handleClientValue
                leader
                new_term
                version
                new_value
                new_config
                previous_config \<Longrightarrow>
          java_call state inner = state"
        using inner_write by (cases inner) simp_all
      have messages: "java_messages (java_call state action) = java_messages (java_call state inner)
                      \<or> java_messages (java_call state action) = java_messages state"
        using Java_Writer_prepareCommit by (auto simp: Let_def split: if_splits)
      then show ?thesis
      proof
        assume "java_messages (java_call state action) = java_messages (java_call state inner)"
        with sent have in_inner: "Publish_Msg sender destination request value \<in> java_messages (java_call state inner)"
          by simp
        show ?thesis
          by (rule call_no_publish_messages_plain[where action = inner, OF not_publish_inner plain_inner in_inner])
      next
        assume "java_messages (java_call state action) = java_messages state"
        with sent show ?thesis by simp
      qed
    next
      case (Java_Writer_completeCommit inner path)
      from contract_step have inner_write: "write_action inner" using Java_Writer_completeCommit by simp
      have plain_inner: "\<not> write_step inner" using inner_write by (cases inner) simp_all
      have not_publish_inner: "\<And>leader new_term version new_value new_config previous_config.
          inner
          = Java_CoordinationState_handleClientValue
                leader
                new_term
                version
                new_value
                new_config
                previous_config \<Longrightarrow>
          java_call state inner = state"
        using inner_write by (cases inner) simp_all
      have messages: "java_messages (java_call state action) = java_messages (java_call state inner)
                      \<or> java_messages (java_call state action) = java_messages state"
        using Java_Writer_completeCommit by (auto simp: Let_def split: if_splits)
      then show ?thesis
      proof
        assume "java_messages (java_call state action) = java_messages (java_call state inner)"
        with sent have in_inner: "Publish_Msg sender destination request value \<in> java_messages (java_call state inner)"
          by simp
        show ?thesis
          by (rule call_no_publish_messages_plain[where action = inner, OF not_publish_inner plain_inner in_inner])
      next
        assume "java_messages (java_call state action) = java_messages state"
        with sent show ?thesis by simp
      qed
    next
      case (Java_Writer_completeCommit_fails inner)
      with sent show ?thesis unfolding Java_Writer_completeCommit_fails java_call.simps Let_def by (simp split: if_splits)
    qed
  qed
qed

text \<open>
  A call to \<open>handleClientValue\<close> that changes the state sends publish requests for one request and value, and nothing
  else.
\<close>

lemma call_client_value_messages:
  assumes changed: "java_call state (Java_CoordinationState_handleClientValue
                                         leader
                                         new_term
                                         version
                                         new_value
                                         new_config
                                         previous_config)
    \<noteq> state"
  assumes message: "message \<in> java_messages (java_call state
    (Java_CoordinationState_handleClientValue
         leader
         new_term
         version
         new_value
         new_config
         previous_config))"
  shows "message \<in> java_messages state
         \<or> (\<exists>destination sender. message = Publish_Msg
                                               sender
                                               destination
                                               \<lparr>
                                                 publication_position        = \<lparr>
                                                   position_term    = new_term,
                                                   position_version = version
                                                 \<rparr>,
                                                 publication_owner           = leader,
                                                 publication_config          = new_config,
                                                 publication_previous_config = previous_config
                                               \<rparr>
                                               new_value)"
  using changed message by (auto simp: java_put_def Let_def split: if_splits)

end
