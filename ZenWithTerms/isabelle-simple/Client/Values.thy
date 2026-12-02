theory Values
  imports "../Java/Model"
begin

section \<open>Where the values of nodes come from\<close>

text \<open>
  The values that the model carries are opaque, and the protocol never inspects them. This theory shows that the
  value a node holds is never invented: the last accepted state of a node, in memory and on disk, is either the
  initial one, or it is the state of a publish request that was sent. The caller contract is what gives a node a
  value of a message it was sent, so no call makes a node accept a value that nobody published.
\<close>

definition published_pair :: "'v \<Rightarrow> 'v message set \<Rightarrow> position \<Rightarrow> 'v \<Rightarrow> bool" where
  "published_pair initial_value messages position value \<longleftrightarrow>
    (position_term position = 0 \<and> value = initial_value)
    \<or> (\<exists>destination request. Publish_Msg destination request value \<in> messages
                             \<and> publication_position request = position)"

definition values_published :: "'v \<Rightarrow> 'v java_state \<Rightarrow> bool" where
  "values_published initial_value state \<longleftrightarrow>
    (\<forall>node. java_started state node \<longrightarrow> published_pair
                                          initial_value
                                          (java_messages state)
                                          (last_accepted_position (java_memory state node))
                                          (last_accepted_value (java_memory state node))
                                      \<and> published_pair
                                            initial_value
                                            (java_messages state)
                                            (disk_position (java_disk state node))
                                            (disk_value (java_disk state node))
                                      \<and> (\<forall>position value. claimed_state (java_memory state node) = Some (position, value) \<longrightarrow>
                                            published_pair
                                                initial_value
                                                (java_messages state)
                                                position
                                                value))"

lemma published_pair_mono:
  assumes "published_pair initial_value messages position value"
  assumes "messages \<subseteq> more_messages"
  shows "published_pair initial_value more_messages position value"
  using assms unfolding published_pair_def by blast

lemma java_put_values:
  assumes ok: "values_published initial_value state"
  assumes new: "java_started state node \<Longrightarrow> published_pair
                                              initial_value
                                              (java_messages state \<union> new_messages)
                                              (last_accepted_position new_memory)
                                              (last_accepted_value new_memory)"
  assumes claims: "claimed_state new_memory = claimed_state (java_memory state node)"
  shows "values_published initial_value (java_put state node condition new_memory new_messages)"
proof (cases "java_started state node \<and> condition")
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
    from ok started_other have old: "published_pair
                                         initial_value
                                         (java_messages state)
                                         (last_accepted_position (java_memory state other))
                                         (last_accepted_value (java_memory state other))
                                     \<and> published_pair
                                           initial_value
                                           (java_messages state)
                                           (disk_position (java_disk state other))
                                           (disk_value (java_disk state other))
                                     \<and> (\<forall>position value. claimed_state (java_memory state other) = Some (position, value) \<longrightarrow>
                                           published_pair
                                               initial_value
                                               (java_messages state)
                                               position
                                               value)"
      unfolding values_published_def by blast
    have old_claims: "\<forall>position value. claimed_state (java_memory state other) = Some (position, value) \<longrightarrow>
        published_pair initial_value (java_messages state \<union> new_messages) position value"
      using old by (blast intro: published_pair_mono[OF _ mono])
    have disk_new: "published_pair
                        initial_value
                        (java_messages state \<union> new_messages)
                        (disk_position (disk_of new_memory))
                        (disk_value (disk_of new_memory))"
      using new started by (simp add: disk_of_def)
    show "published_pair
              initial_value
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
          \<and> published_pair
                initial_value
                (java_messages (java_put state node condition new_memory new_messages))
                (disk_position (java_disk (java_put state node condition new_memory new_messages) other))
                (disk_value (java_disk (java_put state node condition new_memory new_messages) other))
          \<and> (\<forall>position value. claimed_state (java_memory (java_put
                                                              state
                                                              node
                                                              condition
                                                              new_memory
                                                              new_messages) other)
                              =
                               Some (position, value) \<longrightarrow>
                published_pair
                    initial_value
                    (java_messages (java_put state node condition new_memory new_messages))
                    position
                    value)"
      using True old new started disk_new claims old_claims published_pair_mono[OF _ mono]
      by (cases "other = node") (auto simp: java_put_def)
  qed
qed

text \<open>
  Starting a node with a disk and an in-memory state whose pairs are published, and whose claim is, keeps the
  values published.
\<close>

lemma values_published_set:
  assumes ok: "values_published initial_value state"
    and memory: "published_pair
                     initial_value
                     (java_messages state)
                     (last_accepted_position memory)
                     (last_accepted_value memory)"
    and disk: "published_pair
                   initial_value
                   (java_messages state)
                   (disk_position disk)
                   (disk_value disk)"
    and claims: "\<forall>position value. claimed_state memory = Some (position, value) \<longrightarrow>
      published_pair initial_value (java_messages state) position value"
  shows "values_published initial_value (java_set state node disk memory)"
  unfolding values_published_def
proof (intro allI impI)
  fix other
  assume started: "java_started (java_set state node disk memory) other"
  show "published_pair
            initial_value
            (java_messages (java_set state node disk memory))
            (last_accepted_position (java_memory (java_set state node disk memory) other))
            (last_accepted_value (java_memory (java_set state node disk memory) other))
        \<and> published_pair
              initial_value
              (java_messages (java_set state node disk memory))
              (disk_position (java_disk (java_set state node disk memory) other))
              (disk_value (java_disk (java_set state node disk memory) other))
        \<and> (\<forall>position value. claimed_state (java_memory (java_set state node disk memory) other) = Some (position, value) \<longrightarrow>
              published_pair
                  initial_value
                  (java_messages (java_set state node disk memory))
                  position
                  value)"
  proof (cases "other = node")
    case True
    then show ?thesis using memory disk claims by simp
  next
    case False
    with started have "java_started state other" by simp
    then show ?thesis using ok False unfolding values_published_def by simp
  qed
qed

lemma queue_accepted[simp]:
  "last_accepted_position (queue_term node_memory_state) = last_accepted_position node_memory_state"
  "last_accepted_value (queue_term node_memory_state) = last_accepted_value node_memory_state"
  "last_accepted_position (queue_state node_memory_state) = last_accepted_position node_memory_state"
  "last_accepted_value (queue_state node_memory_state) = last_accepted_value node_memory_state"
  by (simp_all add: queue_term_def queue_state_def)

lemma values_published_initial: "values_published initial_value java_initial"
  by (simp add: values_published_def java_started_def java_initial_def)

lemma values_published_call:
  assumes ok: "values_published initial_value state"
  assumes contract: "java_call state action \<noteq> state \<longrightarrow> caller_contract
                                                          initial_configuration
                                                          initial_value
                                                          state
                                                          action"
  shows "values_published initial_value (java_call state action)"
proof (cases "java_call state action = state")
  case True
  with ok show ?thesis by simp
next
  case False
  with contract have contract: "caller_contract initial_configuration initial_value state action" by simp
  have old: "\<And>node. java_started state node \<Longrightarrow> published_pair
                                                  initial_value
                                                  (java_messages state)
                                                  (last_accepted_position (java_memory state node))
                                                  (last_accepted_value (java_memory state node))
                                              \<and> published_pair
                                                    initial_value
                                                    (java_messages state)
                                                    (disk_position (java_disk state node))
                                                    (disk_value (java_disk state node))"
    using ok unfolding values_published_def by blast
  show ?thesis
  proof (cases action)
    case (Java_Set_Initial_State node initial_position new_value initial_accepted_config initial_committed_config)
    then have "position_term initial_position = 0" "new_value = initial_value"
      using contract by (auto simp: Let_def)
    then show ?thesis unfolding Java_Set_Initial_State java_call.simps Let_def
      by (intro java_put_values[OF ok]; (simp add: published_pair_def | simp))
  next
    case (Java_Handle_Start_Join voter candidate new_term)
    show ?thesis unfolding Java_Handle_Start_Join java_call.simps Let_def
      by (rule java_put_values[OF ok]; ((simp, rule published_pair_mono[OF old[THEN conjunct1]], blast+) | simp))
  next
    case (Java_Handle_Join voter voter_role candidate join_term voter_position)
    show ?thesis unfolding Java_Handle_Join java_call.simps Let_def
      by (rule java_put_values[OF ok]; ((simp, rule published_pair_mono[OF old[THEN conjunct1]], blast+) | simp))
  next
    case (Java_Handle_Client_Value leader new_term version new_value new_config previous_config)
    show ?thesis unfolding Java_Handle_Client_Value java_call.simps Let_def
      by (rule java_put_values[OF ok]; ((simp, rule published_pair_mono[OF old[THEN conjunct1]], blast+) | simp))
  next
    case (Java_Handle_Publish_Request node request new_value)
    with contract have message: "Publish_Msg node request new_value \<in> java_messages state" by simp
    show ?thesis unfolding Java_Handle_Publish_Request java_call.simps Let_def
      by (rule java_put_values[OF ok]; ((simp add: published_pair_def, blast intro: message) | simp))
  next
    case (Java_Handle_Publish_Response voter voter_role leader position)
    show ?thesis unfolding Java_Handle_Publish_Response java_call.simps Let_def
      by (rule java_put_values[OF ok]; ((simp split del: if_split, rule published_pair_mono[OF old[THEN conjunct1]], (rule Un_upper1 | assumption)+) | simp))
  next
    case (Java_Handle_Commit node leader position)
    show ?thesis unfolding Java_Handle_Commit java_call.simps Let_def
      by (rule java_put_values[OF ok]; ((simp, rule published_pair_mono[OF old[THEN conjunct1]], blast+) | simp))
  next
    case (Java_Restart node new_role new_value new_version)
    with contract have new_value: "new_value = initial_value" by simp
    show ?thesis
    proof (cases "java_decommissioned state node")
      case True
      then show ?thesis using ok by (simp add: Java_Restart)
    next
      case alive: False
      let ?old_disk = "if java_started state node then java_disk state node else first_disk initial_value new_version"
      have old_pair: "published_pair
                          initial_value
                          (java_messages state)
                          (disk_position ?old_disk)
                          (disk_value ?old_disk)"
        using old by (cases "java_started state node") (auto simp: first_disk_def published_pair_def)
      have empty_pair: "published_pair
                            initial_value
                            (java_messages state)
                            (disk_position (empty_disk initial_value))
                            (disk_value (empty_disk initial_value))"
        by (simp add: empty_disk_def published_pair_def)
      let ?new_disk = "if disk_term ?old_disk = 0 \<and> new_role = Coordinating_Only then empty_disk initial_value else ?old_disk"
      let ?memory_disk = "if new_role = Coordinating_Only then empty_disk initial_value else ?new_disk"
      have new_pair: "published_pair
                          initial_value
                          (java_messages state)
                          (disk_position ?new_disk)
                          (disk_value ?new_disk)"
        by (cases "disk_term ?old_disk = 0 \<and> new_role = Coordinating_Only") (use old_pair empty_pair in simp_all)
      have memory_pair: "published_pair
                             initial_value
                             (java_messages state)
                             (disk_position ?memory_disk)
                             (disk_value ?memory_disk)"
        by (cases "new_role = Coordinating_Only") (use new_pair empty_pair in simp_all)
      have eq: "java_call state action
            = java_set state node ?new_disk ((memory_of_disk new_role ?memory_disk)\<lparr>startup_disk := ?new_disk\<rparr>)"
        using alive new_value by (simp add: Java_Restart Let_def)
      show ?thesis unfolding eq
        by (rule values_published_set[OF ok _ new_pair])
           (use memory_pair in \<open>simp_all add: memory_of_disk_def\<close>)
    qed
  next
    case (Java_Decommission node)
    show ?thesis unfolding Java_Decommission java_call.simps
      using ok by (auto simp: values_published_def java_started_def java_memory_def java_disk_def split: if_splits)
  next
    case (Java_Claim_Persist node)
    show ?thesis
    proof (cases "java_started state node
                  \<and> node_role (java_memory state node) = Data_Only
                  \<and> claimed_term (java_memory state node) = None
                  \<and> claimed_state (java_memory state node) = None
                  \<and> (term_queued (java_memory state node) \<or> state_queued (java_memory state node))")
      case False
      have "java_call state action = state"
        unfolding Java_Claim_Persist java_call.simps Let_def java_put_def by (rule if_not_P[OF False])
      then show ?thesis using ok by simp
    next
      case True
      then have started: "java_started state node" and data: "node_role (java_memory state node) = Data_Only" by simp_all
      from old[OF started] have memory_pair: "published_pair
                                                  initial_value
                                                  (java_messages state)
                                                  (last_accepted_position (java_memory state node))
                                                  (last_accepted_value (java_memory state node))"
        and disk_pair: "published_pair
                            initial_value
                            (java_messages state)
                            (disk_position (java_disk state node))
                            (disk_value (java_disk state node))"
        by blast+
      have eq: "java_call state action = java_set
                                             state
                                             node
                                             (java_disk state node)
                                             ((java_memory state node)\<lparr>
                                               term_queued   := False,
                                               state_queued  := False,
                                               claimed_term  := (if term_queued (java_memory state node) then Some (current_term (java_memory state node)) else None),
                                               claimed_state := (if state_queued (java_memory state node)
                                                                 then Some (last_accepted_position (java_memory state node), last_accepted_value (java_memory state node))
                                                                 else None)
                                             \<rparr>)"
        using True data unfolding Java_Claim_Persist java_call.simps Let_def java_put_def by simp
      show ?thesis unfolding eq
        by (rule values_published_set[OF ok _ disk_pair]) (use memory_pair in simp_all)
    qed
  next
    case (Java_Persist_Term node)
    show ?thesis
    proof (cases "java_started state node
                  \<and> node_role (java_memory state node) = Data_Only
                  \<and> claimed_term (java_memory state node) \<noteq> None")
      case False
      have "java_call state action = state"
        unfolding Java_Persist_Term java_call.simps Let_def java_persist_def by (rule if_not_P[OF False])
      then show ?thesis using ok by simp
    next
      case True
      then have started: "java_started state node" by simp
      from ok started have pairs: "published_pair
                                       initial_value
                                       (java_messages state)
                                       (last_accepted_position (java_memory state node))
                                       (last_accepted_value (java_memory state node))"
        "published_pair
             initial_value
             (java_messages state)
             (disk_position (java_disk state node))
             (disk_value (java_disk state node))"
        "\<forall>position value. claimed_state (java_memory state node) = Some (position, value) \<longrightarrow>
            published_pair initial_value (java_messages state) position value"
        unfolding values_published_def by blast+
      have eq: "java_call state action = java_set
                                             state
                                             node
                                             ((java_disk state node)\<lparr>disk_term := the (claimed_term (java_memory state node))\<rparr>)
                                             ((java_memory state node)\<lparr>claimed_term := None\<rparr>)"
        using True unfolding Java_Persist_Term java_call.simps Let_def java_persist_def by simp
      show ?thesis unfolding eq
        by (rule values_published_set[OF ok _ _ _]) (use pairs in simp_all)
    qed
  next
    case (Java_Persist_State node)
    show ?thesis
    proof (cases "java_started state node
                  \<and> node_role (java_memory state node) = Data_Only
                  \<and> claimed_term (java_memory state node) = None
                  \<and> claimed_state (java_memory state node) \<noteq> None")
      case False
      have "java_call state action = state"
        unfolding Java_Persist_State java_call.simps Let_def java_persist_def by (rule if_not_P[OF False])
      then show ?thesis using ok by simp
    next
      case True
      then have started: "java_started state node" by simp
      from True obtain claimed_position claimed_value where claimed: "claimed_state (java_memory state node) = Some (claimed_position, claimed_value)"
        by auto
      from ok started have pairs: "published_pair
                                       initial_value
                                       (java_messages state)
                                       (last_accepted_position (java_memory state node))
                                       (last_accepted_value (java_memory state node))"
        "\<forall>position value. claimed_state (java_memory state node) = Some (position, value) \<longrightarrow>
            published_pair initial_value (java_messages state) position value"
        unfolding values_published_def by blast+
      have eq: "java_call state action = java_set
                                             state
                                             node
                                             ((java_disk state node)\<lparr>
                                               disk_position                := claimed_position,
                                               disk_value                   := claimed_value,
                                               disk_accepted_configuration  := stale_config,
                                               disk_committed_configuration := stale_config
                                             \<rparr>)
                                             ((java_memory state node)\<lparr>claimed_state := None\<rparr>)"
        using True claimed unfolding Java_Persist_State java_call.simps Let_def java_persist_def by simp
      show ?thesis unfolding eq
        by (rule values_published_set[OF ok]) (use pairs claimed in simp_all)
    qed
  qed
qed

lemma values_published_reachable:
  assumes "java_reachable initial_configuration initial_value state"
  shows "values_published initial_value state"
  using assms by induction (simp_all add: values_published_initial values_published_call)

text \<open>
  The messages of a state only grow, and a call other than a call to \<open>handleClientValue\<close> that changes the state
  never sends a publish request.
\<close>

lemma call_messages_mono: "java_messages state \<subseteq> java_messages (java_call state action)"
  by (cases action) (auto simp: java_put_def java_persist_def Let_def split: if_splits)

lemma call_no_publish_messages:
  assumes not_publish: "\<And>leader new_term version new_value new_config previous_config.
    action = Java_Handle_Client_Value leader new_term version new_value new_config previous_config \<Longrightarrow>
    java_call state action = state"
  assumes sent: "Publish_Msg destination request value \<in> java_messages (java_call state action)"
  shows "Publish_Msg destination request value \<in> java_messages state"
  using sent
proof (cases action)
  case (Java_Handle_Client_Value leader new_term version new_value new_config previous_config)
  with not_publish have "java_call state action = state" by blast
  with sent show ?thesis by simp
qed (auto simp: java_put_def java_persist_def Let_def split: if_splits)

text \<open>
  A call to \<open>handleClientValue\<close> that changes the state sends publish requests for one request and value, and nothing
  else.
\<close>

lemma call_client_value_messages:
  assumes changed: "java_call state (Java_Handle_Client_Value
                                         leader
                                         new_term
                                         version
                                         new_value
                                         new_config
                                         previous_config)
    \<noteq> state"
  assumes message: "message \<in> java_messages (java_call state
    (Java_Handle_Client_Value leader new_term version new_value new_config previous_config))"
  shows "message \<in> java_messages state
         \<or> (\<exists>destination. message = Publish_Msg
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
