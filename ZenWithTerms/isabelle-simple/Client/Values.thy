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

text \<open>
  A node that is not master-eligible replaces its state on disk by one that has the initial value at its old position,
  with the stale marker in place of the configurations (\<open>java_replace_persisted\<close>). Nobody reads the value of a state
  that has the stale marker as its last accepted configuration, because it cannot win an election, and it can only
  stop having it by accepting a publication, whose value is published. So the invariant only constrains the states
  that do not have the stale marker.
\<close>

definition published_unless_stale ::
  "'v \<Rightarrow> 'v message set \<Rightarrow> position \<Rightarrow> 'v \<Rightarrow> config \<Rightarrow> bool" where
  "published_unless_stale initial_value messages position value configuration \<longleftrightarrow>
    published_pair initial_value messages position value \<or> configuration = stale_config"

definition values_published :: "'v \<Rightarrow> 'v java_state \<Rightarrow> bool" where
  "values_published initial_value state \<longleftrightarrow>
    (\<forall>node. published_unless_stale
                initial_value
                (java_messages state)
                (last_accepted_position (java_memory state node))
                (last_accepted_value (java_memory state node))
                (last_accepted_configuration (java_memory state node))
            \<and> published_unless_stale
                  initial_value
                  (java_messages state)
                  (disk_position (java_disk state node))
                  (disk_value (java_disk state node))
                  (disk_accepted_configuration (java_disk state node)))"

lemma published_pair_mono:
  assumes "published_pair initial_value messages position value"
  assumes "messages \<subseteq> more_messages"
  shows "published_pair initial_value more_messages position value"
  using assms unfolding published_pair_def by blast

lemma published_unless_stale_mono:
  assumes "published_unless_stale initial_value messages position value configuration"
  assumes "messages \<subseteq> more_messages"
  shows "published_unless_stale initial_value more_messages position value configuration"
  using assms unfolding published_unless_stale_def by (blast intro: published_pair_mono)

lemma java_put_values:
  assumes ok: "values_published initial_value state"
  assumes new: "published_unless_stale
                    initial_value
                    (java_messages state \<union> new_messages)
                    (last_accepted_position new_memory)
                    (last_accepted_value new_memory)
                    (last_accepted_configuration new_memory)"
  shows "values_published initial_value (java_put state node condition new_memory new_messages)"
proof (cases condition)
  case False
  then show ?thesis using ok by (simp add: java_put_def)
next
  case True
  have mono: "java_messages state \<subseteq> java_messages state \<union> new_messages" by blast
  show ?thesis unfolding values_published_def
  proof
    fix other
    have old_memory: "published_unless_stale
                          initial_value
                          (java_messages state \<union> new_messages)
                          (last_accepted_position (java_memory state other))
                          (last_accepted_value (java_memory state other))
                          (last_accepted_configuration (java_memory state other))"
      using ok unfolding values_published_def by (blast intro: published_unless_stale_mono[OF _ mono])
    have old_disk: "published_unless_stale
                        initial_value
                        (java_messages state \<union> new_messages)
                        (disk_position (java_disk state other))
                        (disk_value (java_disk state other))
                        (disk_accepted_configuration (java_disk state other))"
      using ok unfolding values_published_def by (blast intro: published_unless_stale_mono[OF _ mono])
    have new_disk: "published_unless_stale
                        initial_value
                        (java_messages state \<union> new_messages)
                        (disk_position (disk_of new_memory))
                        (disk_value (disk_of new_memory))
                        (disk_accepted_configuration (disk_of new_memory))"
      using new by (simp add: disk_of_def)
    show "published_unless_stale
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
              (last_accepted_configuration (java_memory (java_put
                                                             state
                                                             node
                                                             condition
                                                             new_memory
                                                             new_messages) other))
          \<and> published_unless_stale
                initial_value
                (java_messages (java_put state node condition new_memory new_messages))
                (disk_position (java_disk (java_put state node condition new_memory new_messages) other))
                (disk_value (java_disk (java_put state node condition new_memory new_messages) other))
                (disk_accepted_configuration (java_disk (java_put
                                                             state
                                                             node
                                                             condition
                                                             new_memory
                                                             new_messages) other))"
      using True old_memory old_disk new new_disk
      by (cases "other = node") (simp_all add: java_put_def)
  qed
qed

lemma values_published_replace:
  assumes ok: "values_published initial_value state"
  assumes new: "published_unless_stale
                    initial_value
                    (java_messages state)
                    (last_accepted_position new_memory)
                    (last_accepted_value new_memory)
                    (last_accepted_configuration new_memory)"
  shows "values_published
             initial_value
             (java_replace_persisted state node new_value startup_term startup_position new_memory)"
  using ok new
  unfolding values_published_def java_replace_persisted_def published_unless_stale_def
  by (auto split: if_splits)

lemma values_published_initial: "values_published initial_value (java_initial initial_value versions)"
  by (simp add: values_published_def published_unless_stale_def published_pair_def java_initial_def)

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
  have old_memory: "\<And>node. published_unless_stale
                               initial_value
                               (java_messages state)
                               (last_accepted_position (java_memory state node))
                               (last_accepted_value (java_memory state node))
                               (last_accepted_configuration (java_memory state node))"
    and old_disk: "\<And>node. published_unless_stale
                              initial_value
                              (java_messages state)
                              (disk_position (java_disk state node))
                              (disk_value (java_disk state node))
                              (disk_accepted_configuration (java_disk state node))"
    using ok unfolding values_published_def by blast+
  have unchanged: "\<And>node new_messages. published_unless_stale
                                           initial_value
                                           (java_messages state \<union> new_messages)
                                           (last_accepted_position (java_memory state node))
                                           (last_accepted_value (java_memory state node))
                                           (last_accepted_configuration (java_memory state node))"
    using old_memory by (blast intro: published_unless_stale_mono)
  show ?thesis
  proof (cases action)
    case (Java_Set_Initial_State node initial_position new_value initial_accepted_config initial_committed_config)
    then have "position_term initial_position = 0" "new_value = initial_value"
      using contract by (auto simp: Let_def)
    then show ?thesis unfolding Java_Set_Initial_State java_call.simps Let_def
      by (intro java_put_values[OF ok]) (simp add: published_unless_stale_def published_pair_def)
  next
    case (Java_Handle_Start_Join voter candidate new_term)
    show ?thesis unfolding Java_Handle_Start_Join java_call.simps Let_def
      by (rule java_put_values[OF ok]) (simp, rule published_unless_stale_mono[OF old_memory], blast)
  next
    case (Java_Handle_Join voter voter_role candidate join_term voter_position)
    show ?thesis unfolding Java_Handle_Join java_call.simps Let_def
      by (rule java_put_values[OF ok]) (simp, rule published_unless_stale_mono[OF old_memory], blast)
  next
    case (Java_Handle_Client_Value leader new_term version new_value new_config previous_config)
    show ?thesis unfolding Java_Handle_Client_Value java_call.simps Let_def
      by (rule java_put_values[OF ok]) (simp, rule published_unless_stale_mono[OF old_memory], blast)
  next
    case (Java_Handle_Publish_Request node request new_value)
    with contract have message: "Publish_Msg node request new_value \<in> java_messages state" by simp
    show ?thesis unfolding Java_Handle_Publish_Request java_call.simps Let_def
      by (rule java_put_values[OF ok]) (simp add: published_unless_stale_def published_pair_def, blast intro: message)
  next
    case (Java_Handle_Publish_Response voter voter_role leader position)
    show ?thesis unfolding Java_Handle_Publish_Response java_call.simps Let_def
      by (rule java_put_values[OF ok]) (simp split del: if_split, rule published_unless_stale_mono[OF old_memory], rule Un_upper1)
  next
    case (Java_Handle_Commit node leader position new_value)
    let ?node_memory = "java_memory state node"
    let ?committed = "?node_memory\<lparr>last_committed_configuration := last_accepted_configuration ?node_memory\<rparr>"
    have put: "\<And>condition. values_published initial_value (java_put state node condition ?committed {})"
      by (rule java_put_values[OF ok]) (simp, rule published_unless_stale_mono[OF old_memory], blast)
    have replace: "\<And>startup_term startup_position. values_published
        initial_value
        (java_replace_persisted state node new_value startup_term startup_position ?committed)"
      by (rule values_published_replace[OF ok]) (simp add: old_memory)
    show ?thesis unfolding Java_Handle_Commit java_call.simps Let_def
      using put replace by (cases "startup_persisted ?node_memory") (auto split: prod.splits)
  next
    case (Java_Restart node new_role new_value)
    show ?thesis unfolding Java_Restart java_call.simps Let_def
      using ok unfolding values_published_def by (auto simp: memory_of_disk_def)
  qed
qed

lemma values_published_reachable:
  assumes "java_reachable initial_configuration initial_value versions state"
  shows "values_published initial_value state"
  using assms by induction (simp_all add: values_published_initial values_published_call)

text \<open>
  The messages of a state only grow, and a call other than a call to \<open>handleClientValue\<close> that changes the state
  never sends a publish request.
\<close>

lemma call_messages_mono: "java_messages state \<subseteq> java_messages (java_call state action)"
  by (cases action) (auto simp: java_put_def java_replace_persisted_def Let_def split: if_splits option.splits prod.splits)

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
qed (auto simp: java_put_def java_replace_persisted_def Let_def split: if_splits option.splits prod.splits)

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
  using changed message by (auto simp: java_put_def java_replace_persisted_def Let_def split: if_splits option.splits prod.splits)

end
