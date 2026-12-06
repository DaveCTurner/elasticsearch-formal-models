theory Caller_Contract
  imports Model
begin

section \<open>Caller contract\<close>

text \<open>
  The class does not enforce everything that it relies on. The caller must
  ensure the following whenever a call changes the state. A call that changes nothing is always
  permitted, whether the class rejects it or not.

  \<^item> Configurations are made of node IDs (the stale marker excepted, and only the
    configurations that the caller supplies must be free of it). A node can change its roles across
    restarts (\<open>Java_GatewayMetaState_start\<close>), so any ID may be master-eligible after
    some restart and there is no separate set of eligible IDs.
  \<^item> The \<open>Coordinator\<close> asserts that only a master-eligible node runs \<open>setInitialState\<close>,
    \<open>handleJoin\<close>, \<open>handleClientValue\<close> and \<open>handlePublishResponse\<close>. A node of any role runs
    \<open>handleStartJoin\<close>, \<open>handlePublishRequest\<close> and \<open>handleCommit\<close>. The worker of an
    \<open>AsyncPersistedState\<close> only exists on a data node that is not master-eligible.
  \<^item> Bootstrap data is shared: the initial state has term zero, the same value and
    configuration at every node, and is set on a node that has not otherwise
    been used (the assertions of \<open>setInitialState\<close>). The configurations in
    published states contain no stale marker, and a leader's published state
    has the leader's last committed configuration (an assertion of
    \<open>handleClientValue\<close>).
  \<^item> Inputs are authentic: a join, publish request, publish response or commit is
    only supplied if the corresponding message was returned by an earlier call (it is in the
    messages). A join names the receiver's persistent node ID. A publish request, publish response
    or commit must be addressed to the receiver's current ephemeral ID.
  \<^item> A commit that reaches a leader late, for a version other than its last
    published one, is only supplied if it would change nothing, because the leader's
    last committed configuration already equals its last accepted configuration.
    Without this, \<open>handleCommit\<close> would make a configuration committed that no
    transition of the abstract model commits. \<open>Coordinator\<close> guarantees it, so it is not an
    assumption about the caller:
    \<^item> The leader's own commit is sent once, to the leader itself, so a commit does not reach the leader again after
      the publication that it belongs to.
    \<^item> A leader starts a publication only when it has none in progress
      (\<^url>\<open>https://github.com/elastic/elasticsearch/blob/be75010224a4bb68f3ef58f00851d4901fd6db0d/server/src/main/java/org/elasticsearch/cluster/coordination/Coordinator.java#L1688\<close>).
    \<^item> A publication that has committed does not end until the leader's own target has acknowledged. A cancelled
      publication completes at once, but \<open>onCompletion\<close> then waits for \<open>localNodeAckEvent\<close>, and the
      publication stays in progress until it resolves
      (\<^url>\<open>https://github.com/elastic/elasticsearch/blob/be75010224a4bb68f3ef58f00851d4901fd6db0d/server/src/main/java/org/elasticsearch/cluster/coordination/Publication.java#L100\<close>,
      \<^url>\<open>https://github.com/elastic/elasticsearch/blob/be75010224a4bb68f3ef58f00851d4901fd6db0d/server/src/main/java/org/elasticsearch/cluster/coordination/Coordinator.java#L2103\<close>).
      The target acknowledges only after the leader's \<open>handleCommit\<close> has returned, or after it has failed, in
      which case no commit is applied and the leader becomes a candidate.
    \<^item> A publication that ends before it commits sends no commit at all.
    \<^item> A leader that becomes a candidate cannot lead again in the same term, because it becomes the leader only when
      \<open>electionWon\<close> changes from false to true
      (\<^url>\<open>https://github.com/elastic/elasticsearch/blob/be75010224a4bb68f3ef58f00851d4901fd6db0d/server/src/main/java/org/elasticsearch/cluster/coordination/Coordinator.java#L920\<close>),
      and only \<open>handleStartJoin\<close> clears it, which moves to a new term. A commit of an earlier term is rejected.

  So the leader has applied its commit for a publication before it starts the next, and the clause only
  excludes the redelivery of a commit, which the model allows and Java never makes.
\<close>

fun action_contract ::
  "config \<Rightarrow> java_state \<Rightarrow> java_action \<Rightarrow> bool" where
  "action_contract
       initial_configuration
       state
       (Java_CoordinationState_setInitialState
            node
            initial_position
            new_value
            initial_accepted_config
            initial_committed_config)
   =
    (let node_memory_state = java_memory state node
     in node_role node_memory_state = Master_Eligible
        \<and> initial_position = last_accepted_position node_memory_state
        \<and> position_term initial_position = 0
        \<and> initial_accepted_config = initial_configuration
        \<and> initial_committed_config = initial_configuration
        \<and> new_value = initial_value
        \<and> last_committed_configuration node_memory_state = {}
        \<and> last_published_version node_memory_state = 0
        \<and> last_published_configuration node_memory_state = {}
        \<and> \<not> election_won node_memory_state
        \<and> join_votes node_memory_state = {}
        \<and> publish_votes node_memory_state = {})"
| "action_contract
       initial_configuration
       state
       (Java_CoordinationState_handleStartJoin voter candidate new_term)
   =
    True"
| "action_contract
       initial_configuration
       state
       (Java_CoordinationState_handleJoin voter voter_role candidate join_term voter_position)
   =
    (node_role (java_memory state candidate) = Master_Eligible
     \<and> Join_Msg voter voter_role candidate join_term voter_position \<in> java_messages state)"
| "action_contract
       initial_configuration
       state
       (Java_CoordinationState_handleClientValue
            leader
            new_term
            version
            new_value
            new_config
            previous_config)
   =
    (node_role (java_memory state leader) = Master_Eligible
     \<and> new_config \<subseteq> range ConfigNode
     \<and> previous_config = last_committed_configuration (java_memory state leader))"
| "action_contract
       initial_configuration
       state
       (Java_CoordinationState_handlePublishRequest node request new_value)
   =
    ((\<exists>sender. Publish_Msg sender (address_of state node) request new_value \<in> java_messages state)
     \<and> publication_config request \<subseteq> range ConfigNode
     \<and> publication_previous_config request \<subseteq> range ConfigNode)"
| "action_contract
       initial_configuration
       state
       (Java_CoordinationState_handlePublishResponse voter voter_role leader position)
   =
    (node_role (java_memory state leader) = Master_Eligible
     \<and> Response_Msg voter voter_role (address_of state leader) position \<in> java_messages state)"
| "action_contract
       initial_configuration
       state
       (Java_CoordinationState_handleCommit node leader position)
   =
    (let node_memory_state = java_memory state node
     in Commit_Msg leader (address_of state node) position \<in> java_messages state
        \<and> (election_won node_memory_state
           \<and> position_version position \<noteq> last_published_version node_memory_state \<longrightarrow>
            last_committed_configuration node_memory_state = last_accepted_configuration node_memory_state))"
| "action_contract
       initial_configuration
       state
       (Java_GatewayMetaState_start node new_role paths disk)
   =
    (start_target initial_configuration state node disk \<and> paths \<noteq> {})"
| "action_contract initial_configuration state (Java_Writer_prepareCommit action) = True"
| "action_contract initial_configuration state (Java_Writer_completeCommit action path) = True"
| "action_contract initial_configuration state (Java_Writer_completeCommit_fails action) = True"
| "action_contract initial_configuration state (Java_Decommission node) = True"
| "action_contract initial_configuration state (Java_AsyncPersistedState_doRun_claim node) = True"
| "action_contract initial_configuration state (Java_AsyncPersistedState_doRun_setCurrentTerm node) = True"
| "action_contract
       initial_configuration
       state
       (Java_AsyncPersistedState_doRun_setLastAcceptedState node)
   =
    True"

text \<open>
  The steps of a write (see \<open>java_call\<close>). A call that writes the data paths of the node (a call of a master-eligible
  node that writes its persisted state, the first commit of a coordinating-only node, which replaces its disk, the
  writes of the worker of a data node that change its disk, and the start of a node that is not coordinating-only) is made
  through the steps: the call that a node is writing must respect \<open>action_contract\<close>, and be a call that writes. A node
  does nothing else while it is writing, apart from failing (\<open>Java_Writer_completeCommit_fails\<close>) and restarting
  (\<open>Java_GatewayMetaState_start\<close>), which may happen in any state and has the contract \<open>restart_contract\<close>, except that
  the node goes on with its other calls while its worker writes, which does not hold the mutex. The node's calls that do not
  write go on after the writer has failed. A node whose start is writing, or has failed, is starting up (\<open>Starting\<close>),
  which is not running: none of its calls does anything (\<open>java_put\<close>, \<open>java_persist\<close>), so the contract has nothing to
  say about them. The calls that write are only made through the steps, and the start of a node that cannot
  write, a coordinating-only node or one that has never started, is made in one step.

  The first step of a start, and a start in one step, must respect \<open>restart_contract\<close>, which is a condition on the paths
  that the operator gives (at least one data path, including one of the recorded paths of the node, \<open>restart_paths_ok\<close>) and on
  what was read from them. It is not a condition of the later steps, because those steps can
  overwrite the recorded paths; they respect \<open>action_contract\<close>, which says only that the disk that
  was read is one that a restart can read (\<open>start_target\<close>) and that the node has a data path. This holds of every state that a caller reaches after the first step: the
  node does not acknowledge anything while its start is writing, and a message that is sent only adds to the messages.
  The first step's contract implies that of the later ones (\<open>start_target_of_restart_contract\<close>, \<open>restart_contract_paths\<close>), in every
  state that has \<open>copies_ok\<close> and \<open>recorded_ok\<close>.
\<close>

fun caller_contract ::
  "config \<Rightarrow> java_state \<Rightarrow> java_action \<Rightarrow> bool" where
  "caller_contract initial_configuration state (Java_Writer_prepareCommit action) =
    (write_action action
     \<and> (case action of
          Java_GatewayMetaState_start node new_role paths disk \<Rightarrow>
            restart_contract state node paths disk
        | _ \<Rightarrow>
            (node_role (java_memory (java_call state action) (action_node action)) = Master_Eligible
             \<or> java_disk (java_call state action) (action_node action) \<noteq> java_disk state (action_node action))
          \<and> java_pending state (action_node action) = None
          \<and> action_contract initial_configuration state action))"
| "caller_contract initial_configuration state (Java_Writer_completeCommit action path) =
    (java_pending state (action_node action) = Some action
     \<and> \<not> java_failed state (action_node action)
     \<and> write_action action
     \<and> action_contract initial_configuration state action)"
| "caller_contract initial_configuration state (Java_Writer_completeCommit_fails action) =
    (java_pending state (action_node action) = Some action
     \<and> \<not> java_failed state (action_node action)
     \<and> write_action action)"
| "caller_contract
       initial_configuration
       state
       (Java_GatewayMetaState_start node new_role paths disk)
   =
    (restart_contract state node paths disk
     \<and> (new_role = Coordinating_Only \<or> \<not> java_started state node))"
| "caller_contract initial_configuration state action =
    (action_contract initial_configuration state action
     \<and> (java_pending state (action_node action) = None
        \<or> java_failed state (action_node action)
        \<or> (\<exists>pending. java_pending state (action_node action) = Some pending \<and> worker_action pending))
     \<and> \<not> (write_action action
          \<and> (node_role (java_memory (java_call state action) (action_node action)) = Master_Eligible
             \<or> java_disk (java_call state action) (action_node action) \<noteq> java_disk state (action_node action))))"

lemma caller_contract_action:
  assumes "\<not> write_step action" "caller_contract initial_configuration state action"
  assumes copies: "copies_ok initial_configuration state"
  assumes recorded: "recorded_ok state"
  shows "action_contract initial_configuration state action"
  using assms
proof (cases action)
  case (Java_GatewayMetaState_start node new_role paths disk)
  then have rc: "restart_contract state node paths disk" using assms by (simp del: java_call.simps)
  show ?thesis
    using start_target_of_restart_contract[OF rc copies recorded] restart_contract_paths[OF rc]
    unfolding Java_GatewayMetaState_start by simp
qed (simp_all del: java_call.simps)

text \<open>
  The call that the first step of a write prepares meets the contract of the call, so its later steps meet theirs: the call
  writes, and respects \<open>action_contract\<close>.
\<close>

lemma caller_contract_prepare:
  assumes "caller_contract initial_configuration state (Java_Writer_prepareCommit inner)"
  assumes "copies_ok initial_configuration state"
  assumes "recorded_ok state"
  shows "write_action inner \<and> action_contract initial_configuration state inner"
proof (cases inner)
  case (Java_GatewayMetaState_start node new_role paths disk)
  then have rc: "restart_contract state node paths disk" using assms by (simp del: java_call.simps)
  have "start_target initial_configuration state node disk \<and> paths \<noteq> {}"
    using start_target_of_restart_contract[OF rc assms(2,3)] restart_contract_paths[OF rc] by simp
  then show ?thesis using Java_GatewayMetaState_start assms by (simp del: java_call.simps)
qed (use assms in \<open>simp_all del: java_call.simps\<close>)

text \<open>
  The reachable states are those of a caller that respects the contract. A call that
  changes nothing is always permitted.
\<close>

inductive java_reachable ::
  "config \<Rightarrow> java_state \<Rightarrow> bool"
  for initial_configuration where
  init: "initial_configuration \<subseteq> range ConfigNode \<Longrightarrow> initial_configuration \<noteq> {} \<Longrightarrow>
    java_reachable initial_configuration java_initial"
| advance: "java_reachable initial_configuration state \<Longrightarrow>
    (java_call state action \<noteq> state \<longrightarrow> caller_contract initial_configuration state action) \<Longrightarrow>
    java_reachable initial_configuration (java_call state action)"

end
