theory Caller_Contract
  imports Model
begin

section \<open>Caller contract\<close>

text \<open>
  The class does not enforce everything that it relies on. The caller must
  ensure the following whenever a call changes the state. A call that changes nothing is always
  permitted, whether the class rejects it or not.

  \<^item> A node has at least one data path: a start (\<open>Java_GatewayMetaState_start\<close>) is only supplied with a non-empty set
    of paths, \<open>paths \<noteq> {}\<close>. It is part of \<open>restart_contract\<close>, which the first step of a start and a start in one step
    must meet, and of \<open>action_contract\<close> of a start, which every later step must meet. So a write always has a path
    to write to: the paths of a start are those that it is given, and the paths of any other write are the active paths of
    the node (\<open>recorded_ok\<close>).
  \<^item> Configurations are made of node IDs (the stale marker excepted, and only the
    configurations that the caller supplies must be free of it). A node can change its roles across
    restarts (\<open>Java_GatewayMetaState_start\<close>), so any ID may be master-eligible after
    some restart and there is no separate set of eligible IDs.
  \<^item> The \<open>Coordinator\<close> asserts that only a master-eligible node runs \<open>setInitialState\<close>,
    \<open>handleJoin\<close>, \<open>handleClientValue\<close> and \<open>handlePublishResponse\<close>. A node of any role runs
    \<open>handleStartJoin\<close>, \<open>handlePublishRequest\<close> and \<open>handleCommit\<close>. The worker of an
    \<open>AsyncPersistedState\<close> only exists on a data node that is not master-eligible.
  \<^item> Bootstrap data is shared: the initial state has the zero position (term zero and version zero, as Java
    asserts of \<open>setInitialState\<close> and as a start guarantees by building the initial state with the version that it read), the same value and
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
        \<and> initial_position = position_zero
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
       (Java_GatewayMetaState_start node new_role paths read_state)
   =
    (start_target initial_configuration state node read_state \<and> paths \<noteq> {})"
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
  node that writes its persisted state, the first commit of a coordinating-only node, which replaces its on-disk state, the
  writes of the worker of a data node that change its on-disk state, and the start of a node that is not coordinating-only) is made
  through the steps: the call that a node is writing must respect \<open>action_contract\<close>, and be a call that writes. A node
  does nothing else while it is writing, apart from failing (\<open>Java_Writer_completeCommit_fails\<close>) and restarting
  (\<open>Java_GatewayMetaState_start\<close>), which may happen in any state and has the contract \<open>restart_contract\<close>, except that
  the node goes on with its other calls while its worker writes, which does not hold the mutex. The node's calls that do not
  write go on after the writer has failed. A node whose start is writing, or has failed, is starting up (\<open>Starting\<close>),
  which is not running: none of its calls does anything (\<open>java_put\<close>, \<open>java_persist\<close>), so the contract has nothing to
  say about them. The calls that write are only made through the steps, and the start of a node that cannot
  write, a coordinating-only node or one that has never started, is made in one step.

  The first step of a start (\<open>Java_Writer_prepareCommit\<close> of a start), and a start in one step, must respect \<open>restart_contract\<close>,
  which is a condition on the paths that the operator gives (a non-empty set, \<open>paths \<noteq> {}\<close>, including one of the recorded paths of
  the node, \<open>restart_paths_ok\<close>) and on
  what was read from them. It is not a condition of the later steps, because those steps can
  overwrite the recorded paths; they respect \<open>action_contract\<close>, which says only that the on-disk state that
  was read is one that a restart can read (\<open>start_target\<close>) and that the node has a data path. This holds of every state that a caller reaches after the first step: the
  node does not persist anything while its start is writing, and a message that is sent only adds to the messages.
  The first step's contract implies that of the later ones (\<open>start_target_of_restart_contract\<close>, \<open>restart_contract_paths\<close>), in every
  state that has \<open>copies_ok\<close> and \<open>recorded_ok\<close>.
\<close>

fun caller_contract ::
  "config \<Rightarrow> java_state \<Rightarrow> java_action \<Rightarrow> bool" where
  "caller_contract initial_configuration state (Java_Writer_prepareCommit action) =
    (write_action action
     \<and> (case action of
          Java_GatewayMetaState_start node new_role paths read_state \<Rightarrow>
            restart_contract state node paths read_state
        | _ \<Rightarrow>
            java_call_target state action \<noteq> None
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
       (Java_GatewayMetaState_start node new_role paths read_state)
   =
    (restart_contract state node paths read_state
     \<and> (new_role = Coordinating_Only \<or> \<not> java_started state node))"
| "caller_contract initial_configuration state action =
    (action_contract initial_configuration state action
     \<and> (java_pending state (action_node action) = None
        \<or> java_failed state (action_node action)
        \<or> (\<exists>pending. java_pending state (action_node action) = Some pending \<and> worker_action pending))
     \<and> \<not> (write_action action \<and> java_call_target state action \<noteq> None))"

lemma caller_contract_action:
  assumes "\<not> write_step action" "caller_contract initial_configuration state action"
  assumes copies: "copies_ok initial_configuration state"
  assumes recorded: "recorded_ok state"
  shows "action_contract initial_configuration state action"
  using assms
proof (cases action)
  case (Java_GatewayMetaState_start node new_role paths read_state)
  then have rc: "restart_contract state node paths read_state" using assms by (simp del: java_call.simps)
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
  case (Java_GatewayMetaState_start node new_role paths read_state)
  then have rc: "restart_contract state node paths read_state" using assms by (simp del: java_call.simps)
  have "start_target initial_configuration state node read_state \<and> paths \<noteq> {}"
    using start_target_of_restart_contract[OF rc assms(2,3)] restart_contract_paths[OF rc] by simp
  then show ?thesis using Java_GatewayMetaState_start assms by (simp del: java_call.simps)
qed (use assms in \<open>simp_all del: java_call.simps\<close>)

lemma node_guarantee_state_running_coord[simp]:
  "java_running state node \<Longrightarrow> node_role (java_memory state node) = Coordinating_Only \<Longrightarrow>
    node_guarantee_state state node = java_persisted_state state node"
  by (simp add: java_persisted_state_stored stored_node_def)

lemma java_put_persisted_state:
  "java_persisted_state (java_put state node condition memory messages) node
   = (if java_running state node \<and> condition
      then (if node_role memory = Coordinating_Only then node_guarantee_state state node else running_persisted_state memory)
      else java_persisted_state state node)"
  by (simp add: java_put_def)

lemma java_persist_persisted_state:
  "java_persisted_state (java_persist state node condition memory) node
   = (if java_running state node \<and> condition
      then (if node_role memory = Coordinating_Only then node_guarantee_state state node else running_persisted_state memory)
      else java_persisted_state state node)"
  by (simp add: java_persist_def)

text \<open>
  \<^bold>\<open>What the target function says about the calls that write.\<close> A call that writes, on a node that is running as a coordinating-only node, either has no target and leaves the persisted state
  of the node as it was, or is the first commit (\<open>handleCommit\<close> of a node that still remembers the state that it started with, at the position that it accepted), whose target is the
  replaced on-disk state \<open>replaced_on_disk_state startup_term startup_position\<close>, which is also the persisted state that the call returns. This is the only place that reads the
  persisted state of such a call, and it is the stored persisted state (\<open>java_persisted_state\<close>) that it reads: the target does not.
\<close>

lemma java_put_coord:
  assumes role: "node_role (java_memory state node) = Coordinating_Only" "node_role mem = Coordinating_Only"
    and startup: "startup_persisted mem = startup_persisted (java_memory state node)"
  shows "java_write_target state (java_put state node cond mem msgs) node = None"
    "java_persisted_state (java_put state node cond mem msgs) node = java_persisted_state state node"
proof -
  show "java_persisted_state (java_put state node cond mem msgs) node = java_persisted_state state node"
  proof (cases "java_running state node")
    case True
    then show ?thesis unfolding java_put_persisted_state using role by simp
  next
    case False
    then show ?thesis by (simp add: java_put_persisted_state)
  qed
  show "java_write_target state (java_put state node cond mem msgs) node = None"
  proof (cases "java_running state node \<and> cond")
    case True
    then show ?thesis
      using role startup by (cases "startup_persisted (java_memory state node)") (simp_all add: java_put_def java_write_target_def)
  next
    case False
    then have "java_put state node cond mem msgs = state" by (simp only: java_put_def if_not_P[OF False] if_False)
    then show ?thesis using role by (cases "startup_persisted (java_memory state node)") (simp_all add: java_write_target_def)
  qed
qed

lemma coord_call_cases:
  assumes role: "node_role (java_memory state (action_node a)) = Coordinating_Only"
    and wa: "write_action a" and nonstart: "\<not> is_start a"
  shows "(java_call_target state a = None
          \<and> java_persisted_state (java_call state a) (action_node a) = java_persisted_state state (action_node a))
         \<or> (\<exists>leader position startup_term startup_position.
               a = Java_CoordinationState_handleCommit (action_node a) leader position
               \<and> startup_persisted (java_memory state (action_node a)) = Some (startup_term, startup_position)
               \<and> position_term position = current_term (java_memory state (action_node a))
               \<and> position = last_accepted_position (java_memory state (action_node a))
               \<and> java_call_target state a = Some (replaced_on_disk_state startup_term startup_position)
               \<and> java_persisted_state (java_call state a) (action_node a) = java_persisted_state state (action_node a))"
  using wa
proof (cases a)
  case (Java_CoordinationState_setInitialState node initial_position new_value initial_accepted initial_committed)
  then show ?thesis using role nonstart
    by (intro disjI1) (simp add: Let_def java_put_coord)
next
  case (Java_CoordinationState_handleStartJoin voter candidate new_term)
  then show ?thesis using role
    by (intro disjI1) (simp add: Let_def java_put_coord)
next
  case (Java_CoordinationState_handlePublishRequest node request new_value)
  then show ?thesis using role
    by (intro disjI1) (simp add: Let_def java_put_coord)
next
  case (Java_CoordinationState_handleCommit node leader position)
  note a_def = Java_CoordinationState_handleCommit
  have role_node: "node_role (java_memory state node) = Coordinating_Only" using role a_def by simp
  show ?thesis
  proof (cases "startup_persisted (java_memory state node)")
    case None
    then show ?thesis using role_node a_def
      by (intro disjI1) (simp add: Let_def java_put_coord)
  next
    case (Some pair)
    then obtain startup_term startup_position where some: "startup_persisted (java_memory state node) = Some (startup_term, startup_position)"
      by (cases pair) simp
    show ?thesis
    proof (cases "java_running state node
                  \<and> position_term position = current_term (java_memory state node)
                  \<and> position = last_accepted_position (java_memory state node)")
      case True
      then show ?thesis
        using a_def some role_node
        by (intro disjI2)
           (auto simp: Let_def java_persist_def java_write_target_def java_persist_persisted_state)
    next
      case False
      then have "java_persist
                     state
                     node
                     (position_term position = current_term (java_memory state node)
                      \<and> position = last_accepted_position (java_memory state node))
                     mem
                 =
                  state" for mem
        by (auto simp: java_persist_def)
      then show ?thesis using a_def some role_node
        by (intro disjI1) (cases "startup_persisted (java_memory state node)"; simp add: Let_def java_write_target_def)
    qed
  qed
next
  case (Java_AsyncPersistedState_doRun_setCurrentTerm node)
  then show ?thesis using role
    by (intro disjI1) (cases "startup_persisted (java_memory state node)"; simp add: java_persist_def java_write_target_def split: prod.splits)
next
  case (Java_AsyncPersistedState_doRun_setLastAcceptedState node)
  then show ?thesis using role
    by (intro disjI1) (cases "startup_persisted (java_memory state node)"; simp add: java_persist_def java_write_target_def split: prod.splits)
qed (use wa nonstart in simp_all)

text \<open>
  \<^bold>\<open>The target of a write.\<close> The first step of a write stores the persisted state that the write is making (\<open>java_target\<close>), and every
  later step writes that on-disk state to its path. This holds of every reachable state: the target is the persisted state that the call computes
  when it returns (\<open>java_complete\<close>), because the node does not change what that depends on while the write is
  pending, and a worker of a data node, which does not hold the mutex, changes only what its write does not read. It is proved
  in \<open>Copies\<close> (\<open>writer_target_ok_call\<close>) from the caller contract. It says that the write that a node is making is a call
  that writes, of that node; that the target of a write that has not failed is the persisted state that the call returns, which is the persisted state
  that the node persists when the call returns; and that the write of a worker changes the persisted state that the node persists.

  The target is stated with \<open>java_call_target\<close> (\<open>java_write_target\<close> of the hypothetical call, in \<open>Model\<close>), which for a coordinating-only node reads the memory of the node and not its stored persisted state:
  a start has the on-disk state that it read, and any other call has \<open>java_call_target state action = Some target\<close>. That the target is also the persisted state that the call returns is a consequence
  (\<open>writer_target_persisted\<close>, from \<open>java_call_target_persisted\<close>); proofs that still use the persisted state of the call use it.
\<close>

definition writer_target_at :: "java_state \<Rightarrow> node \<Rightarrow> bool" where
  "writer_target_at state node \<longleftrightarrow>
    (\<forall>action target.
       java_pending state node = Some action \<and> java_target state node = Some target \<longrightarrow>
       write_action action
       \<and> action_node action = node
       \<and> (\<not> java_failed state node \<longrightarrow>
            (is_start action \<longrightarrow> target = start_on_disk_state action)
            \<and> (\<not> is_start action \<longrightarrow> java_call_target state action = Some target)
            \<and> (worker_action action \<longrightarrow> target \<noteq> java_persisted_state state node)))"

definition writer_target_ok :: "java_state \<Rightarrow> bool" where
  "writer_target_ok state \<longleftrightarrow> (\<forall>node. writer_target_at state node)"

lemma writer_target_ok_initial: "writer_target_ok java_initial"
  by (simp add: writer_target_ok_def writer_target_at_def java_pending_def java_initial_def)

lemma write_call_role:
  assumes "write_action a" "\<not> is_start a"
  shows "node_role (java_memory (java_call state a) (action_node a)) = node_role (java_memory state (action_node a))"
  using assms
  by (cases a) (simp_all add: Let_def java_put_def java_persist_def split: if_splits option.splits prod.splits)

text \<open>
  The first commit of a coordinating-only node (\<open>handleCommit\<close> of a node that remembers the state that it started with) changes the memory of the node and nothing else: the term and the accepted position that it
  has, its votes and its role are as they were, it no longer remembers the state that it started with, and it sends no message. (The persisted state, which is derived from the paths, is not changed by the call, and the last step of the write
  makes it the replaced on-disk state.)
\<close>

lemma coord_commit_fields:
  assumes role: "node_role (java_memory state node) = Coordinating_Only"
    and startup: "startup_persisted (java_memory state node) = Some (startup_term, startup_position)"
    and changed: "java_call state (Java_CoordinationState_handleCommit node leader position) \<noteq> state"
  shows "current_term (java_memory (java_call state (Java_CoordinationState_handleCommit
                                                         node
                                                         leader
                                                         position)) node)
         =
          current_term (java_memory state node)"
    "last_accepted_position (java_memory (java_call state (Java_CoordinationState_handleCommit
                                                               node
                                                               leader
                                                               position)) node)
     =
      last_accepted_position (java_memory state node)"
    "election_won (java_memory (java_call state (Java_CoordinationState_handleCommit
                                                     node
                                                     leader
                                                     position)) node)
     =
      election_won (java_memory state node)"
    "join_votes (java_memory (java_call state (Java_CoordinationState_handleCommit
                                                   node
                                                   leader
                                                   position)) node)
     =
      join_votes (java_memory state node)"
    "publish_votes (java_memory (java_call state (Java_CoordinationState_handleCommit
                                                      node
                                                      leader
                                                      position)) node)
     =
      publish_votes (java_memory state node)"
    "node_role (java_memory (java_call state (Java_CoordinationState_handleCommit
                                                  node
                                                  leader
                                                  position)) node)
     =
      Coordinating_Only"
    "startup_persisted (java_memory (java_call state (Java_CoordinationState_handleCommit
                                                          node
                                                          leader
                                                          position)) node)
     =
      None"
    "java_messages (java_call state (Java_CoordinationState_handleCommit node leader position)) = java_messages state"
proof -
  let ?memory = "java_memory state node"
  let ?accepted = "position_term position = current_term ?memory
                   \<and> position = last_accepted_position ?memory"
  have call: "java_call state (Java_CoordinationState_handleCommit node leader position)
              = java_persist state node ?accepted
                  ((queue_state (?memory\<lparr>last_committed_configuration := last_accepted_configuration ?memory\<rparr>))
                   \<lparr>startup_persisted := None\<rparr>)"
    using role startup by (simp add: Let_def)
  have ran: "java_running state node \<and> ?accepted"
  proof (rule ccontr)
    assume not_ran: "\<not> (java_running state node \<and> ?accepted)"
    have "java_persist state node ?accepted
                  ((queue_state (?memory\<lparr>last_committed_configuration := last_accepted_configuration ?memory\<rparr>))
                   \<lparr>startup_persisted := None\<rparr>) = state"
      by (simp only: java_persist_def if_not_P[OF not_ran])
    with call changed show False by simp
  qed
  have call2: "java_call state (Java_CoordinationState_handleCommit node leader position)
               = java_set
                     state
                     node
                     ((queue_state (?memory\<lparr>last_committed_configuration := last_accepted_configuration ?memory\<rparr>))
                      \<lparr>startup_persisted := None\<rparr>)"
    unfolding call java_persist_def by (rule if_P[OF ran])
  show "current_term (java_memory (java_call state (Java_CoordinationState_handleCommit
                                                        node
                                                        leader
                                                        position)) node)
        =
         current_term (java_memory state node)"
    "last_accepted_position (java_memory (java_call state (Java_CoordinationState_handleCommit
                                                               node
                                                               leader
                                                               position)) node)
     =
      last_accepted_position (java_memory state node)"
    "election_won (java_memory (java_call state (Java_CoordinationState_handleCommit
                                                     node
                                                     leader
                                                     position)) node)
     =
      election_won (java_memory state node)"
    "join_votes (java_memory (java_call state (Java_CoordinationState_handleCommit
                                                   node
                                                   leader
                                                   position)) node)
     =
      join_votes (java_memory state node)"
    "publish_votes (java_memory (java_call state (Java_CoordinationState_handleCommit
                                                      node
                                                      leader
                                                      position)) node)
     =
      publish_votes (java_memory state node)"
    "node_role (java_memory (java_call state (Java_CoordinationState_handleCommit
                                                  node
                                                  leader
                                                  position)) node)
     =
      Coordinating_Only"
    "startup_persisted (java_memory (java_call state (Java_CoordinationState_handleCommit
                                                          node
                                                          leader
                                                          position)) node)
     =
      None"
    "java_messages (java_call state (Java_CoordinationState_handleCommit node leader position)) = java_messages state"
    unfolding call2 using role by (simp_all add: queue_state_def java_set_def java_memory_def)
qed

text \<open>
  The target of a call that writes is the persisted state that the call returns, and a call that has no target leaves the persisted state of the node as it was. (For a coordinating-only node this
  uses the stored persisted state of the model, which is what \<open>java_persisted_state\<close> reads; the target itself does not.)
\<close>

lemma java_call_target_persisted:
  assumes wa: "write_action a" and nonstart: "\<not> is_start a" and target: "java_call_target state a = Some target"
  assumes noncoord: "node_role (java_memory state (action_node a)) \<noteq> Coordinating_Only"
  shows "target = java_persisted_state (java_call state a) (action_node a)"
proof (cases "node_role (java_memory state (action_node a))")
  case Master_Eligible
  then show ?thesis using target write_call_role[OF wa nonstart] by (simp add: java_write_target_def)
next
  case Data_Only
  then show ?thesis using target write_call_role[OF wa nonstart] by (simp add: java_write_target_def split: if_splits)
next
  case Coordinating_Only
  then show ?thesis using noncoord by simp
qed

lemma java_call_target_none_persisted:
  assumes wa: "write_action a" and nonstart: "\<not> is_start a" and target: "java_call_target state a = None"
  shows "java_persisted_state (java_call state a) (action_node a) = java_persisted_state state (action_node a)"
proof (cases "node_role (java_memory state (action_node a))")
  case Master_Eligible
  then show ?thesis using target write_call_role[OF wa nonstart] by (simp add: java_write_target_def)
next
  case Data_Only
  then show ?thesis using target write_call_role[OF wa nonstart] by (simp add: java_write_target_def split: if_splits)
next
  case Coordinating_Only
  from coord_call_cases[OF Coordinating_Only wa nonstart] target
  show ?thesis by auto
qed

lemma complete_target_noncoord:
  assumes wa: "write_action a" and nonstart: "\<not> is_start a"
  assumes noncoord: "node_role (java_memory state (action_node a)) \<noteq> Coordinating_Only"
  shows "complete_target state a = java_persisted_state (java_call state a) (action_node a)"
proof (cases "java_call_target state a")
  case None
  then show ?thesis using java_call_target_none_persisted[OF wa nonstart None] nonstart by (simp add: complete_target_def)
next
  case (Some target)
  then show ?thesis using java_call_target_persisted[OF wa nonstart Some noncoord] nonstart by (simp add: complete_target_def)
qed

lemma writer_target_persisted:
  assumes writer: "writer_target_ok state"
  assumes pending: "java_pending state node = Some action" "java_target state node = Some target"
    "\<not> java_failed state node"
  shows "target = complete_target state action"
proof -
  have "write_action action" "action_node action = node"
    and rest: "(is_start action \<longrightarrow> target = start_on_disk_state action)"
              "(\<not> is_start action \<longrightarrow> java_call_target state action = Some target)"
    using writer pending unfolding writer_target_ok_def writer_target_at_def by blast+
  then show ?thesis by (cases "is_start action") (simp_all add: complete_target_def)
qed

lemma writer_target_call:
  assumes writer: "writer_target_ok state"
  assumes pending: "java_pending state node = Some action" "java_target state node = Some target"
    "\<not> java_failed state node" and nonstart: "\<not> is_start action"
  shows "java_call_target state action = Some target"
  using writer pending nonstart unfolding writer_target_ok_def writer_target_at_def by blast

text \<open>
  With the target of the write that a node is making, the steps of the write are as follows. A step that writes a path
  other than the last writes the persisted state that the call returns, and the last returns the call, with the on-disk state that the call
  has returned persisted, which is what the node persists in the state that the call returns.
\<close>

lemma complete_commit_more:
  assumes writer: "writer_target_ok state"
  assumes pending: "java_pending state (action_node inner) = Some inner" "\<not> java_failed state (action_node inner)"
  assumes path: "path \<in> java_remaining state (action_node inner)"
  assumes more: "java_remaining state (action_node inner) \<noteq> {path}"
  shows "java_call state (Java_Writer_completeCommit inner path)
         = java_with_write
               (java_with_copies
                    state
                    (action_node inner)
                    ((java_copies state (action_node inner))
                     (path \<mapsto> complete_target state inner)))
               (action_node inner)
               (Some (inner, complete_target state inner))
               (java_remaining state (action_node inner) - {path})
               False"
proof -
  obtain target where target: "java_target state (action_node inner) = Some target"
    using java_pending_target[OF pending(1)] by blast
  have "target = complete_target state inner"
    using writer_target_persisted[OF writer pending(1) target pending(2)] .
  then show ?thesis using pending path more target by (simp add: Let_def)
qed

text \<open>
  \<open>more_rise initial_configuration state inner path\<close>: the on-disk state that the recorded paths of the node guarantee after a step of the write \<open>inner\<close> that is not the last, which
  writes \<open>path\<close>, is ahead (\<open>ahead_ok\<close>) of the persisted state of the node. It is what the stored persisted state of a node that is starting up, or running as a coordinating-only
  node, rises to by that step (the persisted state of such a node is derived from the copies: \<open>node_guarantee_state\<close>); it is proved of every reachable state in \<open>Copies\<close> (\<open>more_rise_holds\<close>).
\<close>

definition more_rise :: "config \<Rightarrow> java_state \<Rightarrow> java_action \<Rightarrow> data_path \<Rightarrow> bool" where
  "more_rise initial_configuration state inner path \<longleftrightarrow>
    ahead_ok
        initial_configuration
        (java_messages state)
        (java_persisted_state state (action_node inner))
        (guarantee_state
             ((java_copies state (action_node inner))
              (path \<mapsto> complete_target state inner))
             (java_recorded state (action_node inner)))"

text \<open>
  \<open>more_rise_bounds\<close> adds what the simulation of such a step needs when the node is running as a coordinating-only node: it still remembers the state that it started with, and
  the term and position of the state that the recorded paths guarantee do not exceed it. (The guarantee never exceeds the state that the node started with, so the in-memory state of the node,
  which has not changed, is not behind its stored persisted state; \<open>persisted_state_link\<close>.) The same holds of a node that is starting up, whose in-memory state does not change either and is built from the state that its start is writing
  (\<open>starting_memory\<close>, the target of the pending write): the guarantee does not exceed its term and position. It is proved in \<open>Copies\<close> (\<open>more_rise_bounds_holds\<close>).
\<close>

definition more_rise_bounds :: "config \<Rightarrow> java_state \<Rightarrow> java_action \<Rightarrow> data_path \<Rightarrow> bool" where
  "more_rise_bounds initial_configuration state inner path \<longleftrightarrow>
    more_rise initial_configuration state inner path
    \<and> (java_running state (action_node inner) \<longrightarrow> node_role (java_memory state (action_node inner)) = Coordinating_Only \<longrightarrow>
         (\<exists>startup_term startup_position.
            startup_persisted (java_memory state (action_node inner)) = Some (startup_term, startup_position)
            \<and> on_disk_term (guarantee_state
                  ((java_copies state (action_node inner))
                   (path \<mapsto> complete_target state inner))
                  (java_recorded state (action_node inner))) \<le> startup_term
            \<and> on_disk_position (guarantee_state
                  ((java_copies state (action_node inner))
                   (path \<mapsto> complete_target state inner))
                  (java_recorded state (action_node inner))) \<le> startup_position))
    \<and> (java_starting state (action_node inner) \<longrightarrow>
         on_disk_term (guarantee_state
               ((java_copies state (action_node inner))
                (path \<mapsto> complete_target state inner))
               (java_recorded state (action_node inner))) \<le> current_term (java_memory state (action_node inner))
         \<and> on_disk_position (guarantee_state
               ((java_copies state (action_node inner))
                (path \<mapsto> complete_target state inner))
               (java_recorded state (action_node inner))) \<le> last_accepted_position (java_memory state (action_node inner)))"

lemma complete_commit_last:
  assumes writer: "writer_target_ok state"
  assumes pending: "java_pending state (action_node inner) = Some inner" "\<not> java_failed state (action_node inner)"
  assumes path: "path \<in> java_remaining state (action_node inner)"
  assumes last: "java_remaining state (action_node inner) = {path}"
  shows "java_call state (Java_Writer_completeCommit inner path)
         = java_with_recorded
               (java_with_copies
                    (java_with_write (java_complete state inner) (action_node inner) None {} False)
                    (action_node inner)
                    ((java_copies (java_complete state inner) (action_node inner))
                     (path \<mapsto> complete_target state inner)))
               (action_node inner)
               (writer_paths state inner)"
proof -
  obtain target where target: "java_target state (action_node inner) = Some target"
    using java_pending_target[OF pending(1)] by blast
  have "target = complete_target state inner"
    using writer_target_persisted[OF writer pending(1) target pending(2)] .
  then show ?thesis
    using pending path last target by (simp add: Let_def)
qed

text \<open>
  \<open>last_state state inner path\<close> is the state after the last step of the write \<open>inner\<close>, which writes \<open>path\<close> (\<open>complete_commit_last_state\<close>). \<open>last_rise ic state inner path\<close>: the target of the write is ahead of the persisted state of the
  node, and is the persisted state that the node has after the last step (for a node that reads the derived persisted state, because every path of the write holds the target and the paths of the write are recorded; for any other
  node, because it persists the target), and the node has started. It is proved of every reachable state in \<open>Copies\<close> (\<open>last_rise_holds\<close>).
\<close>

definition last_state :: "java_state \<Rightarrow> java_action \<Rightarrow> data_path \<Rightarrow> java_state" where
  "last_state state inner path =
    java_with_recorded
        (java_with_copies
             (java_with_write (java_complete state inner) (action_node inner) None {} False)
             (action_node inner)
             ((java_copies (java_complete state inner) (action_node inner))
              (path \<mapsto> complete_target state inner)))
        (action_node inner)
        (writer_paths state inner)"

lemma complete_commit_last_state:
  assumes writer: "writer_target_ok state"
  assumes pending: "java_pending state (action_node inner) = Some inner" "\<not> java_failed state (action_node inner)"
  assumes path: "path \<in> java_remaining state (action_node inner)"
  assumes last: "java_remaining state (action_node inner) = {path}"
  shows "java_call state (Java_Writer_completeCommit inner path) = last_state state inner path"
  unfolding last_state_def using complete_commit_last[OF assms] by simp

definition last_rise :: "config \<Rightarrow> java_state \<Rightarrow> java_action \<Rightarrow> data_path \<Rightarrow> bool" where
  "last_rise initial_configuration state inner path \<longleftrightarrow>
    ahead_ok
        initial_configuration
        (java_messages state)
        (java_persisted_state state (action_node inner))
        (complete_target state inner)
    \<and> java_persisted_state (last_state state inner path) (action_node inner) = complete_target state inner
    \<and> java_started (last_state state inner path) (action_node inner)"

text \<open>
  \<^bold>\<open>The progress of a write.\<close> The paths of the write that the write has already reached, that is, that are not remaining, hold its
  target, and the paths that it has still to reach are among the paths of the write. So when the last path has been written
  every path of the write holds the target, which is what the last step records (\<open>paths_recorded\<close>). This holds of every reachable
  state, and is proved in \<open>Copies\<close> (\<open>writer_progress_ok_call\<close>): the first step makes every path of the write remaining, and each step
  removes the path that it writes and writes the target to it.
\<close>

definition writer_progress_at :: "java_state \<Rightarrow> node \<Rightarrow> bool" where
  "writer_progress_at state node \<longleftrightarrow>
    (\<forall>action target.
       java_pending state node = Some action \<and> java_target state node = Some target \<longrightarrow>
       action_node action = node
       \<and> java_remaining state node \<subseteq> writer_paths state action
       \<and> (\<forall>path\<in>writer_paths state action.
            path \<notin> java_remaining state node \<longrightarrow> java_copies state node path = Some target))"

definition writer_progress_ok :: "java_state \<Rightarrow> bool" where
  "writer_progress_ok state \<longleftrightarrow> (\<forall>node. writer_progress_at state node)"

lemma writer_progress_ok_initial: "writer_progress_ok java_initial"
  by (simp add: writer_progress_ok_def writer_progress_at_def java_pending_def java_initial_def)

lemma writer_paths_same:
  assumes "java_active other (action_node action) = java_active state (action_node action)"
  shows "writer_paths other action = writer_paths state action"
  using assms by (cases action) simp_all

lemma writer_progress_at_frame:
  assumes same: "java_node other node = java_node state node"
  assumes ok: "writer_progress_at state node"
  shows "writer_progress_at other node"
  unfolding writer_progress_at_def
proof (intro allI impI)
  fix action target
  assume pending: "java_pending other node = Some action \<and> java_target other node = Some target"
  have fields: "java_pending other node = java_pending state node" "java_target other node = java_target state node"
    "java_remaining other node = java_remaining state node" "java_copies other node = java_copies state node"
    "java_active other node = java_active state node"
    using same by (simp_all add: java_pending_def java_target_def java_remaining_def java_copies_def java_active_def)
  from ok pending fields(1,2) have old: "action_node action = node"
    "java_remaining state node \<subseteq> writer_paths state action"
    "\<And>path. path \<in> writer_paths state action \<Longrightarrow> path \<notin> java_remaining state node
       \<Longrightarrow> java_copies state node path = Some target"
    unfolding writer_progress_at_def by auto
  have paths: "writer_paths other action = writer_paths state action"
    by (rule writer_paths_same) (use old(1) fields(5) in simp)
  show "action_node action = node
        \<and> java_remaining other node \<subseteq> writer_paths other action
        \<and> (\<forall>path\<in>writer_paths other action.
             path \<notin> java_remaining other node \<longrightarrow> java_copies other node path = Some target)"
    using old paths fields by auto
qed

text \<open>
  A call changes only the node that it is made on (and the messages): the state of every other node is as it was.
\<close>

lemma java_put_other_node:
  "node \<noteq> other \<Longrightarrow> java_node (java_put state other condition memory messages) node = java_node state node"
  by (simp add: java_put_def)

lemma java_persist_other_node:
  "node \<noteq> other \<Longrightarrow> java_node (java_persist state other condition memory) node = java_node state node"
  by (simp add: java_persist_def)

lemma java_complete_other_node:
  assumes "node \<noteq> action_node action" "java_node (java_call state action) node = java_node state node"
  shows "java_node (java_complete state action) node = java_node state node"
  using assms by (cases action) (simp_all add: java_complete_nonstart java_complete_start)

lemma java_call_other_node:
  "node \<noteq> action_node action \<Longrightarrow> java_node (java_call state action) node = java_node state node"
  by (induction action)
     (simp_all add: Let_def java_put_other_node java_persist_other_node java_node_with_write java_node_with_copies
        java_node_with_recorded java_node_to_starting java_finish_start_def
        java_complete_other_node split: if_splits option.splits prod.splits)

text \<open>
  The persisted state that a write returns depends only on whether the node is running, its in-memory state and its persisted state: for a start it is
  the on-disk state that it read, and for any other call it is what the call computes. A worker's write depends on less.
\<close>

text \<open>
  A call that replaces the in-memory state of a running node that is not master-eligible by one that has its role and its \<open>completed_persisted_state\<close>
  leaves the persisted state of the node as it is: a data node's persisted state is the completed one in memory, and a coordinating-only node's is the stored one.
\<close>

lemma java_put_nonmaster_same:
  assumes running: "java_running state node" and cond: cond
  assumes nonmaster: "node_role mem \<noteq> Master_Eligible"
  assumes role: "node_role mem = node_role (java_memory state node)"
  assumes completed: "completed_persisted_state mem = completed_persisted_state (java_memory state node)"
  shows "java_persisted_state (java_put state node cond mem msgs) node = java_persisted_state state node"
proof -
  obtain paths memory where node: "java_node state node = Started paths memory" using running by (auto simp: java_running_def)
  have fields: "node_role mem = node_role memory" "completed_persisted_state mem = completed_persisted_state memory"
    using role completed node by (simp_all add: java_memory_def)
  have rhs: "java_persisted_state state node
             = (if node_role memory = Coordinating_Only then node_guarantee_state state node else running_persisted_state memory)"
    by (simp add: java_persisted_state_def node node_guarantee_state_def java_copies_def java_recorded_def)
  show ?thesis
    unfolding java_put_persisted_state rhs
    using running cond nonmaster fields
    by (cases "node_role memory") (simp_all add: running_persisted_state_def)
qed

lemma java_call_persisted_state_local:
  assumes "write_action action" "\<not> is_start action" "action_node action = node"
  assumes "java_running state node = java_running other node" "java_memory state node = java_memory other node"
    "java_persisted_state state node = java_persisted_state other node"
    "node_guarantee_state state node = node_guarantee_state other node"
  shows "java_persisted_state (java_call state action) node = java_persisted_state (java_call other action) node"
  using assms(1-3)
  apply (cases action; simp only: write_action.simps is_start.simps action_node.simps simp_thms)
  apply (simp_all only: java_call.simps Let_def java_put_persisted_state java_persist_persisted_state assms(4-7))
  apply (cases "startup_persisted (java_memory other node)";
      cases "node_role (java_memory other node) = Coordinating_Only")
  apply (simp_all only: option.case prod.case_eq_if if_True if_False java_put_persisted_state
      java_persist_persisted_state assms(4-7) simp_thms)
  done

lemma java_call_worker_persisted_state_local:
  assumes "worker_action action" "action_node action = node"
  assumes "java_running state node = java_running other node"
    "node_role (java_memory state node) = node_role (java_memory other node)"
    "claimed_term (java_memory state node) = claimed_term (java_memory other node)"
    "claimed_state (java_memory state node) = claimed_state (java_memory other node)"
    "java_persisted_state state node = java_persisted_state other node"
  shows "java_persisted_state (java_call state action) node = java_persisted_state (java_call other action) node"
proof (cases action)
  case (Java_AsyncPersistedState_doRun_setCurrentTerm node')
  then show ?thesis
    using assms
    by (cases "claimed_term (java_memory other node)") (simp_all add: Let_def java_persist_def running_persisted_state_def)
next
  case (Java_AsyncPersistedState_doRun_setLastAcceptedState node')
  then show ?thesis
    using assms
    by (cases "claimed_state (java_memory other node)") (simp_all add: Let_def java_persist_def running_persisted_state_def)
qed (use assms(1) in simp_all)

lemma java_put_memory:
  "java_memory (java_put state node cond mem msgs) node = (if java_running state node \<and> cond then mem else java_memory state node)"
  by (simp add: java_put_def)

lemma java_persist_memory:
  "java_memory (java_persist state node cond mem) node = (if java_running state node \<and> cond then mem else java_memory state node)"
  by (simp add: java_persist_def)

lemma java_call_memory_local:
  assumes wa: "write_action a" and nonstart: "\<not> is_start a"
  assumes run: "java_running state (action_node a) = java_running other (action_node a)"
    and mem: "java_memory state (action_node a) = java_memory other (action_node a)"
    and persisted: "node_role (java_memory state (action_node a)) \<noteq> Data_Only
                    \<or> java_persisted_state state (action_node a) = java_persisted_state other (action_node a)"
  shows "java_memory (java_call state a) (action_node a) = java_memory (java_call other a) (action_node a)"
  using wa
proof (cases a)
  case (Java_CoordinationState_setInitialState node initial_position new_value initial_accepted initial_committed)
  then show ?thesis using run mem by (simp add: Let_def java_put_memory split: if_splits)
next
  case (Java_CoordinationState_handleStartJoin voter candidate new_term)
  then show ?thesis using run mem by (simp add: Let_def java_put_memory split: if_splits)
next
  case (Java_CoordinationState_handlePublishRequest node request new_value)
  then show ?thesis using run mem by (auto simp: Let_def java_put_memory split: if_splits)
next
  case (Java_CoordinationState_handleCommit node leader position)
  then show ?thesis
    using run mem
    by (cases "startup_persisted (java_memory other node)")
       (auto simp: Let_def java_put_memory java_persist_memory split: prod.splits if_splits)
next
  case (Java_AsyncPersistedState_doRun_setCurrentTerm node)
  note run' = run[unfolded Java_AsyncPersistedState_doRun_setCurrentTerm action_node.simps]
    and mem' = mem[unfolded Java_AsyncPersistedState_doRun_setCurrentTerm action_node.simps]
    and persisted' = persisted[unfolded Java_AsyncPersistedState_doRun_setCurrentTerm action_node.simps]
  show ?thesis
  proof (cases "node_role (java_memory other node) = Data_Only")
    case True
    then have pe: "java_persisted_state state node = java_persisted_state other node"
      using persisted' mem' by simp
    show ?thesis
      by (simp only: Java_AsyncPersistedState_doRun_setCurrentTerm java_call.simps action_node.simps Let_def java_persist_memory run' mem' pe)
  next
    case False
    then show ?thesis
      using Java_AsyncPersistedState_doRun_setCurrentTerm run' mem' by (simp add: Let_def java_persist_memory)
  qed
next
  case (Java_AsyncPersistedState_doRun_setLastAcceptedState node)
  note run' = run[unfolded Java_AsyncPersistedState_doRun_setLastAcceptedState action_node.simps]
    and mem' = mem[unfolded Java_AsyncPersistedState_doRun_setLastAcceptedState action_node.simps]
    and persisted' = persisted[unfolded Java_AsyncPersistedState_doRun_setLastAcceptedState action_node.simps]
  show ?thesis
  proof (cases "node_role (java_memory other node) = Data_Only")
    case True
    then have pe: "java_persisted_state state node = java_persisted_state other node"
      using persisted' mem' by simp
    show ?thesis
      by (simp only: Java_AsyncPersistedState_doRun_setLastAcceptedState java_call.simps action_node.simps Let_def java_persist_memory run' mem' pe)
  next
    case False
    then show ?thesis
      using Java_AsyncPersistedState_doRun_setLastAcceptedState run' mem' by (simp add: Let_def java_persist_memory)
  qed
qed (use wa nonstart in simp_all)

text \<open>
  The target of a call depends on the node's own fields only: whether it is running, its in-memory state, and, for a node that is not coordinating-only, its persisted state. The target of a call
  of a coordinating-only node depends on the in-memory state alone.
\<close>

lemma java_call_target_local:
  assumes wa: "write_action a" and nonstart: "\<not> is_start a"
  assumes "java_running state (action_node a) = java_running other (action_node a)"
    "java_memory state (action_node a) = java_memory other (action_node a)"
    "java_persisted_state state (action_node a) = java_persisted_state other (action_node a)"
    "node_guarantee_state state (action_node a) = node_guarantee_state other (action_node a)"
  shows "java_call_target state a = java_call_target other a"
proof -
  have mem: "java_memory (java_call state a) (action_node a) = java_memory (java_call other a) (action_node a)"
    by (rule java_call_memory_local[OF wa nonstart assms(3,4)]) (use assms(5) in simp)
  have per: "java_persisted_state (java_call state a) (action_node a) = java_persisted_state (java_call other a) (action_node a)"
    by (rule java_call_persisted_state_local[OF wa nonstart refl assms(3-6)])
  show ?thesis unfolding java_write_target_def mem per assms(4,5) ..
qed

text \<open>
  The same for a node that is not coordinating-only, which does not read the persisted state that is derived from its paths: the paths of the node may differ.
\<close>

lemma java_put_cong_noncoord:
  assumes "java_running state node = java_running other node"
    "java_persisted_state state node = java_persisted_state other node" "node_role mem \<noteq> Coordinating_Only"
  shows "java_persisted_state (java_put state node condition mem msgs) node
         = java_persisted_state (java_put other node condition mem msgs') node"
  using assms by (simp add: java_put_persisted_state)

lemma java_persist_cong_noncoord:
  assumes "java_running state node = java_running other node"
    "java_persisted_state state node = java_persisted_state other node" "node_role mem \<noteq> Coordinating_Only"
  shows "java_persisted_state (java_persist state node condition mem) node
         = java_persisted_state (java_persist other node condition mem) node"
  using assms by (simp add: java_persist_persisted_state)

lemma java_call_persisted_state_local_noncoord:
  assumes "write_action action" "\<not> is_start action" "action_node action = node"
  assumes "java_running state node = java_running other node" "java_memory state node = java_memory other node"
    "java_persisted_state state node = java_persisted_state other node"
  assumes noncoord: "node_role (java_memory state node) \<noteq> Coordinating_Only"
  shows "java_persisted_state (java_call state action) node = java_persisted_state (java_call other action) node"
proof -
  have noncoord': "node_role (java_memory other node) \<noteq> Coordinating_Only" using noncoord assms(5) by simp
  show ?thesis
    using assms(1-3)
    apply (cases action; simp only: write_action.simps is_start.simps action_node.simps simp_thms)
    apply (simp_all only: java_call.simps Let_def assms(4-6))
    apply (rule java_put_cong_noncoord; simp add: noncoord' assms(4,6))
    apply (rule java_put_cong_noncoord; simp add: noncoord' assms(4,6) queue_term_def)
    apply (rule java_put_cong_noncoord; simp add: noncoord' assms(4,6) queue_state_def)
    apply (cases "startup_persisted (java_memory other node)")
    apply (simp only: option.case)
    apply (rule java_put_cong_noncoord; simp add: noncoord' assms(4,6) queue_state_def)
    apply (simp only: option.case prod.case_eq_if if_not_P[OF noncoord'])
    apply (rule java_put_cong_noncoord; simp add: noncoord' assms(4,6) queue_state_def)
    apply (rule java_persist_cong_noncoord; simp add: noncoord' assms(4,6))
    apply (rule java_persist_cong_noncoord; simp add: noncoord' assms(4,6))
    done
qed

lemma java_call_target_local_noncoord:
  assumes wa: "write_action a" and nonstart: "\<not> is_start a"
  assumes "java_running state (action_node a) = java_running other (action_node a)"
    "java_memory state (action_node a) = java_memory other (action_node a)"
    "java_persisted_state state (action_node a) = java_persisted_state other (action_node a)"
    "node_role (java_memory state (action_node a)) \<noteq> Coordinating_Only"
  shows "java_call_target state a = java_call_target other a"
proof -
  have mem: "java_memory (java_call state a) (action_node a) = java_memory (java_call other a) (action_node a)"
    by (rule java_call_memory_local[OF wa nonstart assms(3,4)]) (use assms(5) in simp)
  have per: "java_persisted_state (java_call state a) (action_node a) = java_persisted_state (java_call other a) (action_node a)"
    by (rule java_call_persisted_state_local_noncoord[OF wa nonstart refl assms(3-5) assms(6)])
  show ?thesis unfolding java_write_target_def mem per assms(4,5) ..
qed

lemma java_call_target_local_coord:
  assumes wa: "write_action a" and nonstart: "\<not> is_start a"
  assumes "node_role (java_memory state (action_node a)) = Coordinating_Only"
    "java_running state (action_node a) = java_running other (action_node a)"
    "java_memory state (action_node a) = java_memory other (action_node a)"
  shows "java_call_target state a = java_call_target other a"
proof -
  have mem: "java_memory (java_call state a) (action_node a) = java_memory (java_call other a) (action_node a)"
    by (rule java_call_memory_local[OF wa nonstart assms(4,5)]) (use assms(3) in simp)
  have role: "node_role (java_memory (java_call state a) (action_node a)) = Coordinating_Only"
    using write_call_role[OF wa nonstart] assms(3) by simp
  show ?thesis unfolding java_write_target_def using mem role assms(3,5) by simp
qed

lemma complete_target_local:
  assumes wa: "write_action action" "action_node action = node"
  assumes "java_running state node = java_running other node" "java_memory state node = java_memory other node"
    "java_persisted_state state node = java_persisted_state other node"
    "node_guarantee_state state node = node_guarantee_state other node"
  shows "complete_target state action = complete_target other action"
proof (cases "is_start action")
  case True
  then show ?thesis by (simp add: complete_target_def)
next
  case False
  have "java_call_target state action = java_call_target other action"
    by (rule java_call_target_local[OF wa(1) False]) (use wa(2) assms in simp_all)
  moreover have "java_persisted_state state (action_node action) = java_persisted_state other (action_node action)"
    using wa(2) assms by simp
  ultimately show ?thesis using False by (cases "java_call_target other action") (simp_all add: complete_target_def)
qed

lemma writer_target_at_frame:
  assumes same: "java_node other node = java_node state node"
  assumes ok: "writer_target_at state node"
  shows "writer_target_at other node"
  unfolding writer_target_at_def
proof (intro allI impI)
  fix action target
  assume pending: "java_pending other node = Some action \<and> java_target other node = Some target"
  have fields: "java_pending other node = java_pending state node" "java_target other node = java_target state node"
    "java_failed other node = java_failed state node" "java_persisted_state other node = java_persisted_state state node"
    "java_running other node = java_running state node" "java_memory other node = java_memory state node"
    using same by (simp_all add: java_pending_def java_target_def java_failed_def java_persisted_state_def java_running_def
                     java_memory_def)
  from ok pending fields(1,2) have old: "write_action action" "action_node action = node"
    "\<not> java_failed state node \<Longrightarrow>
       (is_start action \<longrightarrow> target = start_on_disk_state action)
       \<and> (\<not> is_start action \<longrightarrow> java_call_target state action = Some target)
       \<and> (worker_action action \<longrightarrow> target \<noteq> java_persisted_state state node)"
    unfolding writer_target_at_def by auto
  have loc: "java_running state node = java_running other node" "java_memory state node = java_memory other node"
    "java_persisted_state state node = java_persisted_state other node"
    "node_guarantee_state state node = node_guarantee_state other node"
    using fields same by (simp_all add: node_guarantee_state_def java_copies_def java_recorded_def)
  have call: "\<not> is_start action \<Longrightarrow> java_call_target other action = java_call_target state action"
    by (rule sym, rule java_call_target_local[OF old(1)]) (use loc old(2) in simp_all)
  show "write_action action
        \<and> action_node action = node
        \<and> (\<not> java_failed other node \<longrightarrow>
             (is_start action \<longrightarrow> target = start_on_disk_state action)
             \<and> (\<not> is_start action \<longrightarrow> java_call_target other action = Some target)
             \<and> (worker_action action \<longrightarrow> target \<noteq> java_persisted_state other node))"
    using old fields call by auto
qed

lemma java_with_write_none_pending[simp]:
  "java_pending (java_with_write state node None remaining failed) node = None"
  by (cases "java_node state node") (simp_all add: java_node_with_write java_pending_def)

text \<open>
  The calls of a node that is running, other than the steps of a write, a start and a decommission, change its in-memory state in
  ways that leave its role, and what its worker has claimed, as they are, except the calls of the worker, which clear what
  it has claimed (\<open>claim\<close> sets it).
\<close>

lemma plain_call_fields:
  assumes "\<not> write_step action" "\<not> is_start action" "\<And>node. action \<noteq> Java_Decommission node"
  assumes "\<And>node. action \<noteq> Java_AsyncPersistedState_doRun_claim node"
    "\<And>node. action \<noteq> Java_AsyncPersistedState_doRun_setCurrentTerm node"
    "\<And>node. action \<noteq> Java_AsyncPersistedState_doRun_setLastAcceptedState node"
  shows "node_role (java_memory (java_call state action) (action_node action))
         = node_role (java_memory state (action_node action))
         \<and> claimed_term (java_memory (java_call state action) (action_node action))
           = claimed_term (java_memory state (action_node action))
         \<and> claimed_state (java_memory (java_call state action) (action_node action))
           = claimed_state (java_memory state (action_node action))"
  using assms
  by (cases action)
     (auto simp: Let_def java_put_def java_persist_def queue_term_def queue_state_def
           split: if_splits option.splits prod.splits)

text \<open>
  A call of the node that claims, or writes what its worker has claimed, does nothing while the worker is writing, unless it
  is a call that the contract does not allow: the claim needs nothing to be claimed, and a write of what is claimed, other than the
  write that is pending, needs the other thing to be claimed, or changes the persisted state of the node, which a direct call of a write
  must not do.
\<close>

lemma worker_plain_conflict:
  assumes worker: "worker_action pending" "action_node pending = node"
  assumes target: "target = java_persisted_state (java_call state pending) node" "target \<noteq> java_persisted_state state node"
  assumes plain: "action_node action = node"
    "(\<exists>n. action = Java_AsyncPersistedState_doRun_claim n)
     \<or> (\<exists>n. action = Java_AsyncPersistedState_doRun_setCurrentTerm n)
     \<or> (\<exists>n. action = Java_AsyncPersistedState_doRun_setLastAcceptedState n)"
  assumes changed: "java_call state action \<noteq> state"
  assumes contract: "caller_contract initial_configuration state action"
  shows False
proof -
  from worker(1) obtain pending_node where pending_cases:
    "pending = Java_AsyncPersistedState_doRun_setCurrentTerm pending_node
     \<or> pending = Java_AsyncPersistedState_doRun_setLastAcceptedState pending_node"
    by (cases pending) simp_all
  from plain(2) obtain action_node_arg where action_cases:
    "action = Java_AsyncPersistedState_doRun_claim action_node_arg
     \<or> action = Java_AsyncPersistedState_doRun_setCurrentTerm action_node_arg
     \<or> action = Java_AsyncPersistedState_doRun_setLastAcceptedState action_node_arg"
    by blast
  from pending_cases show False
  proof (elim disjE)
    assume p: "pending = Java_AsyncPersistedState_doRun_setCurrentTerm pending_node"
    from action_cases show False
    proof (elim disjE)
      assume a: "action = Java_AsyncPersistedState_doRun_claim action_node_arg"
      show False
        using target changed contract worker(2) plain(1) p a
        by (auto simp: Let_def java_put_def java_persist_def java_write_target_def split: if_splits option.splits prod.splits)
    next
      assume a: "action = Java_AsyncPersistedState_doRun_setCurrentTerm action_node_arg"
      show False
        using target changed contract worker(2) plain(1) p a
        by (auto simp: Let_def java_put_def java_persist_def java_write_target_def split: if_splits option.splits prod.splits)
    next
      assume a: "action = Java_AsyncPersistedState_doRun_setLastAcceptedState action_node_arg"
      show False
        using target changed contract worker(2) plain(1) p a
        by (auto simp: Let_def java_put_def java_persist_def java_write_target_def split: if_splits option.splits prod.splits)
    qed
  next
    assume p: "pending = Java_AsyncPersistedState_doRun_setLastAcceptedState pending_node"
    from action_cases show False
    proof (elim disjE)
      assume a: "action = Java_AsyncPersistedState_doRun_claim action_node_arg"
      show False
        using target changed contract worker(2) plain(1) p a
        by (auto simp: Let_def java_put_def java_persist_def java_write_target_def split: if_splits option.splits prod.splits)
    next
      assume a: "action = Java_AsyncPersistedState_doRun_setCurrentTerm action_node_arg"
      show False
        using target changed contract worker(2) plain(1) p a
        by (auto simp: Let_def java_put_def java_persist_def java_write_target_def split: if_splits option.splits prod.splits)
    next
      assume a: "action = Java_AsyncPersistedState_doRun_setLastAcceptedState action_node_arg"
      show False
        using target changed contract worker(2) plain(1) p a
        by (auto simp: Let_def java_put_def java_persist_def java_write_target_def split: if_splits option.splits prod.splits)
    qed
  qed
qed

lemma caller_contract_plain:
  assumes "\<not> write_step action" "\<not> is_start action" "caller_contract
                                                         initial_configuration
                                                         state
                                                         action"
  shows "java_pending state (action_node action) = None
         \<or> java_failed state (action_node action)
         \<or> (\<exists>pending. java_pending state (action_node action) = Some pending \<and> worker_action pending)"
  using assms by (cases action) (simp_all del: java_call.simps)

lemma worker_call_not_master:
  assumes "worker_action action" "java_call state action \<noteq> state"
  shows "node_role (java_memory (java_call state action) (action_node action)) \<noteq> Master_Eligible"
  using assms
  by (cases action; simp_all only: worker_action.simps)
     (auto simp: Let_def java_persist_def split: if_splits)

text \<open>
  The target of a call of a worker. The worker is that of a data node, so what it writes is the persisted state that the call returns, and it writes it exactly when that changes the persisted state
  that the node persists.
\<close>

lemma worker_call_target:
  assumes worker: "worker_action a" and changed: "java_call state a \<noteq> state"
  shows "java_call_target state a = (if java_persisted_state (java_call state a) (action_node a) \<noteq> java_persisted_state state (action_node a)
                                     then Some (java_persisted_state (java_call state a) (action_node a)) else None)"
proof -
  have wa: "write_action a" "\<not> is_start a" using worker by (cases a; simp)+
  have not_master: "node_role (java_memory (java_call state a) (action_node a)) \<noteq> Master_Eligible"
    by (rule worker_call_not_master[OF worker changed])
  have role: "node_role (java_memory (java_call state a) (action_node a)) = node_role (java_memory state (action_node a))"
    by (rule write_call_role[OF wa])
  show ?thesis
  proof (cases "node_role (java_memory state (action_node a))")
    case Master_Eligible
    then show ?thesis using not_master role by simp
  next
    case Data_Only
    then show ?thesis using role by (simp add: java_write_target_def)
  next
    case Coordinating_Only
    from coord_call_cases[OF Coordinating_Only wa]
    show ?thesis
    proof (elim disjE exE conjE)
      assume "java_call_target state a = None" "java_persisted_state (java_call state a) (action_node a) = java_persisted_state state (action_node a)"
      then show ?thesis by simp
    next
      fix leader position startup_term startup_position
      assume "a = Java_CoordinationState_handleCommit (action_node a) leader position"
      then show ?thesis using worker by (cases a) simp_all
    qed
  qed
qed

text \<open>
  The first step of a write.
\<close>

lemma prepare_shape:
  "java_call state (Java_Writer_prepareCommit inner) = state
   \<or> (\<exists>target. \<not> is_start inner
               \<and> write_action inner
               \<and> java_started state (action_node inner)
               \<and> java_call_target state inner = Some target
               \<and> java_call state inner \<noteq> state
               \<and> java_call state (Java_Writer_prepareCommit inner)
                 = java_with_write
                       state
                       (action_node inner)
                       (Some (inner, target))
                       (writer_paths state inner)
                       False)
   \<or> (is_start inner
      \<and> write_action inner
      \<and> java_started state (action_node inner)
      \<and> java_call state (Java_Writer_prepareCommit inner)
        = java_to_starting state (action_node inner) inner (writer_paths state inner))"
  by (auto simp: Let_def split: if_splits)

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
