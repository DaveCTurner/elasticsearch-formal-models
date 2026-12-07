theory Model
  imports Data_Paths
begin

section \<open>Method-boundary model of CoordinationState.java\<close>

text \<open>
  \<^bold>\<open>Reading guide.\<close> This theory is the transcription of the Java code, to be read from the top against it. It
  comes first in the session as far as a reader is concerned: the theories that it imports hold what it needs, and
  the ones that import it hold the proofs.

  \<^item> \<open>Base\<close>: the records for what the Java objects hold, with the names of their fields, and the messages.
  \<^item> \<open>Node_State\<close>: the state of every node, the plumbing that updates it, and the classification of the actions
    that write. Not Java code.
  \<^item> \<open>Data_Paths\<close>: what the data paths of a node hold, and what a restart reads from them
    (\<open>loadBestOnDiskState\<close>).
  \<^item> This theory, in this order: the actions, one for each Java method that the model follows; the quorum functions;
    the writes of the persisted state; the coordinating-only node's replacement of its persisted state; the start of a node
    (\<open>GatewayMetaState.start\<close>); then \<open>java_call\<close>, which has one case for each action.
  \<^item> \<open>Caller_Contract\<close>: the assertions that Java makes of its callers, and the states that a caller that respects
    them can reach.
  \<^item> \<open>Link\<close>, \<open>Copies\<close>, \<open>Simulation\<close>, \<open>Refinement\<close> and \<open>Safety\<close> prove that these calls satisfy the
    abstract model of the protocol.

  The model follows \<open>CoordinationState.java\<close> at the boundaries of its method
  calls, each of which is assumed to run to completion without interleaving. A node is not started,
  started or decommissioned (\<open>node_lifecycle\<close>). A started node has two states.

  \<^item> \<open>java_memory\<close> is its in-memory state: its \<open>CoordinationState\<close> and the \<open>PersistedState\<close> that
    this state reads and writes (see \<open>Base\<close>). A vote collection is
    represented by the node IDs that it contains. The \<open>Join\<close> objects that it also stores, and the
    boolean results of \<open>addVote\<close> and \<open>handleJoin\<close>, do not affect the protocol state.
  \<^item> \<open>java_persisted_state\<close> is what the node has written to disk. A master-eligible node uses a
    \<open>LucenePersistedState\<close>, which writes every change to disk before it returns. A data node
    that is not master-eligible uses an \<open>AsyncPersistedState\<close>, whose worker writes the term and
    the last accepted state later. A coordinating-only node uses a \<open>CoordinatingOnlyPersistedState\<close>,
    which starts from what its persisted state holds, writes nothing until it first commits a state, and then replaces
    its persisted state once (see \<open>replaced_on_disk_state\<close>). A restart reads the state back from disk.

  The messages set contains every message that calls have returned. A join vote names its candidate
  by persistent node ID. Delivery of a stored join vote after the candidate restarts represents
  resending a cached vote to its new incarnation. The model permits this without tracking when the
  caller resends the vote.
  Publications, responses and commits are addressed to an ephemeral ID (\<open>address\<close>) and are only
  delivered while the recipient has that ID. A publication is addressed to the current ephemeral ID
  of every node, and a commit to the ephemeral IDs that were sent the publication.
\<close>

text \<open>
  \<^bold>\<open>Where the model differs from Java.\<close> Everything below transcribes the Java code that it links to, except for
  the following, each of which is also described where it is defined.

  \<^item> The caller contract (\<open>action_contract\<close> and \<open>caller_contract\<close>) holds the assertions that Java makes of its
    callers (\<open>Coordinator\<close>), such as that only a master-eligible node handles joins. \<open>java_reachable\<close> is the set of
    states that a caller that respects it can reach.
  \<^item> \<open>node_lifecycle\<close>, \<open>Java_Decommission\<close> and \<open>Java_GatewayMetaState_start\<close> are the environment of the
    model, which starts, restarts (with a different set of paths, or a different role) and removes nodes.
  \<^item> \<open>copies_ok\<close>, \<open>ahead_ok\<close>, \<open>ahead_any\<close>, \<open>ahead_base\<close>, \<open>persisted_state_step\<close>, \<open>stale_step\<close>, \<open>published_pair\<close> and
    \<open>claim_pair\<close> (in \<open>Data_Paths\<close>) describe what the paths of a node can hold. They are proved to hold in every
    reachable state (\<open>Copies\<close>), so the only contract of a restart is \<open>restart_paths_ok\<close>: the paths that it is given
    include one of the recorded paths of the node (\<open>paths_recorded\<close>, \<open>recorded_ok\<close>), and at least one data path.
  \<^item> Three changes to Elasticsearch are assumed, each described where it is used: a writer whose
    \<open>completeCommit\<close> failed stays failed until the node restarts (\<open>Java_Writer_completeCommit_fails\<close>); a restart keeps
    the best copy and raises its current term to the greatest on any path, where \<open>loadBestOnDiskState\<close> throws a
    \<open>CorruptStateException\<close> (\<open>load_best_on_disk_state\<close>); and the order of copies is that of \<open>on_disk_state_order\<close>
    in \<open>Base\<close>, not \<open>ON_DISK_STATE_ORDER\<close>.
  \<^item> Abstractions: cluster states are opaque (\<open>cluster_state\<close>); there is no cluster UUID, so the committed flag that
    \<open>ON_DISK_STATE_ORDER\<close> uses and the one that \<open>CoordinatingOnlyPersistedState\<close> sets have no counterpart; a
    failure to prepare a commit changes nothing on disk, so it is not a step; and a node with no data paths
    (\<open>InMemoryPersistedState\<close>) is not modelled.
\<close>

text \<open>
  \<^bold>\<open>Java.\<close> The name of each action is that of the Java class and method that it calls, and each links to it
  (see \<open>Base\<close> for the commit that the links are to).

  \<^item> \<open>CoordinationState.setInitialState\<close>
    \<^url>\<open>https://github.com/elastic/elasticsearch/blob/be75010224a4bb68f3ef58f00851d4901fd6db0d/server/src/main/java/org/elasticsearch/cluster/coordination/CoordinationState.java#L136\<close>
  \<^item> \<open>handleStartJoin\<close>
    \<^url>\<open>https://github.com/elastic/elasticsearch/blob/be75010224a4bb68f3ef58f00851d4901fd6db0d/server/src/main/java/org/elasticsearch/cluster/coordination/CoordinationState.java#L169\<close>
  \<^item> \<open>handleJoin\<close>
    \<^url>\<open>https://github.com/elastic/elasticsearch/blob/be75010224a4bb68f3ef58f00851d4901fd6db0d/server/src/main/java/org/elasticsearch/cluster/coordination/CoordinationState.java#L220\<close>
  \<^item> \<open>handleClientValue\<close>
    \<^url>\<open>https://github.com/elastic/elasticsearch/blob/be75010224a4bb68f3ef58f00851d4901fd6db0d/server/src/main/java/org/elasticsearch/cluster/coordination/CoordinationState.java#L310\<close>
  \<^item> \<open>handlePublishRequest\<close>
    \<^url>\<open>https://github.com/elastic/elasticsearch/blob/be75010224a4bb68f3ef58f00851d4901fd6db0d/server/src/main/java/org/elasticsearch/cluster/coordination/CoordinationState.java#L377\<close>
  \<^item> \<open>handlePublishResponse\<close>
    \<^url>\<open>https://github.com/elastic/elasticsearch/blob/be75010224a4bb68f3ef58f00851d4901fd6db0d/server/src/main/java/org/elasticsearch/cluster/coordination/CoordinationState.java#L420\<close>
  \<^item> \<open>handleCommit\<close>
    \<^url>\<open>https://github.com/elastic/elasticsearch/blob/be75010224a4bb68f3ef58f00851d4901fd6db0d/server/src/main/java/org/elasticsearch/cluster/coordination/CoordinationState.java#L471\<close>
  \<^item> \<open>GatewayMetaState.start\<close>, which creates the persisted state of a node from what
    \<open>loadBestOnDiskState\<close> reads
    \<^url>\<open>https://github.com/elastic/elasticsearch/blob/be75010224a4bb68f3ef58f00851d4901fd6db0d/server/src/main/java/org/elasticsearch/gateway/GatewayMetaState.java#L95\<close>
  \<^item> \<open>Writer.prepareCommit\<close> and \<open>Writer.completeCommit\<close>, which \<open>Writer.commit\<close> calls in turn; \<open>completeCommit\<close> fails
    with an \<open>IOError\<close> (\<open>Java_Writer_completeCommit_fails\<close>)
    \<^url>\<open>https://github.com/elastic/elasticsearch/blob/be75010224a4bb68f3ef58f00851d4901fd6db0d/server/src/main/java/org/elasticsearch/gateway/PersistedClusterStateService.java#L1359\<close>
  \<^item> \<open>AsyncPersistedState.doRun\<close> (the task that \<open>scheduleUpdate\<close> schedules): the claim of the queued term and
    state under the mutex, and then the two writes
    \<^url>\<open>https://github.com/elastic/elasticsearch/blob/be75010224a4bb68f3ef58f00851d4901fd6db0d/server/src/main/java/org/elasticsearch/gateway/GatewayMetaState.java#L508\<close>
  \<^item> \<open>Java_Decommission\<close> has no Java counterpart: it is the environment removing a node.
\<close>

text \<open>
  One action for each call of \<open>CoordinationState\<close> from its caller, one for a restart, and
  one for each write of the worker of an \<open>AsyncPersistedState\<close>. Each takes the node that makes
  the call, then the arguments of the call, then the further arguments that the caller derives
  from them.

  \<^item> \<open>Java_CoordinationState_setInitialState node initial_position new_value initial_accepted_config
    initial_committed_config\<close>: \<open>setInitialState\<close> with an initial state that has position
    \<open>initial_position\<close> (the caller contract makes it the zero position), the value \<open>new_value\<close>, and the given last accepted and last committed
    configurations.
  \<^item> \<open>Java_CoordinationState_handleStartJoin voter candidate new_term\<close>: \<open>handleStartJoin\<close> for a
    \<open>StartJoinRequest\<close> that makes \<open>voter\<close> vote for \<open>candidate\<close> in \<open>new_term\<close>.
  \<^item> \<open>Java_CoordinationState_handleJoin voter voter_role candidate join_term voter_position\<close>: \<open>handleJoin\<close> on
    \<open>candidate\<close> for the \<open>Join\<close> from \<open>voter\<close>, which was sent while it had role \<open>voter_role\<close>, in
    \<open>join_term\<close> with last accepted position \<open>voter_position\<close>.
  \<^item> \<open>Java_CoordinationState_handleClientValue leader new_term version new_value new_config previous_config\<close>:
    \<open>handleClientValue\<close> for the cluster state with the given term, version, \<open>new_value\<close>, last
    accepted configuration and last committed configuration.
  \<^item> \<open>Java_CoordinationState_handlePublishRequest node request new_value\<close>: \<open>handlePublishRequest\<close>.
  \<^item> \<open>Java_CoordinationState_handlePublishResponse voter voter_role leader position\<close>: \<open>handlePublishResponse\<close> on
    \<open>leader\<close> for the \<open>PublishResponse\<close> with position \<open>position\<close> from \<open>voter\<close>, which was sent
    while it had role \<open>voter_role\<close>.
  \<^item> \<open>Java_CoordinationState_handleCommit node leader position\<close>: \<open>handleCommit\<close> on \<open>node\<close> for the
    \<open>ApplyCommitRequest\<close> with position \<open>position\<close> from \<open>leader\<close>. The first commit of a
    coordinating-only node also replaces its persisted state (see \<open>replaced_on_disk_state\<close>).
  \<^item> \<open>Java_GatewayMetaState_start node new_role paths read_state\<close>: a restart of \<open>node\<close>, with a new ephemeral ID and the role
    \<open>new_role\<close>, in which \<open>CoordinationState\<close> is rebuilt from the persisted state \<open>read_state\<close> that was read from the data paths
    \<open>paths\<close>, which are then the active paths of the node. This may be a different set of paths from the one
    that the node had. The first start of a node finds nothing on any path and reads an empty on-disk state, which has the
    value \<open>initial_value\<close> and the zero position (see \<open>load_best_on_disk_state\<close>). A coordinating-only node writes
    nothing to the paths. Any other node writes \<open>read_state\<close> to every path, one at a time, before it starts: the restart of a node
    that has started is a write, made of the steps below, which can fail part way.
  \<^item> \<open>Java_Writer_prepareCommit action\<close>, \<open>Java_Writer_completeCommit action path\<close> and \<open>Java_Writer_completeCommit_fails action\<close>: the steps of a
    call \<open>action\<close> of a node that writes its persisted state to its data paths (\<open>Writer.commit\<close>): a call of a
    master-eligible node that writes its persisted state, the first commit of a coordinating-only node (which replaces its
    on-disk state), a write of the worker of a data node that changes its on-disk state, or the start of a node that is not
    coordinating-only (which writes the state that it read to the paths that it starts with). The
    writer prepares the commit on every path, which changes nothing that a restart reads, and then completes the commit on
    one path at a time, in any order. It keeps the paths that it has still to complete the commit on, each write removes
    one, and the call returns when there is none left. If completing a commit fails, after it has reached some paths and
    not others, the writer refuses every later write until the node restarts (\<open>Java_Writer_completeCommit_fails\<close>, see \<open>java_call\<close> for the
    change to Elasticsearch that this assumes). The node's other calls wait for a write that is in progress, but not
    for a write that has failed.
  \<^item> \<open>Java_Decommission node\<close>: the node is removed from the cluster for good. Whatever it has is gone,
    and it is never restarted.
  \<^item> \<open>Java_AsyncPersistedState_doRun_claim node\<close>, \<open>Java_AsyncPersistedState_doRun_setCurrentTerm node\<close> and \<open>Java_AsyncPersistedState_doRun_setLastAcceptedState node\<close>: the
    steps of one run of the worker of \<open>node\<close>'s \<open>AsyncPersistedState\<close> (\<open>doRun\<close>). It claims the
    queued term and state, under the mutex, and then writes the term and the state that it claimed.
\<close>

text \<open>
  \<open>VotingConfiguration.hasQuorum\<close> counts the configuration's nodes that have
  voted and checks that the count exceeds half the size of the configuration, rounded
  down (\<open>votedNodesCount > nodeIds.size() >> 1\<close>). This cannot overflow. Java sets are finite; the
  finiteness test only matters for an infinite configuration, which no finite set of votes
  satisfies, as for \<open>quorum\<close>. The election and publish quorums are those of the
  default \<open>ElectionStrategy\<close>, which adds no further constraints
  (\<open>satisfiesAdditionalQuorumConstraints\<close> holds).
\<close>

text \<open>
  \<^bold>\<open>Java.\<close> \<open>VotingConfiguration.hasQuorum\<close>
  (\<^url>\<open>https://github.com/elastic/elasticsearch/blob/be75010224a4bb68f3ef58f00851d4901fd6db0d/server/src/main/java/org/elasticsearch/cluster/coordination/CoordinationMetadata.java#L326\<close>),
  \<open>ElectionStrategy.isElectionQuorum\<close>
  (\<^url>\<open>https://github.com/elastic/elasticsearch/blob/be75010224a4bb68f3ef58f00851d4901fd6db0d/server/src/main/java/org/elasticsearch/cluster/coordination/ElectionStrategy.java#L52\<close>)
  and \<open>isPublishQuorum\<close>
  (\<^url>\<open>https://github.com/elastic/elasticsearch/blob/be75010224a4bb68f3ef58f00851d4901fd6db0d/server/src/main/java/org/elasticsearch/cluster/coordination/ElectionStrategy.java#L74\<close>),
  which \<open>CoordinationState.isElectionQuorum\<close> and \<open>isPublishQuorum\<close> call with its own state
  (\<^url>\<open>https://github.com/elastic/elasticsearch/blob/be75010224a4bb68f3ef58f00851d4901fd6db0d/server/src/main/java/org/elasticsearch/cluster/coordination/CoordinationState.java#L100\<close>).
\<close>

definition has_quorum :: "config \<Rightarrow> node set \<Rightarrow> bool" where
  "has_quorum configuration votes \<longleftrightarrow>
    finite (voting_nodes_of configuration)
    \<and> card (voting_nodes_of configuration) div 2 < card (voting_nodes_of configuration \<inter> votes)"

definition java_is_election_quorum :: "node_memory_state \<Rightarrow> node set \<Rightarrow> bool" where
  "java_is_election_quorum node_memory_state votes \<longleftrightarrow>
    has_quorum (last_committed_configuration node_memory_state) votes
    \<and> has_quorum (last_accepted_configuration node_memory_state) votes"

definition java_is_publish_quorum :: "node_memory_state \<Rightarrow> node set \<Rightarrow> bool" where
  "java_is_publish_quorum node_memory_state votes \<longleftrightarrow>
    has_quorum (last_committed_configuration node_memory_state) votes
    \<and> has_quorum (last_published_configuration node_memory_state) votes"

text \<open>
  A restart with the given new role. The node's in-memory state is read back from its on-disk state, whatever
  its role, and the on-disk state is not changed. The state is the initial value, and the zero position, if the
  persisted state is empty. The node has a new ephemeral ID, one more than its last.

  \<^bold>\<open>Coordinating-only nodes.\<close> \<open>createCoordinatingOnlyPersistedState\<close> loads the best on-disk state,
  writes an empty state to the paths only if it found none (so that a fresh node keeps its persistent node ID), and
  gives \<open>CoordinatingOnlyPersistedState\<close> the term and the version of what it read, so the term and the position of
  the last accepted state that a node that was master-eligible voted from are not lost. The class behaves as follows.

  \<^item> It starts from the term and the last accepted state of its persisted state, like any other node, and writes nothing
    when it starts.
  \<^item> The first time that it commits a state (\<open>markLastAcceptedStateAsCommitted\<close>), it replaces its persisted state once
    (\<open>replaced_on_disk_state\<close>, the \<open>stateForPersistence\<close> that it wrote at \<open>startupTerm\<close>). A commit is always ahead of
    the position that the node started with, because it only reaches an ephemeral ID that was sent the publication, and
    that publication was made after the node started (the Java assertion on \<open>stateForPersistence\<close>). The new on-disk state
    has the term and the position of the last accepted state that the node read at startup, an empty value and the
    stale marker in both configurations. The stale marker means that the persisted state can never be used to win an election.
  \<^item> It writes nothing after that (\<open>stateForPersistence\<close> is null), so its persisted state stays as that stale, empty state.

  The model remembers, in \<open>startup_persisted\<close>, the term and the position that it read for as long as
  \<open>stateForPersistence\<close> is not null, so the node replaces its persisted state only once. A node that is restarted from the
  replaced on-disk state, in any role, reads the stale configurations and the empty value, and so can never win an election from
  it. The model has no cluster UUID, so it does not follow the committed flag that Java sets on the replaced state when
  \<open>startupTerm\<close> is not zero.
\<close>


text \<open>
  The persisted state that a coordinating-only node leaves behind when it replaces its persisted state (see above): the term and
  the position of the persisted state that it started with, the initial value, and the stale marker as both
  configurations.
\<close>

text \<open>
  \<^bold>\<open>Java.\<close> \<open>CoordinatingOnlyPersistedState.markLastAcceptedStateAsCommitted\<close>
  (\<^url>\<open>https://github.com/elastic/elasticsearch/blob/be75010224a4bb68f3ef58f00851d4901fd6db0d/server/src/main/java/org/elasticsearch/gateway/GatewayMetaState.java#L424\<close>)
  writes the \<open>stateForPersistence\<close> that its constructor built
  (\<^url>\<open>https://github.com/elastic/elasticsearch/blob/be75010224a4bb68f3ef58f00851d4901fd6db0d/server/src/main/java/org/elasticsearch/gateway/GatewayMetaState.java#L391\<close>)
  with \<open>writeFullStateAndLegacyNodeMetadata\<close>
  (\<^url>\<open>https://github.com/elastic/elasticsearch/blob/be75010224a4bb68f3ef58f00851d4901fd6db0d/server/src/main/java/org/elasticsearch/gateway/PersistedClusterStateService.java#L284\<close>).
\<close>

definition replaced_on_disk_state :: "nat \<Rightarrow> position \<Rightarrow> on_disk_state" where
  "replaced_on_disk_state term position =
    \<lparr>
      on_disk_term                    = term,
      on_disk_position                = position,
      on_disk_value                   = initial_value,
      on_disk_accepted_configuration  = stale_config,
      on_disk_committed_configuration = stale_config
    \<rparr>"

text \<open>
  The only ways that a call changes the state. \<open>java_put\<close>: if the node is running (it has started, and is not starting up)
  and the condition holds the node's
  in-memory state is replaced and the messages are added to the messages set. Otherwise nothing
  changes: this is a call that \<open>CoordinationState\<close> rejects with a
  \<open>CoordinationStateRejectedException\<close>. A master-eligible node's persisted state writes through
  to the persisted state before the call returns: the persisted state is the new one, and its paths are written
  by the steps of the write that precede the return (\<open>Java_Writer_completeCommit\<close>), never by \<open>java_put\<close> itself. Each call below passes the conditions that it checks, which
  exclude the Java assertions. The caller contract states those assertions that constrain the
  caller. \<open>java_persist\<close> is a write to the persisted state of a node that is not master-eligible: a step of the
  worker of an \<open>AsyncPersistedState\<close>, or the replacement of the persisted state of a coordinating-only node (see
  \<open>replaced_on_disk_state\<close>). It changes the persisted state and the in-memory state, and adds no messages. Neither writes any path.
\<close>

definition java_put ::
  "java_state \<Rightarrow> node \<Rightarrow> bool \<Rightarrow> node_memory_state \<Rightarrow> message set \<Rightarrow> java_state" where
  "java_put state node condition new_node_memory_state new_messages =
    (if java_running state node \<and> condition
     then (java_set
               state
               node
               (if node_role new_node_memory_state = Master_Eligible
                then persisted_state_of new_node_memory_state
                else java_persisted_state state node)
               new_node_memory_state)
            \<lparr>java_messages := java_messages state \<union> new_messages\<rparr>
     else state)"

lemma java_put_changed:
  "java_put state node condition new_node_memory_state new_messages \<noteq> state \<Longrightarrow> java_running state node
                                                                              \<and> condition"
  by (cases "java_running state node \<and> condition") (simp_all add: java_put_def)

definition java_persist ::
  "java_state \<Rightarrow> node \<Rightarrow> bool \<Rightarrow> node_memory_state \<Rightarrow> on_disk_state \<Rightarrow> java_state" where
  "java_persist state node condition new_node_memory_state new_on_disk_state =
    (if java_running state node \<and> condition
     then java_set state node new_on_disk_state new_node_memory_state
     else state)"

lemma java_persist_changed:
  "java_persist state node condition new_node_memory_state new_on_disk_state \<noteq> state \<Longrightarrow>
    java_running state node \<and> condition"
  by (cases "java_running state node \<and> condition") (simp_all add: java_persist_def)

text \<open>
  \<^bold>\<open>The target of a write.\<close> \<open>java_write_target state result node\<close> is what the first step of a write that is not a start makes, if the call makes one: \<open>result\<close> is the state that the
  call returns, as computed from \<open>state\<close> (the hypothetical call, \<open>java_call_target\<close> below), and the answer is the persisted state that the write is making, or \<open>None\<close> if the call does
  not write the paths of the node. A master-eligible node writes whenever the call is a call that writes, and writes the persisted state that the call returns. A data node writes if the
  call changes the persisted state that it persists (a write of its worker), and writes that state. A coordinating-only node writes
  once: at its first commit, which replaces the persisted state that it started with (\<open>replaced_on_disk_state\<close>, see above) and forgets
  the term and the position that it started with (\<open>startup_persisted\<close> goes from \<open>Some (startup_term, startup_position)\<close> to \<open>None\<close>). The target of that write does not
  depend on the persisted state that the model stores for a coordinating-only node (\<open>paths_persisted_state\<close>), only on the memory of the node.
\<close>

definition java_write_target :: "java_state \<Rightarrow> java_state \<Rightarrow> node \<Rightarrow> on_disk_state option" where
  "java_write_target state result node =
    (case node_role (java_memory result node) of
       Master_Eligible \<Rightarrow> Some (java_persisted_state result node)
     | Data_Only \<Rightarrow> (if java_persisted_state result node \<noteq> java_persisted_state state node
                    then Some (java_persisted_state result node) else None)
     | Coordinating_Only \<Rightarrow>
         (case (startup_persisted (java_memory state node), startup_persisted (java_memory result node)) of
            (Some (startup_term, startup_position), None) \<Rightarrow> Some (replaced_on_disk_state startup_term startup_position)
          | _ \<Rightarrow> None))"

text \<open>
  Initially no node has started.
\<close>

definition java_initial :: "java_state" where
  "java_initial = \<lparr>java_node = (\<lambda>_. Never_Started), java_messages = {}\<rparr>"

text \<open>
  Each call, with the condition that it checks, the new state of the node that it updates and the
  messages that it returns. Persistence failures, external calls and scheduling are governed by
  the caller contract below. A vote is counted only if its sender is master-eligible, as in
  \<open>VoteCollection.addVote\<close>.
\<close>

text \<open>
  What the last step of a write does, given what the call does (\<open>called\<close>). Every write returns the call, except a start:
  the node has been starting up since the first step, so it only finishes starting (\<open>java_finish_start\<close>), which is the
  second half of the call that a start that does not write makes (see \<open>java_call\<close> below).
\<close>

definition java_completed :: "java_state \<Rightarrow> java_state \<Rightarrow> java_action \<Rightarrow> java_state" where
  "java_completed called state action =
    (case action of
       Java_GatewayMetaState_start node new_role paths read_state \<Rightarrow> java_finish_start
                                                                        state
                                                                        node
                                                                        new_role
                                                                        read_state
                                                                        paths
     | _ \<Rightarrow> called)"

fun java_call :: "java_state \<Rightarrow> java_action \<Rightarrow> java_state" where
  "java_call
       state
       (Java_CoordinationState_setInitialState
            node
            initial_position
            new_value
            initial_accepted_config
            initial_committed_config)
   =
    java_put
        state
        node
        (last_accepted_configuration (java_memory state node) = {})
        ((java_memory state node)\<lparr>
          last_accepted_position       := initial_position,
          last_accepted_value          := new_value,
          last_accepted_configuration  := initial_accepted_config,
          last_committed_configuration := initial_committed_config
        \<rparr>)
        {}"
| "java_call state (Java_CoordinationState_handleStartJoin voter candidate new_term) =
    (let voter_state = java_memory state voter
     in java_put
            state
            voter
            (current_term voter_state < new_term)
            (queue_term (voter_state\<lparr>
              current_term                   := new_term,
              join_votes                     := {},
              election_won                   := False,
              last_published_version         := 0,
              last_published_configuration   := last_accepted_configuration voter_state,
              publish_votes                  := {},
              started_join_since_last_reboot := True
            \<rparr>))
            {Join_Msg
                 voter
                 (node_role voter_state)
                 candidate
                 new_term
                 (last_accepted_position voter_state)})"

| "java_call state (Java_CoordinationState_handleJoin
                        voter
                        voter_role
                        candidate
                        join_term
                        voter_position)
   =
    (let candidate_state = java_memory state candidate;
         new_votes = (if voter_role = Master_Eligible
                      then insert voter (join_votes candidate_state)
                      else join_votes candidate_state);
         won = java_is_election_quorum candidate_state new_votes
     in java_put
            state
            candidate
            (join_term = current_term candidate_state
             \<and> started_join_since_last_reboot candidate_state
             \<and> voter_position \<le> last_accepted_position candidate_state
             \<and> last_accepted_configuration candidate_state \<noteq> {})
            (candidate_state\<lparr>
              join_votes             := new_votes,
              election_won           := won,
              last_published_version := (if won \<and> \<not> election_won candidate_state
                then position_version (last_accepted_position candidate_state)
                else last_published_version candidate_state)
            \<rparr>)
            {})"
| "java_call
       state
       (Java_CoordinationState_handleClientValue
            leader
            new_term
            version
            new_value
            new_config
            previous_config)
   =
    (let leader_state = java_memory state leader;
         request = \<lparr>
           publication_position        = \<lparr>position_term = new_term, position_version = version\<rparr>,
           publication_owner           = leader,
           publication_config          = new_config,
           publication_previous_config = previous_config
         \<rparr>
     in java_put
            state
            leader
            (election_won leader_state
             \<and> last_published_version leader_state = position_version (last_accepted_position leader_state)
             \<and> new_term = current_term leader_state
             \<and> last_published_version leader_state < version
             \<and> \<not> (new_config \<noteq> last_accepted_configuration leader_state
                  \<and> last_committed_configuration leader_state \<noteq> last_accepted_configuration leader_state)
             \<and> has_quorum new_config (join_votes leader_state))
            (leader_state\<lparr>
              last_published_version       := version,
              last_published_configuration := new_config,
              publish_votes                := {}
            \<rparr>)
            {Publish_Msg (address_of state leader) (address_of state destination) request new_value
             | destination. True})"
| "java_call state (Java_CoordinationState_handlePublishRequest node request new_value) =
    (let node_memory_state = java_memory state node
     in java_put
            state
            node
            (position_term (publication_position request) = current_term node_memory_state
             \<and> \<not> (position_term (publication_position request) = position_term (last_accepted_position node_memory_state)
                  \<and> position_version (publication_position request) \<le> position_version (last_accepted_position node_memory_state)))
            (queue_state (node_memory_state\<lparr>
              last_accepted_position       := publication_position request,
              last_accepted_value          := new_value,
              last_accepted_configuration  := publication_config request,
              last_committed_configuration := publication_previous_config request
            \<rparr>))
            {Response_Msg node (node_role node_memory_state) sender (publication_position request)
             | sender. Publish_Msg sender (address_of state node) request new_value \<in> java_messages state
               \<and> address_node sender = publication_owner request})"
| "java_call state (Java_CoordinationState_handlePublishResponse voter voter_role leader position) =
    (let leader_state = java_memory state leader;
         new_votes = (if voter_role = Master_Eligible
                      then insert voter (publish_votes leader_state)
                      else publish_votes leader_state)
     in java_put
            state
            leader
            (election_won leader_state \<and> position = last_published_position leader_state)
            (leader_state\<lparr>publish_votes := new_votes\<rparr>)
            (if java_is_publish_quorum leader_state new_votes
             then {Commit_Msg leader destination position
                   | destination.
                       \<exists>request payload. Publish_Msg
                                             (address_of state leader)
                                             destination
                                             request
                                             payload
                                            \<in> java_messages state
                                         \<and> publication_position request = position}
             else {}))"
(* A coordinating-only node replaces its persisted state at its first commit, whatever the position: there is no
   check that the position is ahead of the one that it started with, because it always is. The persisted state that it
   writes is the state that it started with, which is ahead of the persisted state (persisted_state_link). A commit only
   reaches the ephemeral ID that it was addressed to, the leader only addresses it to ephemeral IDs that it
   sent the publication to, and a publication is sent once, so the commit is for a publication that was sent
   after this ephemeral ID started, which is later than the state that the node read from its on-disk state. (The model
   does not prove this: nothing below depends on it. The replaced persisted state keeps the term and the position that the
   node started with, so it constrains the node's votes in the same way whether or not the commit is ahead.) *)
| "java_call state (Java_CoordinationState_handleCommit node leader position) =
    (let node_memory_state = java_memory state node;
         committed_memory_state = queue_state (node_memory_state\<lparr>
           last_committed_configuration := last_accepted_configuration node_memory_state
         \<rparr>);
         accepted = (position_term position = current_term node_memory_state
                     \<and> position = last_accepted_position node_memory_state)
     in case startup_persisted node_memory_state of
          Some (startup_term, startup_position) \<Rightarrow>
            if node_role node_memory_state = Coordinating_Only
            then java_persist
                     state
                     node
                     accepted
                     (committed_memory_state\<lparr>startup_persisted := None\<rparr>)
                     (replaced_on_disk_state startup_term startup_position)
            else java_put state node accepted committed_memory_state {}
        | None \<Rightarrow> java_put state node accepted committed_memory_state {})"
(* A node is started with the on-disk state that loadBestOnDiskState read from the paths that it is given: the action carries it,
   and the caller contract says that it is what was read (restart_contract). A node that is decommissioned does nothing.
   The call itself writes no path (java_start). What the start writes depends on the role.

   A coordinating-only node writes nothing: CoordinatingOnlyPersistedState keeps the state that it read in memory and
   writes the paths only at its first commit (see replaced_on_disk_state). So its start leaves the persisted state and the
   abstract node where they were (java_finish_start passes the persisted state, not the on-disk state that was read, to
   java_start), and the first commit is where they move. (Java also writes an empty state to the paths if it
   found none, so that a fresh node keeps its persistent node ID, which changes nothing that a restart reads, since an
   empty state and no state are read in the same way.)

   Any other node creates a LucenePersistedState, whose constructor writes the state that it read to every path, one path
   at a time, and the node is not running until it has written them all. A node that has already started does this in the
   steps of a write (Java_Writer_prepareCommit, Java_Writer_completeCommit and Java_Writer_completeCommit_fails), with the paths
   that it is started with as the paths that the writer has still to reach (writer_paths): each step writes one path.
   The first step (Java_Writer_prepareCommit) is the restart of the process, so it makes the node Starting (java_to_starting): its
   previous incarnation, with its in-memory state, is gone, and the node is not running, which is to say that none of its calls
   does anything (java_put and java_persist), because the transport does not deliver to it and the Coordinator has not started.
   What it keeps is what its paths hold and the on-disk state that its previous incarnation persisted. It also has its new ephemeral ID,
   which Java makes before it writes anything, so this first step bumps it (and a restart that interrupts the start bumps it
   again): its address is the new one from then on, but nothing is handled at it until the node runs. The last write (java_completed)
   is the second half: the node finishes starting (java_finish_start), and is Started, with the in-memory state that it read and
   the ephemeral ID that it already has. A start that has nothing to write, that of a coordinating-only node or of a node that has never
   started, is these two steps one straight after the other, which is what java_call does. If a write fails, then the start throws, the
   node stays Starting, and does nothing until it is started again: the paths that were reached hold the on-disk state that was read, and the
   others hold what they held. A node that has never started reads an empty on-disk state, and its start writes nothing, for the same reason
   as the empty state of a coordinating-only node: a failure while writing an empty state to some paths leaves them as good as
   empty. (The contract of a restart accounts for this: such a node has recorded no path until its first write, and any
   paths do, see restart_paths_ok. A start that does not write records the paths that it is given only in this case.) *)
| "java_call state (Java_GatewayMetaState_start node new_role paths read_state) =
    (if java_decommissioned state node
     then state
     else java_finish_start
              (java_to_starting
                   state
                   node
                   (Java_GatewayMetaState_start node new_role paths read_state)
                   paths)
              node
              new_role
              read_state
              paths)"
(* A call of a master-eligible node that writes its persisted state to the data paths (write_action) is made of
   several steps. The writer prepares its commit on every path, which writes nothing that a restart reads: if it
   fails then the call throws an exception, nothing has changed on disk, and the node carries on, so the model
   does not follow it. Java_Writer_prepareCommit is the point after which the call is committing. The writer then
   completes the commit on the paths one at a time (Java_Writer_completeCommit), and the model lets it take them in any order.
   Like the writer, it keeps the paths that it has still to write (java_remaining): it starts with the active paths of
   the node, and each write takes one out. The paths of a write are never empty: the paths of a start are the paths that it is
   given, which the caller contract requires to be non-empty (paths <> {} in restart_contract), and the paths of any other
   write are the active paths of the node, of which a node that has started has at least one (recorded_ok), so the first step
   has no case for a write with nothing to write. It also keeps the persisted state that it is writing, the target, which is the persisted state that
   the call persists (the persisted state of the call, computed by the first step, before anything has been written): every step
   writes this stored on-disk state to its path, and does not compute it again. When none is left the call returns, and does what the call
   does, which includes the messages that it returns, and the persisted state that the node persists becomes the target. Nothing checks what the paths hold: that every path has been
   written is what an empty set of remaining paths says. The last step also sets the recorded paths of the node
   (paths_recorded) to the paths of the write (writer_paths): the active paths of the node, or the paths that a start is
   given. Every one of them holds the target by then, which is not a condition of the step but a fact about every reachable
   state (writer_progress_ok in Caller_Contract: the paths of a write that are not remaining hold its target). While the call is writing it holds the mutex, and the node does nothing
   else. The node's persisted state, and its in-memory state do not change until
   the call returns (so the target is the persisted state that the call computes when it returns: writer_target_ok in Caller_Contract
   says this of every reachable state). The call is only a call of the node that the paths belong to and that changes its state.

   WHETHER THE FIRST STEP WRITES, AND TO WHAT, is decided by java_write_target (above), not by comparing the persisted state that the hypothetical call returns with the
   current one: a master-eligible node writes whenever the call is a write_action, a data node (its worker) writes the persisted state that the call returns if
   that changes the persisted state that it persists, and a coordinating-only node writes replaced_on_disk_state startup_term startup_position exactly when the call takes its
   startup_persisted from Some (startup_term, startup_position) to None (its first commit), and otherwise does not write. In Java the first commit of a
   CoordinatingOnlyPersistedState always writes its stateForPersistence, so a first commit whose replaced state equals the persisted state is a write here too (an earlier
   version of the model saw no write, because it compared persisted states). The target of a coordinating-only node no longer reads the stored persisted state
   (paths_persisted_state).

   THE STORED PERSISTED STATE OF A NODE THAT IS STARTING OR COORDINATING-ONLY. The persisted state of a node that is running and master-eligible or
   data is in memory, and no step of a write changes it. The persisted state of a node that is starting up, or running as a coordinating-only
   node, is the stored persisted state (java_persisted_state), which is bookkeeping of the model for what the paths guarantee a restart that is given
   the recorded paths: the model does not follow what Java has in memory for these nodes (a coordinating-only node keeps in memory the state
   that it read; a node that is starting holds the state that its start read, fixed while the start writes, starting_memory in Node_State). A step of a write that is not the last writes one path, which can raise what every recorded
   path holds, so it also sets the stored persisted state of such a node to what the recorded paths now guarantee (java_with_guarantee, in
   Data_Paths: guarantee_state of the copies of the recorded paths after the write). For any other node it changes nothing. The last step needs no
   such update: the target is then what every path of the write holds and the paths of the write become the recorded paths, so for a
   coordinating-only node the persisted state that it stores is the guarantee, and a node that finishes starting stores nothing. The abstract
   node catches up with the stored persisted state silently (Refinement). The first step of a start (java_to_starting) sets it too, to the guarantee state of the recorded paths of the node that it makes starting up, and so does a start that writes nothing (the persisted state of such a node rises from the persisted state of the incarnation that it replaces, in memory, to what its recorded paths guarantee, which is ahead of it). No behaviour of Java changes.

   If completing a commit fails then the writer throws an IOError, having written some paths and not others
   (Java_Writer_completeCommit_fails). The call does not return, so it persists nothing and sends no message, and its in-memory
   state does not change.

   THE CHANGE TO ELASTICSEARCH THAT THIS ASSUMES. Today nothing makes the node stop at once: the IOError
   unwinds the stack of the thread, which releases the mutex, and the thread halts the JVM only when the
   error reaches its uncaught-exception handler, which may be later, or never if something catches
   Throwable on the way (ExceptionsHelper.maybeDieOnAnotherThread exists for this reason). And
   LucenePersistedState.getWriterSafe replaces a closed writer with a new one, so another call can write the
   next state to every path in that time, and the full rewrite that follows (writeNextStateFully) hides what
   the failed write left. The model instead has the writer remember the Error, as a field that is set where
   completeCommit throws (and where Lucene reports a tragic event), and rethrow that same Error from every
   later operation of the writer, including prepareCommit and the writes of a new writer: getWriterSafe must not
   replace a writer that failed this way. Only this failure has to poison the writer: a failure to prepare a
   commit writes nothing and can keep being recovered from by the next full write. So, after Java_Writer_completeCommit_fails, no
   call writes any path until the node restarts, which is a flag that Java_Writer_completeCommit
   respects, and that a restart clears (java_start). Nothing is lost by letting the node go on, as it does in
   Java, until it halts. Its calls that do not write change its in-memory state and its messages, but
   not its paths (java_set), and a restart does not read memory.

   A restart is possible at any time, including while a write is pending or after it has failed (Java_GatewayMetaState_start): it
   drops the write, and reads the paths that it is given. A path that the write had reached holds the on-disk state that the
   write was making, which is an on-disk state that a restart may read (ahead_ok), and the abstract node catches up with it
   if it does, as it does with the on-disk state of a node that is not master-eligible. The model does not replay the
   call. A restart that is itself a write is dropped in the same way by the next restart: a node that is Starting is
   not running, so unlike a failed write of a node that is running, it does not go on with its calls. *)
| "java_call state (Java_Writer_prepareCommit action) =
    (let node = action_node action;
         target = java_write_target state (java_call state action) node
     in if write_action action
           \<and> java_started state node
           \<and> (is_start action
              \<or> (java_pending state node = None
                 \<and> target \<noteq> None
                 \<and> java_call state action \<noteq> state))
        then (if is_start action
              then java_to_starting state node action (writer_paths state action)
              else java_with_write
                       state
                       node
                       (Some (action, the target))
                       (writer_paths state action)
                       False)
        else state)"
| "java_call state (Java_Writer_completeCommit action path) =
    (let node = action_node action;
         completed = java_completed (java_call state action) state action;
         target = the (java_target state node)
     in if java_pending state node = Some action
           \<and> \<not> java_failed state node
           \<and> path \<in> java_remaining state node
        then (if java_remaining state node = {path}
              then java_with_recorded
                       (java_with_copies
                            (java_with_write
                                 (java_with_persisted_state completed node target)
                                 node
                                 None
                                 {}
                                 False)
                            node
                            ((java_copies completed node)(path := Some target)))
                       node
                       (writer_paths state action)
              else java_with_guarantee
                       (java_with_write
                            (java_with_copies
                                 state
                                 node
                                 ((java_copies state node)(path := Some target)))
                            node
                            (Some (action, target))
                            (java_remaining state node - {path})
                            False)
                       node)
        else state)"
| "java_call state (Java_Writer_completeCommit_fails action) =
    (let node = action_node action
     in if java_pending state node = Some action \<and> \<not> java_failed state node
        then java_with_write state node (java_writing state node) (java_remaining state node) True
        else state)"
| "java_call state (Java_Decommission node) = state\<lparr>java_node := (java_node state)(node := Decommissioned)\<rparr>"
(* The worker of an AsyncPersistedState runs one task (doRun) at a time, on a single thread. The task
   claims the queued term and the queued state together, under the mutex, which clears the flags
   and reads the current term and last accepted state (Java_AsyncPersistedState_doRun_claim). Then it writes the term
   that it claimed, and then the state that it claimed (Java_AsyncPersistedState_doRun_setCurrentTerm and Java_AsyncPersistedState_doRun_setLastAcceptedState),
   without the mutex, so the node moves on in the meantime, and the next call that queues a write
   schedules the next task. It writes what it claimed, even if the node has moved on since.

   A task writes the term before the state. This is what keeps the term on disk from falling below
   the term of the position on disk. Nothing else restricts when the state is written. In
   particular the term on disk may already have moved beyond the term of the position that is
   written, for a node that accepted a publication and then joined a later term before its worker
   ran. The abstract model has no transition for that write, which is why the link treats the
   acceptances of a node that is not master-eligible as invisible until its next restart (see
   Link.thy).

   Scheduling. setCurrentTerm and setLastAcceptedState schedule a task only when they set a flag
   while the other flag is clear, that is, when no write was queued before. The executor has one
   thread and room for one waiting task (createAsyncPersistedStateExecutor). Only a task's claim
   clears the flags, so a task is waiting exactly when at least one flag is set, and there is never
   a second waiting task: a call that sets a flag while the other is set joins the waiting task, and
   a call that sets a flag after a claim schedules the next task, which waits for the running one
   to finish its writes. A waiting task therefore never finds both flags clear, and the executor
   never rejects a task (apart from at shutdown, which a restart models by dropping the claims).
   This is why Java_AsyncPersistedState_doRun_claim needs no state of its own for the scheduler: its guard, that a
   flag is set and that the previous task has written everything that it claimed (so its claims
   are clear), says that a task is waiting and that the thread is free.

   When a write of the worker completes, the in-memory state of the LucenePersistedState that it writes through (the field
   completed_persisted_state of the memory) becomes the persisted state that it has written, together with the persisted state that
   the node persists: LucenePersistedState assigns its currentTerm and lastAcceptedState only after the write succeeded.

   The worker's writes to the data paths are made of steps, like those of a master-eligible node (see Java_Writer_prepareCommit),
   but the node goes on with its other calls while a worker writes, because the worker does not hold the mutex. A write
   of the worker can fail part way through, as one of a master-eligible node can: the worker logs the exception and the
   task ends without writing what it still has to write, and the writer (the same Writer of
   LucenePersistedState) is poisoned as described there, so nothing writes the paths of the node until it restarts. *)
| "java_call state (Java_AsyncPersistedState_doRun_claim node) =
    (let node_memory_state = java_memory state node
     in java_put
            state
            node
            (node_role node_memory_state = Data_Only
             \<and> claimed_term node_memory_state = None
             \<and> claimed_state node_memory_state = None
             \<and> (new_current_term_queued node_memory_state \<or> new_state_queued node_memory_state))
            (node_memory_state\<lparr>
              new_current_term_queued := False,
              new_state_queued        := False,
              claimed_term            := (if new_current_term_queued node_memory_state then Some (current_term node_memory_state) else None),
              claimed_state           := (if new_state_queued node_memory_state
                                          then Some (last_accepted_position node_memory_state, last_accepted_value node_memory_state)
                                          else None)
            \<rparr>)
            {})"
| "java_call state (Java_AsyncPersistedState_doRun_setCurrentTerm node) =
    (let node_memory_state = java_memory state node
     in java_persist
            state
            node
            (node_role node_memory_state = Data_Only \<and> claimed_term node_memory_state \<noteq> None)
            (node_memory_state\<lparr>
              claimed_term              := None,
              completed_persisted_state := Some ((java_persisted_state state node)\<lparr>on_disk_term := the (claimed_term node_memory_state)\<rparr>)
            \<rparr>)
            ((java_persisted_state state node)\<lparr>on_disk_term := the (claimed_term node_memory_state)\<rparr>))"
| "java_call state (Java_AsyncPersistedState_doRun_setLastAcceptedState node) =
    (let node_memory_state = java_memory state node
     in java_persist
            state
            node
            (node_role node_memory_state = Data_Only
             \<and> claimed_term node_memory_state = None
             \<and> claimed_state node_memory_state \<noteq> None)
            (node_memory_state\<lparr>
              claimed_state             := None,
              completed_persisted_state := Some ((java_persisted_state state node)\<lparr>
                on_disk_position                := fst (the (claimed_state node_memory_state)),
                on_disk_value                   := snd (the (claimed_state node_memory_state)),
                on_disk_accepted_configuration  := stale_config,
                on_disk_committed_configuration := stale_config
              \<rparr>)
            \<rparr>)
            ((java_persisted_state state node)\<lparr>
              on_disk_position                := fst (the (claimed_state node_memory_state)),
              on_disk_value                   := snd (the (claimed_state node_memory_state)),
              on_disk_accepted_configuration  := stale_config,
              on_disk_committed_configuration := stale_config
            \<rparr>))"

text \<open>
  The call that a node was writing returns (\<open>Writer.commit\<close> has completed the commit on every path): it does what the
  call does, and the node is no longer writing.
\<close>

definition java_complete :: "java_state \<Rightarrow> java_action \<Rightarrow> java_state" where
  "java_complete state action = java_completed (java_call state action) state action"

lemma java_completed_call[simp]: "java_completed (java_call state action) state action = java_complete state action"
  by (simp add: java_complete_def)

lemma java_complete_nonstart: "\<not> is_start action \<Longrightarrow> java_complete state action = java_call state action"
  by (cases action) (simp_all add: java_complete_def java_completed_def)

lemma java_complete_start:
  "java_complete state (Java_GatewayMetaState_start node new_role paths read_state)
   = java_start
         state
         node
         (if new_role = Coordinating_Only then java_persisted_state state node else read_state)
         ((memory_of_persisted_state new_role read_state)\<lparr>ephemeral_id := java_ephemeral_id state node\<rparr>)
         paths
         (if new_role = Coordinating_Only then java_recorded state node else paths)"
  by (simp add: java_complete_def java_completed_def java_finish_start_def)

lemma java_complete_messages[simp]: "java_messages (java_complete state action) = java_messages (java_call state action)"
proof (cases "is_start action")
  case True
  then show ?thesis
    by (cases action) (simp_all add: java_complete_start)
next
  case False
  then show ?thesis by (simp add: java_complete_nonstart)
qed

text \<open>
  The target of the write that the call \<open>action\<close> would make in \<open>state\<close> (\<open>None\<close> if it makes none). The caller contract and the first step of a write (\<open>Java_Writer_prepareCommit\<close>) use it, and no
  longer compare the persisted state that the call returns with the current one.
\<close>

abbreviation java_call_target :: "java_state \<Rightarrow> java_action \<Rightarrow> on_disk_state option" where
  "java_call_target state action \<equiv> java_write_target
                                       state
                                       (java_call state action)
                                       (action_node action)"

definition java_return :: "java_state \<Rightarrow> java_action \<Rightarrow> java_state" where
  "java_return state action
   = java_with_write (java_complete state action) (action_node action) None {} False"

end
