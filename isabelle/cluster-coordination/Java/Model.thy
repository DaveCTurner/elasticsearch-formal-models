theory Model
  imports Data_Paths
begin

section \<open>Method-boundary model of CoordinationState.java\<close>

text \<open>
  \<^bold>\<open>Reading guide.\<close> This theory is the transcription of the Java code, to be read from the top against it. It
  comes first in the session as far as a reader is concerned: the theories that it imports hold what it needs, and
  the ones that import it hold the proofs.

  \<^item> \<open>Base\<close>: the records for what the Java objects hold, with the names of their fields, and the messages.
  \<^item> \<open>Node_State\<close>: the state of every node, and the plumbing that updates it. Not Java code.
  \<^item> \<open>Data_Paths\<close>: what the data paths of a node hold, and what a restart reads from them
    (\<open>loadBestOnDiskState\<close>).
  \<^item> This theory, in this order: the actions, one for each Java method that the model follows; the quorum functions;
    the writes of the persisted state; the coordinating-only node's replacement of its disk; the start of a node
    (\<open>GatewayMetaState.start\<close>); then \<open>java_call\<close>, which has one case for each action; and the caller contract.
  \<^item> \<open>Link\<close>, \<open>Copies\<close>, \<open>Simulation\<close>, \<open>Refinement\<close> and \<open>Safety\<close> prove that these calls satisfy the
    abstract model of the protocol.

  The model follows \<open>CoordinationState.java\<close> at the boundaries of its method
  calls, each of which is assumed to run to completion without interleaving. A node is not started,
  started or decommissioned (\<open>node_lifecycle\<close>). A started node has two states.

  \<^item> \<open>java_memory\<close> is its in-memory state: its \<open>CoordinationState\<close> and the \<open>PersistedState\<close> that
    this state reads and writes (see \<open>Base\<close>). A vote collection is
    represented by the node IDs that it contains. The \<open>Join\<close> objects that it also stores, and the
    boolean results of \<open>addVote\<close> and \<open>handleJoin\<close>, do not affect the protocol state.
  \<^item> \<open>java_disk\<close> is what the node has written to disk. A master-eligible node uses a
    \<open>LucenePersistedState\<close>, which writes every change to disk before it returns. A data node
    that is not master-eligible uses an \<open>AsyncPersistedState\<close>, whose worker writes the term and
    the last accepted state later. A coordinating-only node uses a \<open>CoordinatingOnlyPersistedState\<close>,
    which starts from what its disk holds, writes nothing until it first commits a state, and then replaces
    its disk once (see \<open>replaced_disk\<close>). A restart reads the state back from disk.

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
  \<^item> \<open>copies_ok\<close>, \<open>ahead_ok\<close>, \<open>ahead_any\<close>, \<open>ahead_base\<close>, \<open>disk_step\<close>, \<open>stale_step\<close>, \<open>published_pair\<close> and
    \<open>claim_pair\<close> (in \<open>Data_Paths\<close>) describe what the paths of a node can hold. They are proved to hold in every
    reachable state (\<open>Copies\<close>), so the only contract of a restart is \<open>restart_paths_ok\<close>.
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
    \<open>initial_position\<close>, the value \<open>new_value\<close>, and the given last accepted and last committed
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
    coordinating-only node also replaces its disk (see \<open>replaced_disk\<close>).
  \<^item> \<open>Java_GatewayMetaState_start node new_role paths\<close>: a restart of \<open>node\<close>, with a new ephemeral ID and the role
    \<open>new_role\<close>, in which \<open>CoordinationState\<close> is rebuilt from the persisted state that is read from the data paths
    \<open>paths\<close>, which are then the active paths of the node. This may be a different set of paths from the one
    that the node had. The first start of a node finds nothing on any path and reads an empty disk, which has the
    value \<open>initial_value\<close> and the zero position (see \<open>load_best_on_disk_state\<close>).
  \<^item> \<open>Java_Writer_prepareCommit action\<close>, \<open>Java_Writer_completeCommit action path\<close> and \<open>Java_Writer_completeCommit_fails action\<close>: the steps of a
    call \<open>action\<close> of a node that writes its persisted state to its data paths (\<open>Writer.commit\<close>): a call of a
    master-eligible node that writes its persisted state, the first commit of a coordinating-only node (which replaces its
    disk), or a write of the worker of a data node that changes its disk. The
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
  A restart with the given new role. The node's in-memory state is read back from its disk, whatever
  its role, and the disk is not changed. The state is the initial value, and the zero position, if the
  disk is empty. The node has a new ephemeral ID, one more than its last.

  \<^bold>\<open>Coordinating-only nodes.\<close> \<open>createCoordinatingOnlyPersistedState\<close> loads the best on-disk state,
  writes an empty state to the paths only if it found none (so that a fresh node keeps its persistent node ID), and
  gives \<open>CoordinatingOnlyPersistedState\<close> the term and the version of what it read, so the term and the position of
  the last accepted state that a node that was master-eligible voted from are not lost. The class behaves as follows.

  \<^item> It starts from the term and the last accepted state of its disk, like any other node, and writes nothing
    when it starts.
  \<^item> The first time that it commits a state (\<open>markLastAcceptedStateAsCommitted\<close>), it replaces its disk once
    (\<open>replaced_disk\<close>, the \<open>stateForPersistence\<close> that it wrote at \<open>startupTerm\<close>). A commit is always ahead of
    the position that the node started with, because it only reaches an ephemeral ID that was sent the publication, and
    that publication was made after the node started (the Java assertion on \<open>stateForPersistence\<close>). The new disk
    has the term and the position of the last accepted state that the node read at startup, an empty value and the
    stale marker in both configurations. The stale marker means that the disk can never be used to win an election.
  \<^item> It writes nothing after that (\<open>stateForPersistence\<close> is null), so its disk stays as that stale, empty state.

  The model remembers, in \<open>startup_persisted\<close>, the term and the position that it read for as long as
  \<open>stateForPersistence\<close> is not null, so the node replaces its disk only once. A node that is restarted from the
  replaced disk, in any role, reads the stale configurations and the empty value, and so can never win an election from
  it. The model has no cluster UUID, so it does not follow the committed flag that Java sets on the replaced state when
  \<open>startupTerm\<close> is not zero.
\<close>


text \<open>
  The disk that a coordinating-only node leaves behind when it replaces its disk (see above): the term and
  the position of the disk that it started with, the initial value, and the stale marker as both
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

definition replaced_disk :: "nat \<Rightarrow> position \<Rightarrow> on_disk_state" where
  "replaced_disk term position =
    \<lparr>
      disk_term                    = term,
      disk_position                = position,
      disk_value                   = initial_value,
      disk_accepted_configuration  = stale_config,
      disk_committed_configuration = stale_config
    \<rparr>"

text \<open>
  The in-memory state that a node has just after it reads its disk. Its ephemeral ID is a placeholder:
  \<open>Java_GatewayMetaState_start\<close> gives the node its new one.
\<close>

definition memory_of_disk :: "role \<Rightarrow> on_disk_state \<Rightarrow> node_memory_state" where
  "memory_of_disk new_role on_disk_state =
    \<lparr>
      current_term                   = disk_term on_disk_state,
      last_accepted_position         = disk_position on_disk_state,
      last_accepted_value            = disk_value on_disk_state,
      last_accepted_configuration    = disk_accepted_configuration on_disk_state,
      last_committed_configuration   = disk_committed_configuration on_disk_state,
      join_votes                     = {},
      started_join_since_last_reboot = False,
      election_won                   = False,
      last_published_version         = 0,
      last_published_configuration   = disk_accepted_configuration on_disk_state,
      publish_votes                  = {},
      node_role                      = new_role,
      new_current_term_queued                    = False,
      new_state_queued                   = False,
      claimed_term                   = None,
      claimed_state                  = None,
      startup_persisted              = (if new_role = Coordinating_Only
                                        then Some (disk_term on_disk_state, disk_position on_disk_state)
                                        else None),
      ephemeral_id                   = 0
    \<rparr>"

text \<open>
  The only ways that a call changes the state. \<open>java_put\<close>: if the node has started and the condition holds the node's
  in-memory state is replaced and the messages are added to the messages set. Otherwise nothing
  changes: this is a call that \<open>CoordinationState\<close> rejects with a
  \<open>CoordinationStateRejectedException\<close>. A master-eligible node's persisted state writes through
  to the disk before the call returns. Each call below passes the conditions that it checks, which
  exclude the Java assertions. The caller contract states those assertions that constrain the
  caller. \<open>java_persist\<close> is a write to the disk of a node that is not master-eligible: a step of the
  worker of an \<open>AsyncPersistedState\<close>, or the replacement of the disk of a coordinating-only node (see
  \<open>replaced_disk\<close>). It changes the disk and the in-memory state, and adds no messages.
\<close>

definition java_put ::
  "java_state \<Rightarrow> node \<Rightarrow> bool \<Rightarrow> node_memory_state \<Rightarrow> message set \<Rightarrow> java_state" where
  "java_put state node condition new_node_memory_state new_messages =
    (if java_started state node \<and> condition
     then (java_set
               state
               node
               (if node_role new_node_memory_state = Master_Eligible
                then disk_of new_node_memory_state
                else java_disk state node)
               new_node_memory_state)
            \<lparr>java_messages := java_messages state \<union> new_messages\<rparr>
     else state)"

lemma java_put_changed:
  "java_put state node condition new_node_memory_state new_messages \<noteq> state \<Longrightarrow> java_started state node
                                                                              \<and> condition"
  by (cases "java_started state node \<and> condition") (simp_all add: java_put_def)

definition java_persist ::
  "java_state \<Rightarrow> node \<Rightarrow> bool \<Rightarrow> node_memory_state \<Rightarrow> on_disk_state \<Rightarrow> java_state" where
  "java_persist state node condition new_node_memory_state new_on_disk_state =
    (if java_started state node \<and> condition
     then java_set state node new_on_disk_state new_node_memory_state
     else state)"

lemma java_persist_changed:
  "java_persist state node condition new_node_memory_state new_on_disk_state \<noteq> state \<Longrightarrow>
    java_started state node \<and> condition"
  by (cases "java_started state node \<and> condition") (simp_all add: java_persist_def)

text \<open>
  The node that a call is made on. A call changes only the state of this node, apart from the messages.
  \<open>write_action action\<close> says that the call \<open>action\<close> is one of the calls of \<open>CoordinationState\<close> that write the
  persisted state of a master-eligible node, through its \<open>LucenePersistedState\<close>, to every path: the bootstrap,
  a vote, the acceptance of a publication, and the commit. A write of the worker of an \<open>AsyncPersistedState\<close> can
  also fail part way, but the model does not follow it.
\<close>

fun action_node :: "java_action \<Rightarrow> node" where
  "action_node (Java_CoordinationState_setInitialState
                    node
                    initial_position
                    new_value
                    initial_accepted_config
                    initial_committed_config)
   =
    node"
| "action_node (Java_CoordinationState_handleStartJoin voter candidate new_term) = voter"
| "action_node (Java_CoordinationState_handleJoin voter voter_role candidate join_term voter_position) = candidate"
| "action_node (Java_CoordinationState_handleClientValue
                    leader
                    new_term
                    version
                    new_value
                    new_config
                    previous_config)
   =
    leader"
| "action_node (Java_CoordinationState_handlePublishRequest node request new_value) = node"
| "action_node (Java_CoordinationState_handlePublishResponse voter voter_role leader position) = leader"
| "action_node (Java_CoordinationState_handleCommit node leader position) = node"
| "action_node (Java_GatewayMetaState_start node new_role paths) = node"
| "action_node (Java_Writer_prepareCommit action) = action_node action"
| "action_node (Java_Writer_completeCommit action path) = action_node action"
| "action_node (Java_Writer_completeCommit_fails action) = action_node action"
| "action_node (Java_Decommission node) = node"
| "action_node (Java_AsyncPersistedState_doRun_claim node) = node"
| "action_node (Java_AsyncPersistedState_doRun_setCurrentTerm node) = node"
| "action_node (Java_AsyncPersistedState_doRun_setLastAcceptedState node) = node"

fun write_action :: "java_action \<Rightarrow> bool" where
  "write_action
       (Java_CoordinationState_setInitialState
            node
            initial_position
            new_value
            initial_accepted_config
            initial_committed_config)
   =
    True"
| "write_action (Java_CoordinationState_handleStartJoin voter candidate new_term) = True"
| "write_action (Java_CoordinationState_handlePublishRequest node request new_value) = True"
| "write_action (Java_CoordinationState_handleCommit node leader position) = True"
| "write_action (Java_AsyncPersistedState_doRun_setCurrentTerm node) = True"
| "write_action (Java_AsyncPersistedState_doRun_setLastAcceptedState node) = True"
| "write_action action = False"

text \<open>
  The calls of the worker of an \<open>AsyncPersistedState\<close> that write to the data paths. The worker does not hold the mutex
  that the other calls of the node hold, so the node's other calls go on while it is writing.
\<close>

fun worker_action :: "java_action \<Rightarrow> bool" where
  "worker_action (Java_AsyncPersistedState_doRun_setCurrentTerm node) = True"
| "worker_action (Java_AsyncPersistedState_doRun_setLastAcceptedState node) = True"
| "worker_action action = False"

text \<open>
  \<open>write_step action\<close> says that \<open>action\<close> is a step of a write, or a restart in the middle of one. Every other action is
  a call that does everything it does in one step.
\<close>

fun write_step :: "java_action \<Rightarrow> bool" where
  "write_step (Java_Writer_prepareCommit action) = True"
| "write_step (Java_Writer_completeCommit action path) = True"
| "write_step (Java_Writer_completeCommit_fails action) = True"
| "write_step action = False"

lemma write_step_cases:
  assumes "write_step action"
  obtains (Java_Writer_prepareCommit) inner where "action = Java_Writer_prepareCommit inner"
  | (Java_Writer_completeCommit) inner path where "action = Java_Writer_completeCommit inner path"
  | (Java_Writer_completeCommit_fails) inner where "action = Java_Writer_completeCommit_fails inner"
  using assms by (cases action) simp_all

lemma java_pending_started: "java_pending state node \<noteq> None \<Longrightarrow> java_started state node"
  by (cases "java_node state node") (simp_all add: java_pending_def java_started_def)

text \<open>
  A restart reads the paths that it is given (see \<open>load_best_on_disk_state\<close>) and writes what it read to every one of them,
  which become the node's active paths. A node that cannot start, because it is decommissioned or because the
  paths are inconsistent, does nothing.
\<close>

definition java_restart :: "java_state \<Rightarrow> node \<Rightarrow> role \<Rightarrow> data_path set \<Rightarrow> java_state" where
  "java_restart state node new_role paths =
    (if java_decommissioned state node \<or> \<not> (\<exists>disk. load_best_on_disk_state (java_copies state node) paths disk)
     then state
     else
       let old_disk = best_on_disk_state (java_copies state node) paths
       in java_start
              state
              node
              old_disk
              ((memory_of_disk new_role old_disk)\<lparr>ephemeral_id := Suc (ephemeral_id (java_memory state node))\<rparr>)
              paths)"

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

| "java_call state (Java_CoordinationState_handleJoin voter voter_role candidate join_term voter_position) =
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
       (Java_CoordinationState_handleClientValue leader new_term version new_value new_config previous_config)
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
(* A coordinating-only node replaces its disk at its first commit, whatever the position: there is no
   check that the position is ahead of the one that it started with, because it always is. A commit only
   reaches the ephemeral ID that it was addressed to, the leader only addresses it to ephemeral IDs that it
   sent the publication to, and a publication is sent once, so the commit is for a publication that was sent
   after this ephemeral ID started, which is later than the state that the node read from its disk. (The model
   does not prove this: nothing below depends on it. The replaced disk keeps the term and the position that the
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
                     (replaced_disk startup_term startup_position)
            else java_put state node accepted committed_memory_state {}
        | None \<Rightarrow> java_put state node accepted committed_memory_state {})"
| "java_call state (Java_GatewayMetaState_start node new_role paths) = java_restart state node new_role paths"
(* A call of a master-eligible node that writes its persisted state to the data paths (write_action) is made of
   several steps. The writer prepares its commit on every path, which writes nothing that a restart reads: if it
   fails then the call throws an exception, nothing has changed on disk, and the node carries on, so the model
   does not follow it. Java_Writer_prepareCommit is the point after which the call is committing. The writer then
   completes the commit on the paths one at a time (Java_Writer_completeCommit), and the model lets it take them in any order.
   Like the writer, it keeps the paths that it has still to write (java_remaining): it starts with the active paths of
   the node, and each write takes one out. When none is left the call returns, and does what the call
   does, which includes the messages that it returns. Nothing checks what the paths hold: that every path has been
   written is what an empty set of remaining paths says. While the call is writing it holds the mutex, and the node does nothing
   else. The node's disk, which is the one that it has acknowledged, and its in-memory state do not change until
   the call returns. The call is only a call of the node that the paths belong to and that changes its state.

   If completing a commit fails then the writer throws an IOError, having written some paths and not others
   (Java_Writer_completeCommit_fails). The call does not return, so it acknowledges nothing and sends no message, and its in-memory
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
   drops the write, and reads the paths that it is given. A path that the write had reached holds the disk that the
   write was making, which is a disk that a restart may read (ahead_ok), and the abstract node catches up with it
   if it does, as it does with the disk of a node that is not master-eligible. The model does not replay the
   call. *)
| "java_call state (Java_Writer_prepareCommit action) =
    (let node = action_node action
     in if write_action action
           \<and> java_started state node
           \<and> java_pending state node = None
           \<and> (node_role (java_memory (java_call state action) node) = Master_Eligible
              \<or> java_disk (java_call state action) node \<noteq> java_disk state node)
           \<and> java_call state action \<noteq> state
        then (if java_active state node = {}
              then java_with_write (java_call state action) node None {} False
              else java_with_write state node (Some action) (java_active state node) False)
        else state)"
| "java_call state (Java_Writer_completeCommit action path) =
    (let node = action_node action;
         target = java_disk (java_call state action) node
     in if java_pending state node = Some action
           \<and> \<not> java_failed state node
           \<and> path \<in> java_remaining state node
        then (if java_remaining state node = {path}
              then java_with_copies
                       (java_with_write (java_call state action) node None {} False)
                       node
                       ((java_copies (java_call state action) node)(path := Some target))
              else java_with_write
                       (java_with_copies state node ((java_copies state node)(path := Some target)))
                       node
                       (Some action)
                       (java_remaining state node - {path})
                       False)
        else state)"
| "java_call state (Java_Writer_completeCommit_fails action) =
    (let node = action_node action
     in if java_pending state node = Some action \<and> \<not> java_failed state node
        then java_with_write state node (Some action) (java_remaining state node) True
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
              new_current_term_queued   := False,
              new_state_queued  := False,
              claimed_term  := (if new_current_term_queued node_memory_state then Some (current_term node_memory_state) else None),
              claimed_state := (if new_state_queued node_memory_state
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
            (node_memory_state\<lparr>claimed_term := None\<rparr>)
            ((java_disk state node)\<lparr>disk_term := the (claimed_term node_memory_state)\<rparr>))"
| "java_call state (Java_AsyncPersistedState_doRun_setLastAcceptedState node) =
    (let node_memory_state = java_memory state node
     in java_persist
            state
            node
            (node_role node_memory_state = Data_Only
             \<and> claimed_term node_memory_state = None
             \<and> claimed_state node_memory_state \<noteq> None)
            (node_memory_state\<lparr>claimed_state := None\<rparr>)
            ((java_disk state node)\<lparr>
              disk_position                := fst (the (claimed_state node_memory_state)),
              disk_value                   := snd (the (claimed_state node_memory_state)),
              disk_accepted_configuration  := stale_config,
              disk_committed_configuration := stale_config
            \<rparr>))"

text \<open>
  The call that a node was writing returns (\<open>Writer.commit\<close> has completed the commit on every path): it does what the
  call does, and the node is no longer writing.
\<close>

definition java_return :: "java_state \<Rightarrow> java_action \<Rightarrow> java_state" where
  "java_return state action
   = java_with_write (java_call state action) (action_node action) None {} False"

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
    Otherwise the caller must deliver the leader's own commit before it starts
    another publication. Without this, \<open>handleCommit\<close> would make a configuration
    committed that no transition of the abstract model commits.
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
| "action_contract initial_configuration state (Java_CoordinationState_handleStartJoin voter candidate new_term)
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
       (Java_CoordinationState_handleClientValue leader new_term version new_value new_config previous_config)
   =
    (node_role (java_memory state leader) = Master_Eligible
     \<and> new_config \<subseteq> range ConfigNode
     \<and> previous_config = last_committed_configuration (java_memory state leader))"
| "action_contract initial_configuration state (Java_CoordinationState_handlePublishRequest node request new_value)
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
| "action_contract initial_configuration state (Java_CoordinationState_handleCommit node leader position)
   =
    (let node_memory_state = java_memory state node
     in Commit_Msg leader (address_of state node) position \<in> java_messages state
        \<and> (election_won node_memory_state
           \<and> position_version position \<noteq> last_published_version node_memory_state \<longrightarrow>
            last_committed_configuration node_memory_state = last_accepted_configuration node_memory_state))"
| "action_contract initial_configuration state (Java_GatewayMetaState_start node new_role paths) =
    (java_started state node \<longrightarrow> restart_paths_ok
                                   (java_copies state node)
                                   paths
                                   (java_disk state node))"
| "action_contract initial_configuration state (Java_Writer_prepareCommit action) = True"
| "action_contract initial_configuration state (Java_Writer_completeCommit action path) = True"
| "action_contract initial_configuration state (Java_Writer_completeCommit_fails action) = True"
| "action_contract initial_configuration state (Java_Decommission node) = True"
| "action_contract initial_configuration state (Java_AsyncPersistedState_doRun_claim node) = True"
| "action_contract initial_configuration state (Java_AsyncPersistedState_doRun_setCurrentTerm node) = True"
| "action_contract initial_configuration state (Java_AsyncPersistedState_doRun_setLastAcceptedState node) = True"

text \<open>
  The steps of a write (see \<open>java_call\<close>). A call that writes the data paths of the node (a call of a master-eligible
  node that writes its persisted state, the first commit of a coordinating-only node, which replaces its disk, and the
  writes of the worker of a data node that change its disk) is made through the steps: the call that a node is writing
  must respect \<open>action_contract\<close>, and be a call that writes. A node does nothing else while it is writing, apart
  from failing (\<open>Java_Writer_completeCommit_fails\<close>) and restarting (\<open>Java_GatewayMetaState_start\<close>), which may happen in any state and has the contract
  \<open>restart_paths_ok\<close>, except that the node goes on with its other calls while its worker writes, which does not hold
  the mutex. The node's calls that do not write go on after the writer has failed. The calls that write are only made
  through the steps.
\<close>

fun caller_contract ::
  "config \<Rightarrow> java_state \<Rightarrow> java_action \<Rightarrow> bool" where
  "caller_contract initial_configuration state (Java_Writer_prepareCommit action) =
    (write_action action
     \<and> (node_role (java_memory (java_call state action) (action_node action)) = Master_Eligible
        \<or> java_disk (java_call state action) (action_node action) \<noteq> java_disk state (action_node action))
     \<and> java_pending state (action_node action) = None
     \<and> action_contract initial_configuration state action)"
| "caller_contract initial_configuration state (Java_Writer_completeCommit action path) =
    (java_pending state (action_node action) = Some action
     \<and> \<not> java_failed state (action_node action)
     \<and> write_action action
     \<and> action_contract initial_configuration state action)"
| "caller_contract initial_configuration state (Java_Writer_completeCommit_fails action) =
    (java_pending state (action_node action) = Some action
     \<and> \<not> java_failed state (action_node action)
     \<and> write_action action)"
| "caller_contract initial_configuration state (Java_GatewayMetaState_start node new_role paths)
   = action_contract initial_configuration state (Java_GatewayMetaState_start node new_role paths)"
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
  shows "action_contract initial_configuration state action"
  using assms by (cases action) (simp_all del: java_call.simps)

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
