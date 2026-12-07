theory Base
  imports "../Basics/Publication" "../Basics/Quorum"
begin

section \<open>Definitions for the Java transcription\<close>

text \<open>
  The role with which a node is running. A master-eligible node can vote and lead, whether or not
  it is also a data node, and persists its state synchronously. A data node that is not
  master-eligible persists its state asynchronously. A coordinating-only node does not persist
  its state. Every role runs \<open>handleStartJoin\<close>, \<open>handlePublishRequest\<close> and \<open>handleCommit\<close> on its
  own in-memory state, but only a master-eligible node can lead.
\<close>

text \<open>
  \<^bold>\<open>Java.\<close> Every link in this model is to the Elasticsearch source at commit \<open>be75010\<close>, under
  \<open>server/src/main/java/org/elasticsearch\<close>. The role is chosen by \<open>GatewayMetaState.createPersistedState\<close>:
  \<^url>\<open>https://github.com/elastic/elasticsearch/blob/be75010224a4bb68f3ef58f00851d4901fd6db0d/server/src/main/java/org/elasticsearch/gateway/GatewayMetaState.java#L126\<close>.
  A master-eligible node, or a node that can hold data, gets \<open>createOnDiskPersistedState\<close>
  (\<^url>\<open>https://github.com/elastic/elasticsearch/blob/be75010224a4bb68f3ef58f00851d4901fd6db0d/server/src/main/java/org/elasticsearch/gateway/GatewayMetaState.java#L173\<close>):
  a \<open>LucenePersistedState\<close> if it is master-eligible, and otherwise an \<open>AsyncPersistedState\<close> wrapped around one.
  Any other node gets \<open>createCoordinatingOnlyPersistedState\<close>
  (\<^url>\<open>https://github.com/elastic/elasticsearch/blob/be75010224a4bb68f3ef58f00851d4901fd6db0d/server/src/main/java/org/elasticsearch/gateway/GatewayMetaState.java#L233\<close>).
\<close>

datatype role = Master_Eligible | Data_Only | Coordinating_Only

text \<open>
  The cluster states that nodes accept and publish, which the protocol never inspects, and the
  state with which every node starts: the empty cluster state that a node that reads an empty on-disk state
  has. The type is opaque, and nothing is known about its values except that this one exists.
\<close>

typedecl cluster_state

axiomatization initial_value :: cluster_state

text \<open>
  The messages that nodes exchange. Each corresponds to a Java object:
  \<open>Join_Msg\<close> to \<open>Join\<close>, \<open>Publish_Msg\<close> to \<open>PublishRequest\<close>,
  \<open>Response_Msg\<close> to \<open>PublishResponse\<close> and \<open>Commit_Msg\<close> to
  \<open>ApplyCommitRequest\<close>. The model includes the transport destination of publications, responses
  and commits as an address, a node together with its ephemeral ID. Delivery requires that ephemeral
  ID to match the recipient's current one. A join vote names the candidate by persistent node ID,
  as in \<open>Join.masterCandidateMatches\<close>, so the voter can resend the same vote to a later incarnation
  of the candidate. A \<open>Join\<close> and a \<open>PublishResponse\<close> are votes. The receiver counts a vote only if
  the sender is master-eligible (\<open>VoteCollection.addVote\<close>), so a vote carries the role of the
  ephemeral ID that sent it, as the \<open>DiscoveryNode\<close> of the sender does.

  \<^item> \<open>Join_Msg voter voter_role candidate join_term voter_position\<close> is a vote by \<open>voter\<close> for
    the node \<open>candidate\<close> in \<open>join_term\<close>, from last accepted position
    \<open>voter_position\<close>.
  \<^item> \<open>Publish_Msg sender destination request new_value\<close> is for the address \<open>destination\<close>,
    from the address \<open>sender\<close> of the leader, which is where the response goes.
  \<^item> \<open>Response_Msg voter voter_role leader position\<close> is the response of \<open>voter\<close> to the address
    \<open>leader\<close>.
  \<^item> \<open>Commit_Msg leader destination position\<close> is the commit of node \<open>leader\<close> for the address
    \<open>destination\<close>.

  The publication metadata reuses the abstract record. The value being published is a
  separate message field and is never changed by message delivery. A position is a term and a version.
\<close>

text \<open>
  \<^bold>\<open>Java.\<close> The ephemeral ID is \<open>DiscoveryNode.getEphemeralId\<close>
  (\<^url>\<open>https://github.com/elastic/elasticsearch/blob/be75010224a4bb68f3ef58f00851d4901fd6db0d/server/src/main/java/org/elasticsearch/cluster/node/DiscoveryNode.java#L387\<close>).
  The messages are the records and classes \<open>Join\<close>
  (\<^url>\<open>https://github.com/elastic/elasticsearch/blob/be75010224a4bb68f3ef58f00851d4901fd6db0d/server/src/main/java/org/elasticsearch/cluster/coordination/Join.java#L35\<close>),
  \<open>PublishRequest\<close>
  (\<^url>\<open>https://github.com/elastic/elasticsearch/blob/be75010224a4bb68f3ef58f00851d4901fd6db0d/server/src/main/java/org/elasticsearch/cluster/coordination/PublishRequest.java#L19\<close>),
  \<open>PublishResponse\<close>
  (\<^url>\<open>https://github.com/elastic/elasticsearch/blob/be75010224a4bb68f3ef58f00851d4901fd6db0d/server/src/main/java/org/elasticsearch/cluster/coordination/PublishResponse.java#L21\<close>)
  and \<open>ApplyCommitRequest\<close>
  (\<^url>\<open>https://github.com/elastic/elasticsearch/blob/be75010224a4bb68f3ef58f00851d4901fd6db0d/server/src/main/java/org/elasticsearch/cluster/coordination/ApplyCommitRequest.java#L22\<close>).
\<close>

record address =
  address_node :: node
  address_ephemeral_id :: nat

datatype message =
    Join_Msg node role node nat position
  | Publish_Msg address address publication cluster_state
  | Response_Msg node role address position
  | Commit_Msg node address position

text \<open>
  What a node has written to disk: its term and its last accepted state, as in the Lucene index
  (\<open>PersistedClusterStateService\<close>). A restart reads this state back. The persisted state is not
  affected by the transient fields of \<open>CoordinationState\<close>.
\<close>

text \<open>
  \<^bold>\<open>Java.\<close> \<open>PersistedClusterStateService.OnDiskState\<close>
  (\<^url>\<open>https://github.com/elastic/elasticsearch/blob/be75010224a4bb68f3ef58f00851d4901fd6db0d/server/src/main/java/org/elasticsearch/gateway/PersistedClusterStateService.java#L337\<close>):
  \<open>currentTerm\<close> is \<open>on_disk_term\<close>, the last accepted term and version are \<open>on_disk_position\<close>, and the cluster state's
  metadata supplies the value and the two voting configurations. \<open>OnDiskState.NO_ON_DISK_STATE\<close>
  (\<^url>\<open>https://github.com/elastic/elasticsearch/blob/be75010224a4bb68f3ef58f00851d4901fd6db0d/server/src/main/java/org/elasticsearch/gateway/PersistedClusterStateService.java#L338\<close>)
  is \<open>no_on_disk_state\<close> in \<open>Model\<close>.
\<close>

record on_disk_state =
  on_disk_term :: nat
  on_disk_position :: position
  on_disk_value :: cluster_state
  on_disk_accepted_configuration :: config
  on_disk_committed_configuration :: config

text \<open>
  The in-memory state of one node: the fields of \<open>PersistedState\<close> as the node's
  \<open>CoordinationState\<close> sees them, and the transient fields of \<open>CoordinationState\<close>. Each field has
  the name of the Java field or getter that it models. The last accepted term and version form a
  single position. A vote collection is represented by its set of node IDs. The last two fields
  are the \<open>newCurrentTermQueued\<close> and \<open>newStateQueued\<close> flags of \<open>AsyncPersistedState\<close>, which say
  that the term, or the accepted state, is waiting to be written to disk. They are only ever set
  on a data node that is not master-eligible.

  The fields \<open>claimed_term\<close> and \<open>claimed_state\<close> are the term and the last accepted state (position and
  value) that the worker of \<open>AsyncPersistedState\<close> has claimed, in \<open>doRun\<close>, and has not yet written. They are
  the local variables \<open>term\<close> and \<open>clusterState\<close> of that method, which the worker reads under the mutex, and
  they are only ever set on a data node that is not master-eligible. The worker writes what it claimed, even if the
  node has moved on since, and it writes the term before the state.

  The field \<open>completed_persisted_state\<close> is the persisted state that the worker of \<open>AsyncPersistedState\<close> has completed: the in-memory
  state of the \<open>LucenePersistedState\<close> that the \<open>AsyncPersistedState\<close> wraps (its field \<open>persistedState\<close>), that is, its \<open>currentTerm\<close> and
  \<open>lastAcceptedState\<close> (the record has a term, a position, a value and the two configurations). The delegate is created from the state
  that the node read when it started (\<open>GatewayMetaState\<close>, \<open>new LucenePersistedState(persistedClusterStateService, currentTerm, clusterState)\<close>
  inside \<open>new AsyncPersistedState(...)\<close>), and \<open>LucenePersistedState.setCurrentTerm\<close> and \<open>setLastAcceptedState\<close> assign these two fields only after the
  write to the paths has succeeded. The worker writes through the delegate and not through the \<open>InMemoryPersistedState\<close> that the
  \<open>AsyncPersistedState\<close> itself is: so the field changes exactly when a write of the worker completes, which is to say that it is
  \<open>Some\<close> for a node with role \<open>Data_Only\<close>, and \<open>None\<close> for a node of any other role (a master-eligible node has a
  \<open>LucenePersistedState\<close> and no \<open>AsyncPersistedState\<close>, and its persisted state is the one in memory; a coordinating-only node has
  \<open>CoordinatingOnlyPersistedState\<close>, which is an \<open>InMemoryPersistedState\<close> without a \<open>LucenePersistedState\<close>, and no in-memory term or state of such a
  delegate). The invariant \<open>completed_ok\<close> (in \<open>Copies\<close>) says that it equals the persisted state of the node.

  The field \<open>startup_persisted\<close> is the current term and the position of the last accepted state that a
  coordinating-only node read from its on-disk state when it started, which is all that it needs to remember
  of it. It is \<open>None\<close> once the node has no more to write: it writes its persisted state once, and then never
  again (see \<open>Model\<close>). A node of any other role has \<open>None\<close>.

  The field \<open>ephemeral_id\<close> is the ephemeral ID of the node that this state belongs to, as a number that
  each restart increases. A publication, response or commit addressed to an earlier ephemeral ID
  never reaches this one.
\<close>

text \<open>
  \<^bold>\<open>Java.\<close> The fields of \<open>CoordinationState\<close>, persisted and transient
  (\<^url>\<open>https://github.com/elastic/elasticsearch/blob/be75010224a4bb68f3ef58f00851d4901fd6db0d/server/src/main/java/org/elasticsearch/cluster/coordination/CoordinationState.java#L41-L50\<close>),
  and the \<open>PersistedState\<close> that it reads
  (\<^url>\<open>https://github.com/elastic/elasticsearch/blob/be75010224a4bb68f3ef58f00851d4901fd6db0d/server/src/main/java/org/elasticsearch/cluster/coordination/CoordinationState.java#L540\<close>).
  The queued flags and the claims are the state of \<open>AsyncPersistedState\<close>
  (\<^url>\<open>https://github.com/elastic/elasticsearch/blob/be75010224a4bb68f3ef58f00851d4901fd6db0d/server/src/main/java/org/elasticsearch/gateway/GatewayMetaState.java#L456\<close>),
  whose \<open>doRun\<close> has the local variables that are claimed
  (\<^url>\<open>https://github.com/elastic/elasticsearch/blob/be75010224a4bb68f3ef58f00851d4901fd6db0d/server/src/main/java/org/elasticsearch/gateway/GatewayMetaState.java#L523\<close>).
  \<open>completed_persisted_state\<close> stands for the fields \<open>currentTerm\<close> and \<open>lastAcceptedState\<close> of \<open>LucenePersistedState\<close>
  (\<^url>\<open>https://github.com/elastic/elasticsearch/blob/be75010224a4bb68f3ef58f00851d4901fd6db0d/server/src/main/java/org/elasticsearch/gateway/GatewayMetaState.java#L590\<close>),
  which are assigned after the write (\<^url>\<open>https://github.com/elastic/elasticsearch/blob/be75010224a4bb68f3ef58f00851d4901fd6db0d/server/src/main/java/org/elasticsearch/gateway/GatewayMetaState.java#L646\<close>
  and \<^url>\<open>https://github.com/elastic/elasticsearch/blob/be75010224a4bb68f3ef58f00851d4901fd6db0d/server/src/main/java/org/elasticsearch/gateway/GatewayMetaState.java#L674\<close>),
  and which the delegate has from the state that the node read (\<^url>\<open>https://github.com/elastic/elasticsearch/blob/be75010224a4bb68f3ef58f00851d4901fd6db0d/server/src/main/java/org/elasticsearch/gateway/GatewayMetaState.java#L205\<close>).
  \<open>startup_persisted\<close> stands for \<open>startupTerm\<close> and \<open>stateForPersistence\<close> of
  \<open>CoordinatingOnlyPersistedState\<close>
  (\<^url>\<open>https://github.com/elastic/elasticsearch/blob/be75010224a4bb68f3ef58f00851d4901fd6db0d/server/src/main/java/org/elasticsearch/gateway/GatewayMetaState.java#L391\<close>).
  \<open>node_role\<close> and \<open>ephemeral_id\<close> are not fields of \<open>CoordinationState\<close>: they come from the settings and
  from the \<open>DiscoveryNode\<close>.
\<close>

record node_memory_state =
  (* Constants of the node's incarnation *)
  ephemeral_id :: nat
  node_role :: role
  (* The PersistedState of CoordinationState: the current term and the last accepted state *)
  current_term :: nat
  last_accepted_position :: position
  last_accepted_value :: cluster_state
  last_accepted_configuration :: config
  last_committed_configuration :: config
  (* The rest of CoordinationState *)
  join_votes :: "node set"
  started_join_since_last_reboot :: bool
  election_won :: bool
  last_published_version :: nat
  last_published_configuration :: config
  publish_votes :: "node set"
  (* AsyncPersistedState of a data node: the queued flags, the claims of the worker, and what the worker has completed *)
  new_current_term_queued :: bool
  new_state_queued :: bool
  claimed_term :: "nat option"
  claimed_state :: "(position \<times> cluster_state) option"
  completed_persisted_state :: "on_disk_state option"
  (* CoordinatingOnlyPersistedState: what a coordinating-only node started with *)
  startup_persisted :: "(nat \<times> position) option"

text \<open>
  A node that is not master-eligible but holds data persists its term and its last accepted state
  asynchronously (\<open>GatewayMetaState.AsyncPersistedState\<close>), and replaces both voting
  configurations of the state that it writes with a marker configuration
  (\<open>AsyncPersistedState.resetVotingConfiguration\<close>). The marker contains the single ID
  \<open>STALE_STATE_CONFIG_NODE_ID\<close>, which no real node has. A node that later restarts as
  master-eligible reads this state back. It cannot win an election with such a configuration,
  because no vote is ever cast by the marker's node. The model represents the marker as
  the configuration element \<open>StaleConfigurationMarker\<close>, which is distinct from every
  \<open>ConfigNode\<close>.
\<close>

text \<open>
  \<^bold>\<open>Java.\<close> \<open>GatewayMetaState.STALE_STATE_CONFIGURATION\<close>
  (\<^url>\<open>https://github.com/elastic/elasticsearch/blob/be75010224a4bb68f3ef58f00851d4901fd6db0d/server/src/main/java/org/elasticsearch/gateway/GatewayMetaState.java#L77-L80\<close>),
  which \<open>AsyncPersistedState.resetVotingConfiguration\<close> writes as both configurations
  (\<^url>\<open>https://github.com/elastic/elasticsearch/blob/be75010224a4bb68f3ef58f00851d4901fd6db0d/server/src/main/java/org/elasticsearch/gateway/GatewayMetaState.java#L553\<close>).
\<close>

definition stale_config :: config where
  "stale_config = {StaleConfigurationMarker}"

lemma stale_config_nonempty[simp]: "stale_config \<noteq> {}" "{} \<noteq> stale_config"
  by (simp_all add: stale_config_def)

text \<open>
  \<^bold>\<open>Data paths.\<close> A node has a set of data paths, and \<open>PersistedClusterStateService\<close> keeps a copy of the
  persisted state under each of them. A write (\<open>Writer.writeFullStateAndCommit\<close>,
  \<open>writeIncrementalStateAndCommit\<close> or \<open>writeIncrementalTermUpdateAndCommit\<close>) goes to every path that the
  node uses, one path at a time, and a node that starts writes its state to every path that it uses before it does anything
  else (the constructor of \<open>LucenePersistedState\<close>), so the paths that a running node uses all hold the same state
  unless a write failed part way. The model has no operation that writes several paths at once.
  A restart reads the paths that it is given and keeps the best copy (\<open>loadBestOnDiskState\<close>). The operator can
  change the set of paths at a restart. A path that is removed keeps what it held, and a path that is added may
  hold an older copy, or nothing.

  The model calls the paths that a running node writes to its active paths. \<open>path_store\<close> is what each
  path holds, whether or not it is active.
\<close>

text \<open>
  \<^bold>\<open>Java.\<close> A data path is an element of \<open>PersistedClusterStateService.dataPaths\<close>
  (\<^url>\<open>https://github.com/elastic/elasticsearch/blob/be75010224a4bb68f3ef58f00851d4901fd6db0d/server/src/main/java/org/elasticsearch/gateway/PersistedClusterStateService.java#L198\<close>),
  each of which holds a Lucene index of the persisted state. The set of paths is fixed for a start of the node and
  can change at a restart.
\<close>

typedecl data_path

type_synonym path_store = "data_path \<Rightarrow> on_disk_state option"

definition path_copies :: "path_store \<Rightarrow> data_path set \<Rightarrow> on_disk_state set" where
  "path_copies store paths = {on_disk_state. \<exists>path\<in>paths. store path = Some on_disk_state}"

text \<open>
  \<^bold>\<open>The order in which a restart compares copies.\<close> A restart keeps the copy that is greatest in this order
  among those that it reads, and then raises the current term of that copy to the greatest current term that any
  path that it reads holds (see \<open>load_best_on_disk_state\<close>). The order is lexicographic in the following keys.

  \<^enum> The last accepted position, which is the term and the version of the last accepted state. A position at term zero
    is that of a node that has accepted nothing, and Java gives it the version zero, so it is the zero position
    (\<open>Copies\<close> proves this of the positions that a node holds).
  \<^enum> Whether the accepted configuration is non-empty (the node was bootstrapped).
  \<^enum> Whether the last committed configuration is the last accepted configuration (the accepted state is
    committed).
  \<^enum> Whether both configurations are the stale marker.

  The current term is not in the order, because the restart takes the greatest current term whichever copy it
  keeps. If it were, a copy that was written for a later term, before a commit that the node has since applied, would
  outrank the copy that has the commit, and the node would forget a commit that it acknowledged.

  \<^bold>\<open>This does not match the Java implementation.\<close> \<open>PersistedClusterStateService.ON_DISK_STATE_ORDER\<close>
  compares the last accepted term, the last accepted version, the current term, and then whether the cluster
  UUID is committed, and nothing else, and \<open>loadBestOnDiskState\<close> throws a \<open>CorruptStateException\<close> if the best copy has a
  smaller current term than another path. It also keeps the first copy that it reads among those that compare equal,
  so the copy that it chooses depends on the order of the paths. Handling a commit changes only the last committed
  configuration, not the position, so a copy that was written before a commit ties with one that was written
  after it, and the Java implementation can keep the earlier one, which forgets a commit that the node
  acknowledged. The model's order drops the current term, which the restart raises instead, and breaks such ties in
  favour of a bootstrapped, committed or stale copy. The model has no cluster UUID, so its order has no counterpart
  of the cluster UUID key.
\<close>

text \<open>
  \<^bold>\<open>Java.\<close> \<open>PersistedClusterStateService.ON_DISK_STATE_ORDER\<close>
  (\<^url>\<open>https://github.com/elastic/elasticsearch/blob/be75010224a4bb68f3ef58f00851d4901fd6db0d/server/src/main/java/org/elasticsearch/gateway/PersistedClusterStateService.java#L191-L196\<close>),
  used by \<open>loadBestOnDiskState\<close>
  (\<^url>\<open>https://github.com/elastic/elasticsearch/blob/be75010224a4bb68f3ef58f00851d4901fd6db0d/server/src/main/java/org/elasticsearch/gateway/PersistedClusterStateService.java#L459\<close>),
  with the differences that this comment describes.
\<close>

definition on_disk_state_order :: "on_disk_state \<Rightarrow> position \<times> bool \<times> bool \<times> bool" where
  "on_disk_state_order on_disk_state =
    (on_disk_position on_disk_state,
     on_disk_accepted_configuration on_disk_state \<noteq> {},
     on_disk_committed_configuration on_disk_state = on_disk_accepted_configuration on_disk_state,
     on_disk_accepted_configuration on_disk_state = stale_config)"

text \<open>
  The actions of the model, which \<open>Model\<close> describes. They are defined here because a node that is writing
  its persisted state records the call that it is making (\<open>paths_pending\<close>).
\<close>

datatype java_action =
    Java_CoordinationState_setInitialState node position cluster_state config config
  | Java_CoordinationState_handleStartJoin node node nat
  | Java_CoordinationState_handleJoin node role node nat position
  | Java_CoordinationState_handleClientValue node nat nat cluster_state config config
  | Java_CoordinationState_handlePublishRequest node publication cluster_state
  | Java_CoordinationState_handlePublishResponse node role node position
  | Java_CoordinationState_handleCommit node node position
  | Java_GatewayMetaState_start node role "data_path set" on_disk_state
  | Java_Writer_prepareCommit java_action
  | Java_Writer_completeCommit java_action data_path
  | Java_Writer_completeCommit_fails java_action
  | Java_Decommission node
  | Java_AsyncPersistedState_doRun_claim node
  | Java_AsyncPersistedState_doRun_setCurrentTerm node
  | Java_AsyncPersistedState_doRun_setLastAcceptedState node

text \<open>
  What a node that has started keeps about its persisted states: \<open>paths_guaranteed\<close>, what the recorded paths of the node guarantee a restart. It is
  bookkeeping of the model, not Java state, and it is a function of \<open>paths_copies\<close> and \<open>paths_recorded\<close> (\<open>guarantee_state\<close> of the copies on the recorded paths): it is
  read as the persisted state of a node that is starting up and of a node that is running as a coordinating-only node (\<open>java_persisted_state\<close>), and
  \<open>java_stored_guarantee_state\<close> and \<open>java_guaranteed_field\<close> in \<open>Persisted_State\<close> prove, for every reachable state, that it equals \<open>node_guarantee_state\<close> there. The
  persisted state of a node that is running and master-eligible is not this field: it is the persisted state in memory
  (the \<open>PersistedState\<close> of \<open>CoordinationState\<close>, \<open>persisted_state_of memory\<close>), and \<open>java_persisted_state\<close> reads it from there; the
  field is not read for such a node, and is the empty persisted state while it runs (a start leaves it so, and nothing writes it). The same holds for a running data node,
  whose persisted state is \<open>completed_persisted_state\<close> of its memory (what its worker has completed). For a node that is starting up or running as a
  coordinating-only node the field follows what the recorded paths guarantee after each step that changes it (\<open>java_with_guarantee\<close>, \<open>lifecycle_to_starting\<close>, and the
  last step of a write); removing it altogether, so that \<open>java_persisted_state\<close> reads \<open>node_guarantee_state\<close> of such a node, is step E5d of \<open>PLAN.md\<close>;
  \<open>paths_copies\<close>, what every path holds; \<open>paths_active\<close>, the paths that the node writes to;
  \<open>paths_recorded\<close>, the paths that held the on-disk state of the node when its last write completed (the paths of the last
  successful start or write: every path that was active then holds a copy that is not below what the node
  persisted, so a restart that is given at least one of them does not lose it, \<open>restart_paths_ok\<close>); and
  \<open>paths_pending\<close>, the call whose write to those paths is in progress, if there is one, together with the on-disk state
  that the write is making (the target, which the \<open>Writer\<close> holds while it writes: every path that the write reaches gets
  it, and the node persists it when the call returns), with \<open>paths_remaining\<close>,
  the active paths that the write has not reached yet (the paths that \<open>Writer.commit\<close> has still to complete the commit
  on: each write removes one, and the call returns when none is left); and \<open>paths_failed\<close>, whether that write has
  failed, after which the node writes nothing until it restarts.
\<close>

text \<open>
  \<^bold>\<open>Java.\<close> \<open>PersistedClusterStateService.Writer\<close>
  (\<^url>\<open>https://github.com/elastic/elasticsearch/blob/be75010224a4bb68f3ef58f00851d4901fd6db0d/server/src/main/java/org/elasticsearch/gateway/PersistedClusterStateService.java#L934\<close>),
  which has one \<open>MetadataIndexWriter\<close> for each path. \<open>Writer.commit\<close>
  (\<^url>\<open>https://github.com/elastic/elasticsearch/blob/be75010224a4bb68f3ef58f00851d4901fd6db0d/server/src/main/java/org/elasticsearch/gateway/PersistedClusterStateService.java#L1359\<close>)
  calls \<open>prepareCommit\<close>
  (\<^url>\<open>https://github.com/elastic/elasticsearch/blob/be75010224a4bb68f3ef58f00851d4901fd6db0d/server/src/main/java/org/elasticsearch/gateway/PersistedClusterStateService.java#L1387\<close>)
  and then \<open>completeCommit\<close>
  (\<^url>\<open>https://github.com/elastic/elasticsearch/blob/be75010224a4bb68f3ef58f00851d4901fd6db0d/server/src/main/java/org/elasticsearch/gateway/PersistedClusterStateService.java#L1423\<close>),
  which commits each path in turn. A \<open>LucenePersistedState\<close>
  (\<^url>\<open>https://github.com/elastic/elasticsearch/blob/be75010224a4bb68f3ef58f00851d4901fd6db0d/server/src/main/java/org/elasticsearch/gateway/GatewayMetaState.java#L590\<close>)
  makes a \<open>Writer\<close> when it is constructed and writes the whole state to every path (the start of a node,
  \<open>java_start\<close> in \<open>Model\<close>). The fields below are what the model needs to follow a commit that is
  in progress, which Java keeps in the \<open>Writer\<close> and on the stack of the caller.
\<close>

record node_paths =
  paths_guaranteed :: on_disk_state
  paths_copies :: path_store
  paths_active :: "data_path set"
  paths_recorded :: "data_path set"
  paths_pending :: "(java_action \<times> on_disk_state) option"
  paths_remaining :: "data_path set"
  paths_failed :: bool

definition persisted_state_of :: "node_memory_state \<Rightarrow> on_disk_state" where
  "persisted_state_of node_memory_state =
    \<lparr>
      on_disk_term                    = current_term node_memory_state,
      on_disk_position                = last_accepted_position node_memory_state,
      on_disk_value                   = last_accepted_value node_memory_state,
      on_disk_accepted_configuration  = last_accepted_configuration node_memory_state,
      on_disk_committed_configuration = last_committed_configuration node_memory_state
    \<rparr>"

text \<open>
  A data node that is not master-eligible queues the writes of its term and of its last accepted
  state for its worker (\<open>AsyncPersistedState.setCurrentTerm\<close> and \<open>setLastAcceptedState\<close>). The
  accepted state is queued again when a commit changes it, which is an over-approximation: the
  state is only queued if the commit changes the metadata, and the model has no cluster UUID.
\<close>

text \<open>
  \<^bold>\<open>Java.\<close> \<open>AsyncPersistedState.setCurrentTerm\<close>
  (\<^url>\<open>https://github.com/elastic/elasticsearch/blob/be75010224a4bb68f3ef58f00851d4901fd6db0d/server/src/main/java/org/elasticsearch/gateway/GatewayMetaState.java#L477\<close>)
  and \<open>setLastAcceptedState\<close>
  (\<^url>\<open>https://github.com/elastic/elasticsearch/blob/be75010224a4bb68f3ef58f00851d4901fd6db0d/server/src/main/java/org/elasticsearch/gateway/GatewayMetaState.java#L493\<close>).
\<close>

definition queue_term :: "node_memory_state \<Rightarrow> node_memory_state" where
  "queue_term node_memory_state =
    (if node_role node_memory_state = Data_Only then node_memory_state\<lparr>new_current_term_queued := True\<rparr> else node_memory_state)"

definition queue_state :: "node_memory_state \<Rightarrow> node_memory_state" where
  "queue_state node_memory_state =
    (if node_role node_memory_state = Data_Only then node_memory_state\<lparr>new_state_queued := True\<rparr> else node_memory_state)"

text \<open>
  Queueing a write changes only the flags.
\<close>

lemma queue_fields[simp]:
  "node_role (queue_term node_memory_state) = node_role node_memory_state"
  "node_role (queue_state node_memory_state) = node_role node_memory_state"
  "startup_persisted (queue_term node_memory_state) = startup_persisted node_memory_state"
  "ephemeral_id (queue_term node_memory_state) = ephemeral_id node_memory_state"
  "ephemeral_id (queue_state node_memory_state) = ephemeral_id node_memory_state"
  "claimed_term (queue_term node_memory_state) = claimed_term node_memory_state"
  "claimed_term (queue_state node_memory_state) = claimed_term node_memory_state"
  "claimed_state (queue_term node_memory_state) = claimed_state node_memory_state"
  "claimed_state (queue_state node_memory_state) = claimed_state node_memory_state"
  "completed_persisted_state (queue_term node_memory_state) = completed_persisted_state node_memory_state"
  "completed_persisted_state (queue_state node_memory_state) = completed_persisted_state node_memory_state"
  "new_current_term_queued (queue_term node_memory_state) = (new_current_term_queued node_memory_state
                                                             \<or> node_role node_memory_state = Data_Only)"
  "new_state_queued (queue_state node_memory_state) = (new_state_queued node_memory_state
                                                       \<or> node_role node_memory_state = Data_Only)"
  "new_current_term_queued (queue_state node_memory_state) = new_current_term_queued node_memory_state"
  "new_state_queued (queue_term node_memory_state) = new_state_queued node_memory_state"
  "startup_persisted (queue_state node_memory_state) = startup_persisted node_memory_state"
  "current_term (queue_term node_memory_state) = current_term node_memory_state"
  "current_term (queue_state node_memory_state) = current_term node_memory_state"
  "election_won (queue_term node_memory_state) = election_won node_memory_state"
  "election_won (queue_state node_memory_state) = election_won node_memory_state"
  "join_votes (queue_term node_memory_state) = join_votes node_memory_state"
  "join_votes (queue_state node_memory_state) = join_votes node_memory_state"
  "publish_votes (queue_term node_memory_state) = publish_votes node_memory_state"
  "publish_votes (queue_state node_memory_state) = publish_votes node_memory_state"
  by (simp_all add: queue_term_def queue_state_def)

text \<open>
  The position of the last published state is the current term together with the
  last published version, as in \<open>handlePublishResponse\<close>. The position of a
  publication request is its term and version.
\<close>

abbreviation last_published_position :: "node_memory_state \<Rightarrow> position" where
  "last_published_position node_memory_state \<equiv>
    \<lparr>
      position_term    = current_term node_memory_state,
      position_version = last_published_version node_memory_state
    \<rparr>"

end
