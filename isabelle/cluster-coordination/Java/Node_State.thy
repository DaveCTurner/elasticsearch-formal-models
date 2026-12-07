theory Node_State
  imports Base
begin

section \<open>The state of the nodes\<close>

text \<open>
  The state of the whole cluster that the model follows, and the plumbing that updates it. Nothing in this theory
  is Java code: \<open>Model\<close> is the transcription, and a reader who is checking it against the Java can skip this
  theory, and come back to it for what an accessor or an update means. The definitions that matter are these.

  \<^item> \<open>java_state\<close>: for each node, its \<open>node_lifecycle\<close>, and the messages that the calls have returned.
  \<^item> \<open>java_memory\<close>: the in-memory state of a node, which is its \<open>CoordinationState\<close> and the \<open>PersistedState\<close>
    that it reads, as the fields of \<open>node_memory_state\<close> (see \<open>Base\<close>).
  \<^item> \<open>java_persisted_state\<close> and \<open>java_copies\<close>: the persisted state of the node, and what each of its
    data paths holds. For a node that is running and master-eligible the persisted state is the one in the in-memory
    \<open>PersistedState\<close> (\<open>persisted_state_of memory\<close>), and for a node that is running with role \<open>Data_Only\<close> it is the persisted state that the
    delegate of its \<open>AsyncPersistedState\<close> has in memory (\<open>completed_persisted_state\<close>); the stored field \<open>paths_persisted_state\<close> is not read for either. For every other node it is that
    stored field: for a coordinating-only node the persisted state before startup (it does not write what it reads), and for a node
    that is starting up the persisted state of the dead incarnation, which the paths must still give back (it is copied
    from the memory of a running master-eligible or data node when the node starts up, \<open>java_to_starting\<close>).
    \<open>java_start\<close> stores the persisted state only for a coordinating-only node: a started master-eligible or data node keeps it in memory alone.
  \<^item> \<open>java_start\<close>: a node starts with the state that it read. \<open>java_set\<close>: a call replaces the in-memory state of a node,
    and the persisted state.
\<close>

text \<open>
  The lifecycle of a node. A node that has never started has no state: it has no persisted state and no
  in-memory state, and no call except \<open>Java_GatewayMetaState_start\<close> or \<open>Java_Decommission\<close> does anything to it.
  The first \<open>Java_GatewayMetaState_start\<close> starts it, from an empty persisted state. A started node has what it has written to disk, to every one of its
  data paths (except that a coordinating-only node writes nothing when it starts, and the start of any other node writes the paths one at a time) (\<open>node_paths\<close>), and its in-memory state, and a restart replaces its in-memory state with what
  it reads back from the data paths that it is given. A decommissioned node has no state any more, and is never started again: nothing
  restarts it, and nothing else does anything to it. Each start gives the node a new ephemeral ID.

  A node that is starting up (\<open>Starting\<close>) is in between. Its previous incarnation has gone, with its in-memory
  state, because the process has restarted, and its new one is not running yet: \<open>GatewayMetaState.start\<close> is writing the
  state that it read to the data paths, one path at a time, and nothing else of the node runs (the transport does not
  deliver to it, and the \<open>Coordinator\<close> has not started), so none of its calls does anything (\<open>java_running\<close>). If a
  write fails then the start throws, and the node stays in this state until it is started again. What it keeps is
  the data paths, what the previous incarnation persisted and the paths that it recorded (\<open>node_paths\<close>), which the
  paths still have to be able to give back, and its new ephemeral ID, which Java makes before it writes anything: the ID is bumped when the node starts
  up, and not when the start returns (a restart that interrupts the start gives yet another one). A message that is
  addressed to the node is not handled until it is running, because none of its calls does anything. A start that has nothing to write is
  the same two steps, one straight after the other. A node that is starting up has no running in-memory state. What \<open>java_memory\<close>
  gives for it (\<open>starting_memory\<close>) is that of a coordinating-only node that has just read the state that the start reads (the loaded state, which \<open>Starting\<close> carries and which
  is also the target of the write that the start makes), with the new ephemeral ID. It is built once, when the node starts up, and does not change while the start writes the paths,
  as in Java, where the loaded state that the starting node holds does not move. It remembers no startup state (\<open>startup_persisted = None\<close>); that is bookkeeping of the model, and nothing that a node
  that is starting up does depends on it. \<open>Starting\<close> carries the loaded state and the ephemeral ID, and not the in-memory state itself, so that the in-memory state is a function of the lifecycle and has the role of a
  coordinating-only node whatever the node has done.
\<close>

datatype node_lifecycle =
    Never_Started
  | Starting "node_paths" "on_disk_state" nat
  | Started "node_paths" "node_memory_state"
  | Decommissioned

record java_state =
  java_node :: "node \<Rightarrow> node_lifecycle"
  java_messages :: "message set"

text \<open>
  A node that has not started has the state of a node that has not accepted anything, as far as these
  accessors are concerned. A node that is decommissioned also has this state, which means nothing. Nothing
  reads the state of such a node except proof aids that quantify over every node, which say what they
  need to about \<open>java_started\<close> and \<open>java_decommissioned\<close>.
\<close>

definition unstarted_persisted_state :: "on_disk_state" where
  "unstarted_persisted_state =
    \<lparr>
      on_disk_term                    = 0,
      on_disk_position                = position_zero,
      on_disk_value                   = initial_value,
      on_disk_accepted_configuration  = {},
      on_disk_committed_configuration = {}
    \<rparr>"

definition unstarted_memory :: "node_memory_state" where
  "unstarted_memory =
    \<lparr>
      ephemeral_id                   = 0,
      node_role                      = Coordinating_Only,
      current_term                   = 0,
      last_accepted_position         = position_zero,
      last_accepted_value            = undefined,
      last_accepted_configuration    = {},
      last_committed_configuration   = {},
      join_votes                     = {},
      started_join_since_last_reboot = False,
      election_won                   = False,
      last_published_version         = 0,
      last_published_configuration   = {},
      publish_votes                  = {},
      new_current_term_queued        = False,
      new_state_queued               = False,
      claimed_term                   = None,
      claimed_state                  = None,
      completed_persisted_state      = None,
      startup_persisted              = None
    \<rparr>"

text \<open>
  The in-memory state that a node has just after it reads its on-disk state, with the given role. Its ephemeral ID is a placeholder:
  \<open>Java_GatewayMetaState_start\<close> gives the node its new one.
\<close>

definition memory_of_persisted_state :: "role \<Rightarrow> on_disk_state \<Rightarrow> node_memory_state" where
  "memory_of_persisted_state new_role on_disk_state =
    \<lparr>
      ephemeral_id                   = 0,
      node_role                      = new_role,
      current_term                   = on_disk_term on_disk_state,
      last_accepted_position         = on_disk_position on_disk_state,
      last_accepted_value            = on_disk_value on_disk_state,
      last_accepted_configuration    = on_disk_accepted_configuration on_disk_state,
      last_committed_configuration   = on_disk_committed_configuration on_disk_state,
      join_votes                     = {},
      started_join_since_last_reboot = False,
      election_won                   = False,
      last_published_version         = 0,
      last_published_configuration   = on_disk_accepted_configuration on_disk_state,
      publish_votes                  = {},
      new_current_term_queued        = False,
      new_state_queued               = False,
      claimed_term                   = None,
      claimed_state                  = None,
      completed_persisted_state      = (if new_role = Data_Only then Some on_disk_state else None),
      startup_persisted              = (if new_role = Coordinating_Only
                                        then Some (on_disk_term on_disk_state, on_disk_position on_disk_state)
                                        else None)
    \<rparr>"

lemma persisted_state_of_memory_of_persisted_state[simp]: "persisted_state_of (memory_of_persisted_state role on_disk_state) = on_disk_state"
  by (cases on_disk_state) (simp add: persisted_state_of_def memory_of_persisted_state_def)

lemma node_role_memory_of_persisted_state[simp]: "node_role (memory_of_persisted_state role on_disk_state) = role"
  by (simp add: memory_of_persisted_state_def)

lemma persisted_state_of_ephemeral_id[simp]: "persisted_state_of (memory\<lparr>ephemeral_id := i\<rparr>) = persisted_state_of memory"
  by (simp add: persisted_state_of_def)

text \<open>
  \<open>starting_memory loaded ephemeral\<close>: the in-memory state of a node that is starting up. It is a function of the state that the start reads, \<open>loaded\<close> (the state that \<open>Java_GatewayMetaState_start\<close> carries, and that the start is writing),
  and of the new ephemeral ID \<open>ephemeral\<close>, and both are fixed when the node starts up (\<open>lifecycle_to_starting\<close> stores them in \<open>Starting\<close>), so it does not change while the start writes the paths (in Java the
  state that the starting node holds does not change as the writes progress). It is the state that a coordinating-only node has just after it reads \<open>loaded\<close>, without \<open>startup_persisted\<close>: that field says what a running
  coordinating-only node still has to replace on disk at its first commit, which is not a notion of a node that is still starting up. This is bookkeeping of the model, and only that: nothing observable depends on it (a node that is starting up emits nothing),
  and \<open>java_finish_start\<close> builds the in-memory state of the node that it starts from the state that it read.
\<close>

definition starting_memory :: "on_disk_state \<Rightarrow> nat \<Rightarrow> node_memory_state" where
  "starting_memory loaded ephemeral =
    (memory_of_persisted_state Coordinating_Only loaded)\<lparr>
      ephemeral_id      := ephemeral,
      startup_persisted := None
    \<rparr>"

lemma starting_memory_fields[simp]:
  "ephemeral_id (starting_memory loaded ephemeral) = ephemeral"
  "node_role (starting_memory loaded ephemeral) = Coordinating_Only"
  "current_term (starting_memory loaded ephemeral) = on_disk_term loaded"
  "last_accepted_position (starting_memory loaded ephemeral) = on_disk_position loaded"
  "startup_persisted (starting_memory loaded ephemeral) = None"
  "election_won (starting_memory loaded ephemeral) = False"
  "join_votes (starting_memory loaded ephemeral) = {}"
  "publish_votes (starting_memory loaded ephemeral) = {}"
  "claimed_term (starting_memory loaded ephemeral) = None"
  "claimed_state (starting_memory loaded ephemeral) = None"
  "completed_persisted_state (starting_memory loaded ephemeral) = None"
  by (simp_all add: starting_memory_def memory_of_persisted_state_def)

definition java_memory :: "java_state \<Rightarrow> node \<Rightarrow> node_memory_state" where
  "java_memory state node =
    (case java_node state node of
       Started _ memory \<Rightarrow> memory
     | Starting _ loaded ephemeral \<Rightarrow> starting_memory loaded ephemeral
     | _ \<Rightarrow> unstarted_memory)"

text \<open>
  \<open>java_persisted_state\<close>: the persisted state of the node: for a node that is running and master-eligible, the persisted state
  that its in-memory \<open>PersistedState\<close> holds (\<open>persisted_state_of\<close> of its memory); for a running data node, the persisted state that the
  delegate of its \<open>AsyncPersistedState\<close> holds in memory (\<open>completed_persisted_state\<close>, which is \<open>Some\<close> for a running data node
  by the invariant \<open>completed_ok\<close>, and otherwise the stored state is read); for any other node that has started, the
  stored \<open>paths_persisted_state\<close>; and the empty persisted state for a node that has not started.
  The stored state of a node that is starting up, or running as a coordinating-only node (\<open>stored_node\<close>), follows what the recorded paths guarantee a restart: every step of a write that is not
  the last raises it to the guarantee of the copies after the step (\<open>java_with_stored\<close>, applied as \<open>java_with_guarantee\<close> in \<open>Java_Writer_completeCommit\<close>), and no other call changes it
  (\<open>java_set\<close> and \<open>java_start\<close> keep the stored field), and so does the first step of a start (\<open>lifecycle_to_starting\<close> stores the guarantee state of the paths of the node that it makes starting up, and a start of a node that writes nothing follows it with the same update). The in-memory state of a node that is starting up does not read it (\<open>starting_memory\<close>). This is bookkeeping of the model; Java is unchanged.
  \<open>running_persisted_state memory stored\<close> is that persisted state of a running node with in-memory state \<open>memory\<close> and stored state \<open>stored\<close>.
\<close>

definition running_persisted_state :: "node_memory_state \<Rightarrow> on_disk_state \<Rightarrow> on_disk_state" where
  "running_persisted_state memory stored =
    (if node_role memory = Master_Eligible then persisted_state_of memory
     else if node_role memory = Data_Only
     then (case completed_persisted_state memory of Some completed \<Rightarrow> completed | None \<Rightarrow> stored)
     else stored)"

lemma running_persisted_state_roles[simp]:
  "node_role memory = Coordinating_Only \<Longrightarrow> running_persisted_state memory stored = stored"
  "node_role memory = Master_Eligible \<Longrightarrow> running_persisted_state memory stored = persisted_state_of memory"
  "node_role memory = Data_Only \<Longrightarrow> completed_persisted_state memory = Some completed \<Longrightarrow>
    running_persisted_state memory stored = completed"
  "node_role memory = Data_Only \<Longrightarrow> completed_persisted_state memory = None \<Longrightarrow> running_persisted_state memory stored = stored"
  by (simp_all add: running_persisted_state_def)

lemma completed_memory_of_persisted_state[simp]:
  "completed_persisted_state (memory_of_persisted_state role on_disk_state) = (if role = Data_Only then Some on_disk_state else None)"
  by (simp add: memory_of_persisted_state_def)

lemma running_persisted_state_memory_of_persisted_state[simp]:
  "running_persisted_state (memory_of_persisted_state role on_disk_state) stored = (if role = Coordinating_Only then stored else on_disk_state)"
  by (cases role) (simp_all add: running_persisted_state_def)

lemma running_persisted_state_ephemeral_id[simp]:
  "running_persisted_state (memory\<lparr>ephemeral_id := i\<rparr>) stored = running_persisted_state memory stored"
  by (simp add: running_persisted_state_def)

definition java_persisted_state :: "java_state \<Rightarrow> node \<Rightarrow> on_disk_state" where
  "java_persisted_state state node =
    (case java_node state node of
       Started paths memory \<Rightarrow> running_persisted_state memory (paths_persisted_state paths)
     | Starting paths _ _ \<Rightarrow> paths_persisted_state paths
     | _ \<Rightarrow> unstarted_persisted_state)"

text \<open>
  \<open>java_stored_persisted_state\<close>: the field \<open>paths_persisted_state\<close> of a node that has started, whatever its role. It is
  what \<open>java_persisted_state\<close> reads for a node that is not running, or that is running and coordinating-only, and not for a running master-eligible or
  data node, whose persisted state is the one in memory.
\<close>

definition java_stored_persisted_state :: "java_state \<Rightarrow> node \<Rightarrow> on_disk_state" where
  "java_stored_persisted_state state node =
    (case java_node state node of
       Started paths _ \<Rightarrow> paths_persisted_state paths
     | Starting paths _ _ \<Rightarrow> paths_persisted_state paths
     | _ \<Rightarrow> unstarted_persisted_state)"

text \<open>
  What the data paths of a node hold, and which of them the node writes to. A node that has not started has
  nothing on any path and no active paths, and neither has a node that is decommissioned.
\<close>

definition java_copies :: "java_state \<Rightarrow> node \<Rightarrow> path_store" where
  "java_copies state node =
    (case java_node state node of
       Started paths _ \<Rightarrow> paths_copies paths
     | Starting paths _ _ \<Rightarrow> paths_copies paths
     | _ \<Rightarrow> (\<lambda>_. None))"

definition java_active :: "java_state \<Rightarrow> node \<Rightarrow> data_path set" where
  "java_active state node =
    (case java_node state node of
       Started paths _ \<Rightarrow> paths_active paths
     | Starting paths _ _ \<Rightarrow> paths_active paths
     | _ \<Rightarrow> {})"

text \<open>
  The recorded paths of a node: the paths that held its on-disk state when its last write completed. A node that has not started has
  none.
\<close>

definition java_recorded :: "java_state \<Rightarrow> node \<Rightarrow> data_path set" where
  "java_recorded state node =
    (case java_node state node of
       Started paths _ \<Rightarrow> paths_recorded paths
     | Starting paths _ _ \<Rightarrow> paths_recorded paths
     | _ \<Rightarrow> {})"

text \<open>
  The write that a node is making: the call, and the persisted state that the \<open>Writer\<close> is writing (the target; see \<open>paths_pending\<close>). The
  call is \<open>java_pending\<close> and the target is \<open>java_target\<close>.
\<close>

definition java_writing :: "java_state \<Rightarrow> node \<Rightarrow> (java_action \<times> on_disk_state) option" where
  "java_writing state node =
    (case java_node state node of
       Started paths _ \<Rightarrow> paths_pending paths
     | Starting paths _ _ \<Rightarrow> paths_pending paths
     | _ \<Rightarrow> None)"

definition java_pending :: "java_state \<Rightarrow> node \<Rightarrow> java_action option" where
  "java_pending state node =
    (case java_node state node of
       Started paths _ \<Rightarrow> map_option fst (paths_pending paths)
     | Starting paths _ _ \<Rightarrow> map_option fst (paths_pending paths)
     | _ \<Rightarrow> None)"

definition java_target :: "java_state \<Rightarrow> node \<Rightarrow> on_disk_state option" where
  "java_target state node =
    (case java_node state node of
       Started paths _ \<Rightarrow> map_option snd (paths_pending paths)
     | Starting paths _ _ \<Rightarrow> map_option snd (paths_pending paths)
     | _ \<Rightarrow> None)"

definition java_remaining :: "java_state \<Rightarrow> node \<Rightarrow> data_path set" where
  "java_remaining state node =
    (case java_node state node of
       Started paths _ \<Rightarrow> paths_remaining paths
     | Starting paths _ _ \<Rightarrow> paths_remaining paths
     | _ \<Rightarrow> {})"

definition java_failed :: "java_state \<Rightarrow> node \<Rightarrow> bool" where
  "java_failed state node =
    (case java_node state node of
       Started paths _ \<Rightarrow> paths_failed paths
     | Starting paths _ _ \<Rightarrow> paths_failed paths
     | _ \<Rightarrow> False)"

text \<open>
  \<open>java_started\<close>: the node has been started, and has paths and a persisted state, whether it is running or is starting up
  again. \<open>java_running\<close>: its calls do something, which is to say that it is not starting up.
  \<open>java_starting\<close>: it is starting up.
\<close>

definition java_started :: "java_state \<Rightarrow> node \<Rightarrow> bool" where
  "java_started state node \<longleftrightarrow>
    (\<exists>paths memory. java_node state node = Started paths memory)
    \<or> (\<exists>paths loaded ephemeral. java_node state node = Starting paths loaded ephemeral)"

definition java_running :: "java_state \<Rightarrow> node \<Rightarrow> bool" where
  "java_running state node \<longleftrightarrow> (\<exists>paths memory. java_node state node = Started paths memory)"

definition java_starting :: "java_state \<Rightarrow> node \<Rightarrow> bool" where
  "java_starting state node \<longleftrightarrow> (\<exists>paths loaded ephemeral. java_node state node
                                                        = Starting paths loaded ephemeral)"

definition java_decommissioned :: "java_state \<Rightarrow> node \<Rightarrow> bool" where
  "java_decommissioned state node \<longleftrightarrow> java_node state node = Decommissioned"

text \<open>
  The ephemeral ID of a node is that of its in-memory state. A node that has not started has ephemeral ID 0, and
  its first start gives it ephemeral ID 1.
\<close>

abbreviation java_ephemeral_id :: "java_state \<Rightarrow> node \<Rightarrow> nat" where
  "java_ephemeral_id state node \<equiv> ephemeral_id (java_memory state node)"

text \<open>
  The address of a node is made of its current ephemeral ID.
\<close>

abbreviation address_of :: "java_state \<Rightarrow> node \<Rightarrow> address" where
  "address_of state node \<equiv> \<lparr>
    address_node         = node,
    address_ephemeral_id = java_ephemeral_id state node
  \<rparr>"

text \<open>
  \<open>java_start state node persisted_state memory paths recorded\<close> is \<open>state\<close> with \<open>node\<close> started with the given persisted state and in-memory
  state, the set \<open>paths\<close> of active paths, and the set \<open>recorded\<close> of recorded paths. The persisted state is stored in the node only if
  the node is coordinating-only; a started master-eligible or data node holds its persisted state in memory (the stored field is then the empty
  persisted state, which nothing reads while the node runs). It writes nothing: every path keeps what it held. A node that writes its
  state when it starts does so in the steps of a write that come before it starts, one path at a time
  (\<open>Java_Writer_completeCommit\<close>); a coordinating-only node writes nothing until its first commit; and a node that has
  never started has nothing to write, because the empty on-disk state that it reads is read in the same way as no on-disk state.

  \<open>java_set state node persisted_state memory\<close> persists \<open>persisted_state\<close> and replaces the in-memory state of \<open>node\<close> (a master-eligible node
  persists \<open>persisted_state_of memory\<close>, and a data node the \<open>completed_persisted_state\<close> of its memory, in memory, and the stored persisted
  state of such a node is left alone), which keeps its
  active paths and the write that is in progress, or that has failed. It writes no path: the paths keep what they hold.
  A call that changes the on-disk state that a node persists is made through the steps of a write, which write the paths one
  at a time before the call returns (see \<open>Java_Writer_completeCommit\<close>), so what a failed write left behind survives the
  calls of the node that do not write.
\<close>

text \<open>
  \<^bold>\<open>Java.\<close> The constructor of \<open>LucenePersistedState\<close> writes the state that it is given to every path
  (\<^url>\<open>https://github.com/elastic/elasticsearch/blob/be75010224a4bb68f3ef58f00851d4901fd6db0d/server/src/main/java/org/elasticsearch/gateway/GatewayMetaState.java#L601\<close>),
  and \<open>setCurrentTerm\<close> and \<open>setLastAcceptedState\<close> write the new state to every path before they return
  (\<^url>\<open>https://github.com/elastic/elasticsearch/blob/be75010224a4bb68f3ef58f00851d4901fd6db0d/server/src/main/java/org/elasticsearch/gateway/GatewayMetaState.java#L646\<close>,
  \<^url>\<open>https://github.com/elastic/elasticsearch/blob/be75010224a4bb68f3ef58f00851d4901fd6db0d/server/src/main/java/org/elasticsearch/gateway/GatewayMetaState.java#L674\<close>).
\<close>

definition java_start ::
  "java_state \<Rightarrow> node \<Rightarrow> on_disk_state \<Rightarrow> node_memory_state \<Rightarrow> data_path set \<Rightarrow> data_path set \<Rightarrow> java_state" where
  "java_start state node persisted_state memory paths recorded =
    state\<lparr>java_node := (java_node state)(node := Started
      \<lparr>
        paths_persisted_state = (if node_role memory = Coordinating_Only then persisted_state else unstarted_persisted_state),
        paths_copies          = java_copies state node,
        paths_active          = paths,
        paths_recorded        = recorded,
        paths_pending         = None,
        paths_remaining       = {},
        paths_failed          = False
      \<rparr>
      memory)\<rparr>"

definition java_set ::
  "java_state \<Rightarrow> node \<Rightarrow> on_disk_state \<Rightarrow> node_memory_state \<Rightarrow> java_state" where
  "java_set state node persisted_state memory =
    state\<lparr>java_node := (java_node state)(node := Started
      \<lparr>
        paths_persisted_state = (if node_role memory = Master_Eligible
                                    \<or> node_role memory = Data_Only
                                 then java_stored_persisted_state state node else persisted_state),
        paths_copies          = java_copies state node,
        paths_active          = java_active state node,
        paths_recorded        = java_recorded state node,
        paths_pending         = java_writing state node,
        paths_remaining       = java_remaining state node,
        paths_failed          = java_failed state node
      \<rparr>
      memory)\<rparr>"

lemma java_start_simps[simp]:
  "java_memory (java_start state node persisted_state memory paths recorded) node = memory"
  "java_persisted_state (java_start state node persisted_state memory paths recorded) node
    = running_persisted_state memory (if node_role memory = Coordinating_Only then persisted_state else unstarted_persisted_state)"
  "other \<noteq> node \<Longrightarrow> java_memory (java_start state node persisted_state memory paths recorded) other = java_memory state other"
  "other \<noteq> node \<Longrightarrow> java_persisted_state (java_start state node persisted_state memory paths recorded) other = java_persisted_state state other"
  "java_messages (java_start state node persisted_state memory paths recorded) = java_messages state"
  "java_started (java_start state node persisted_state memory paths recorded) node"
  "other \<noteq> node \<Longrightarrow> java_started (java_start state node persisted_state memory paths recorded) other = java_started state other"
  "\<not> java_decommissioned (java_start state node persisted_state memory paths recorded) node"
  "other \<noteq> node \<Longrightarrow> java_decommissioned (java_start state node persisted_state memory paths recorded) other = java_decommissioned state other"
  "other \<noteq> node \<Longrightarrow> java_node (java_start state node persisted_state memory paths recorded) other = java_node state other"
  "java_active (java_start state node persisted_state memory paths recorded) node = paths"
  "java_copies (java_start state node persisted_state memory paths recorded) node = java_copies state node"
  "other \<noteq> node \<Longrightarrow> java_active (java_start state node persisted_state memory paths recorded) other = java_active state other"
  "other \<noteq> node \<Longrightarrow> java_copies (java_start state node persisted_state memory paths recorded) other = java_copies state other"
  "java_pending (java_start state node persisted_state memory paths recorded) node = None"
  "other \<noteq> node \<Longrightarrow> java_pending (java_start state node persisted_state memory paths recorded) other = java_pending state other"
  "java_target (java_start state node persisted_state memory paths recorded) node = None"
  "other \<noteq> node \<Longrightarrow> java_target (java_start state node persisted_state memory paths recorded) other = java_target state other"
  "java_remaining (java_start state node persisted_state memory paths recorded) node = {}"
  "other \<noteq> node \<Longrightarrow> java_remaining (java_start state node persisted_state memory paths recorded) other = java_remaining state other"
  "java_failed (java_start state node persisted_state memory paths recorded) node = False"
  "java_recorded (java_start state node persisted_state memory paths recorded) node = recorded"
  "other \<noteq> node \<Longrightarrow> java_failed (java_start state node persisted_state memory paths recorded) other = java_failed state other"
  "other \<noteq> node \<Longrightarrow> java_recorded (java_start state node persisted_state memory paths recorded) other = java_recorded state other"
  by (simp_all add: java_start_def java_memory_def java_persisted_state_def java_started_def java_decommissioned_def
        java_copies_def java_active_def java_recorded_def java_pending_def java_target_def java_remaining_def
        java_failed_def)

lemma java_start_running[simp]: "java_running (java_start
                                                   state
                                                   node
                                                   persisted_state
                                                   memory
                                                   paths
                                                   recorded) node"
  by (simp add: java_running_def java_start_def)

lemma java_start_not_starting[simp]: "\<not> java_starting (java_start
                                                           state
                                                           node
                                                           persisted_state
                                                           memory
                                                           paths
                                                           recorded) node"
  by (simp add: java_starting_def java_start_def)

lemma java_start_other_starting[simp]:
  "other \<noteq> node \<Longrightarrow> java_starting (java_start state node persisted_state memory paths recorded) other = java_starting state other"
  by (simp add: java_starting_def java_start_def)

lemma java_set_simps[simp]:
  "java_memory (java_set state node persisted_state memory) node = memory"
  "java_persisted_state (java_set state node persisted_state memory) node
    = running_persisted_state memory
        (if node_role memory = Master_Eligible \<or> node_role memory = Data_Only then java_stored_persisted_state state node else persisted_state)"
  "other \<noteq> node \<Longrightarrow> java_memory (java_set state node persisted_state memory) other = java_memory state other"
  "other \<noteq> node \<Longrightarrow> java_persisted_state (java_set state node persisted_state memory) other = java_persisted_state state other"
  "java_messages (java_set state node persisted_state memory) = java_messages state"
  "java_started (java_set state node persisted_state memory) node"
  "other \<noteq> node \<Longrightarrow> java_started (java_set state node persisted_state memory) other = java_started state other"
  "\<not> java_decommissioned (java_set state node persisted_state memory) node"
  "other \<noteq> node \<Longrightarrow> java_decommissioned (java_set state node persisted_state memory) other = java_decommissioned state other"
  "other \<noteq> node \<Longrightarrow> java_node (java_set state node persisted_state memory) other = java_node state other"
  "java_active (java_set state node persisted_state memory) node = java_active state node"
  "java_copies (java_set state node persisted_state memory) node = java_copies state node"
  "other \<noteq> node \<Longrightarrow> java_active (java_set state node persisted_state memory) other = java_active state other"
  "other \<noteq> node \<Longrightarrow> java_copies (java_set state node persisted_state memory) other = java_copies state other"
  "other \<noteq> node \<Longrightarrow> java_pending (java_set state node persisted_state memory) other = java_pending state other"
  "other \<noteq> node \<Longrightarrow> java_target (java_set state node persisted_state memory) other = java_target state other"
  "java_remaining (java_set state node persisted_state memory) node = java_remaining state node"
  "other \<noteq> node \<Longrightarrow> java_remaining (java_set state node persisted_state memory) other = java_remaining state other"
  "java_failed (java_set state node persisted_state memory) node = java_failed state node"
  "other \<noteq> node \<Longrightarrow> java_failed (java_set state node persisted_state memory) other = java_failed state other"
  "java_recorded (java_set state node persisted_state memory) node = java_recorded state node"
  "other \<noteq> node \<Longrightarrow> java_recorded (java_set state node persisted_state memory) other = java_recorded state other"
  by (simp_all add: java_set_def java_memory_def java_persisted_state_def running_persisted_state_def java_stored_persisted_state_def java_started_def java_decommissioned_def
        java_copies_def java_active_def java_recorded_def java_pending_def java_target_def
        java_remaining_def java_failed_def)

lemma java_pending_writing: "java_pending state node = map_option fst (java_writing state node)"
  by (cases "java_node state node") (simp_all add: java_pending_def java_writing_def)

lemma java_target_writing: "java_target state node = map_option snd (java_writing state node)"
  by (cases "java_node state node") (simp_all add: java_target_def java_writing_def)

lemma java_set_pending[simp]:
  "java_writing (java_set state node persisted_state memory) node = java_writing state node"
  "java_pending (java_set state node persisted_state memory) node = java_pending state node"
  "java_target (java_set state node persisted_state memory) node = java_target state node"
proof -
  show "java_writing (java_set state node persisted_state memory) node = java_writing state node"
    by (simp add: java_set_def java_writing_def)
  then show "java_pending (java_set state node persisted_state memory) node = java_pending state node"
    "java_target (java_set state node persisted_state memory) node = java_target state node"
    by (simp_all add: java_pending_writing java_target_writing)
qed

lemma java_set_running[simp]:
  "java_running (java_set state node persisted_state memory) node"
  "other \<noteq> node \<Longrightarrow> java_running (java_set state node persisted_state memory) other = java_running state other"
  by (simp_all add: java_set_def java_running_def)

lemma java_set_messages[simp]:
  "java_memory (state\<lparr>java_messages := new_messages\<rparr>) node = java_memory state node"
  "java_persisted_state (state\<lparr>java_messages := new_messages\<rparr>) node = java_persisted_state state node"
  "java_started (state\<lparr>java_messages := new_messages\<rparr>) node = java_started state node"
  "java_decommissioned (state\<lparr>java_messages := new_messages\<rparr>) node = java_decommissioned state node"
  "java_node (state\<lparr>java_messages := new_messages\<rparr>) node = java_node state node"
  "java_copies (state\<lparr>java_messages := new_messages\<rparr>) node = java_copies state node"
  "java_active (state\<lparr>java_messages := new_messages\<rparr>) node = java_active state node"
  "java_pending (state\<lparr>java_messages := new_messages\<rparr>) node = java_pending state node"
  "java_target (state\<lparr>java_messages := new_messages\<rparr>) node = java_target state node"
  "java_remaining (state\<lparr>java_messages := new_messages\<rparr>) node = java_remaining state node"
  "java_failed (state\<lparr>java_messages := new_messages\<rparr>) node = java_failed state node"
  "java_recorded (state\<lparr>java_messages := new_messages\<rparr>) node = java_recorded state node"
  by (simp_all add: java_memory_def java_persisted_state_def java_started_def java_decommissioned_def java_copies_def
        java_active_def java_recorded_def java_pending_def java_target_def java_remaining_def java_failed_def)

text \<open>
  \<open>java_with_copies state node copies\<close> is \<open>state\<close> in which the paths of \<open>node\<close> hold \<open>copies\<close>, if \<open>node\<close> has
  started. It changes nothing else.
\<close>

fun lifecycle_with_copies :: "path_store \<Rightarrow> node_lifecycle \<Rightarrow> node_lifecycle" where
  "lifecycle_with_copies copies Never_Started = Never_Started"
| "lifecycle_with_copies copies (Started paths memory) = Started (paths\<lparr>paths_copies := copies\<rparr>) memory"
| "lifecycle_with_copies copies (Starting paths loaded ephemeral)
   = Starting (paths\<lparr>paths_copies := copies\<rparr>) loaded ephemeral"
| "lifecycle_with_copies copies Decommissioned = Decommissioned"

definition java_with_copies :: "java_state \<Rightarrow> node \<Rightarrow> path_store \<Rightarrow> java_state" where
  "java_with_copies state node copies =
    state\<lparr>java_node := (java_node state)(node := lifecycle_with_copies copies (java_node state node))\<rparr>"

lemma java_node_with_copies:
  "java_node (java_with_copies state node copies) other
    = (if other = node then lifecycle_with_copies copies (java_node state node) else java_node state other)"
  by (simp add: java_with_copies_def)

lemma java_with_copies_memory[simp]:
  "java_memory (java_with_copies state node copies) other = java_memory state other"
  by (cases "other = node"; cases "java_node state node"; cases "java_node state other";
      simp_all add: java_node_with_copies java_memory_def)

lemma java_with_copies_persisted_state[simp]:
  "java_persisted_state (java_with_copies state node copies) other = java_persisted_state state other"
  by (cases "other = node"; cases "java_node state node"; cases "java_node state other";
      simp_all add: java_node_with_copies java_persisted_state_def)

lemma java_with_copies_stored[simp]:
  "java_stored_persisted_state (java_with_copies state node copies) other = java_stored_persisted_state state other"
  by (cases "other = node"; cases "java_node state node"; cases "java_node state other";
      simp_all add: java_node_with_copies java_stored_persisted_state_def)

lemma java_with_copies_messages[simp]:
  "java_messages (java_with_copies state node copies) = java_messages state"
  by (simp add: java_with_copies_def)

lemma java_with_copies_started[simp]:
  "java_started (java_with_copies state node copies) other = java_started state other"
  by (cases "other = node"; cases "java_node state node"; cases "java_node state other";
      simp_all add: java_node_with_copies java_started_def)

lemma java_with_copies_decommissioned[simp]:
  "java_decommissioned (java_with_copies state node copies) other = java_decommissioned state other"
  by (cases "other = node"; cases "java_node state node"; cases "java_node state other";
      simp_all add: java_node_with_copies java_decommissioned_def)

lemma java_with_copies_active[simp]:
  "java_active (java_with_copies state node copies) other = java_active state other"
  by (cases "other = node"; cases "java_node state node"; cases "java_node state other";
      simp_all add: java_node_with_copies java_active_def)

lemma java_with_copies_recorded[simp]:
  "java_recorded (java_with_copies state node copies) other = java_recorded state other"
  by (cases "other = node"; cases "java_node state node"; cases "java_node state other";
      simp_all add: java_node_with_copies java_recorded_def)

lemma java_with_copies_running[simp]:
  "java_running (java_with_copies state node copies) other = java_running state other"
  by (cases "other = node"; cases "java_node state node"; cases "java_node state other";
      simp_all add: java_node_with_copies java_running_def)

lemma java_with_copies_copies_same[simp]:
  "java_started state node \<Longrightarrow> java_copies (java_with_copies state node copies) node = copies"
  by (cases "java_node state node") (simp_all add: java_node_with_copies java_copies_def java_started_def)

lemma java_with_copies_copies_other[simp]:
  "other \<noteq> node \<Longrightarrow> java_copies (java_with_copies state node copies) other = java_copies state other"
  by (simp add: java_node_with_copies java_copies_def)

lemma java_with_copies_pending[simp]:
  "java_pending (java_with_copies state node copies) other = java_pending state other"
  by (cases "other = node"; cases "java_node state node"; cases "java_node state other";
      simp_all add: java_node_with_copies java_pending_def)

lemma java_with_copies_target[simp]:
  "java_target (java_with_copies state node copies) other = java_target state other"
  by (cases "other = node"; cases "java_node state node"; cases "java_node state other";
      simp_all add: java_node_with_copies java_target_def)

lemma java_with_copies_remaining[simp]:
  "java_remaining (java_with_copies state node copies) other = java_remaining state other"
  by (cases "other = node"; cases "java_node state node"; cases "java_node state other";
      simp_all add: java_node_with_copies java_remaining_def)

lemma java_with_copies_failed[simp]:
  "java_failed (java_with_copies state node copies) other = java_failed state other"
  by (cases "other = node"; cases "java_node state node"; cases "java_node state other";
      simp_all add: java_node_with_copies java_failed_def)

text \<open>
  \<open>java_with_write state node pending remaining failed\<close> is \<open>state\<close> in which the call that \<open>node\<close> is writing, if it
  has started, is \<open>pending\<close> (the call, and the on-disk state that it is writing), the paths that the write has still to reach are \<open>remaining\<close>, and the writer of
  \<open>node\<close> has failed if \<open>failed\<close>. It changes nothing else.
\<close>

fun lifecycle_with_write ::
  "(java_action \<times> on_disk_state) option \<Rightarrow> data_path set \<Rightarrow> bool \<Rightarrow> node_lifecycle \<Rightarrow> node_lifecycle" where
  "lifecycle_with_write pending remaining failed Never_Started = Never_Started"
| "lifecycle_with_write pending remaining failed (Started paths memory) =
    Started (paths\<lparr>
      paths_pending   := pending,
      paths_remaining := remaining,
      paths_failed    := failed
    \<rparr>) memory"
| "lifecycle_with_write pending remaining failed (Starting paths loaded ephemeral) =
    Starting
        (paths\<lparr>
          paths_pending   := pending,
          paths_remaining := remaining,
          paths_failed    := failed
        \<rparr>)
        loaded
        ephemeral"
| "lifecycle_with_write pending remaining failed Decommissioned = Decommissioned"

definition java_with_write ::
  "java_state \<Rightarrow> node \<Rightarrow> (java_action \<times> on_disk_state) option \<Rightarrow> data_path set \<Rightarrow> bool \<Rightarrow> java_state" where
  "java_with_write state node pending remaining failed =
    state\<lparr>java_node := (java_node state)(node := lifecycle_with_write
                                                     pending
                                                     remaining
                                                     failed
                                                     (java_node state node))\<rparr>"

lemma java_node_with_write:
  "java_node (java_with_write state node pending remaining failed) other
    = (if other = node then lifecycle_with_write pending remaining failed (java_node state node)
       else java_node state other)"
  by (simp add: java_with_write_def)

lemma java_with_write_memory[simp]:
  "java_memory (java_with_write state node pending remaining failed) other = java_memory state other"
  by (cases "other = node"; cases "java_node state node"; cases "java_node state other";
      simp_all add: java_node_with_write java_memory_def)

lemma java_with_write_persisted_state[simp]:
  "java_persisted_state (java_with_write state node pending remaining failed) other = java_persisted_state state other"
  by (cases "other = node"; cases "java_node state node"; cases "java_node state other";
      simp_all add: java_node_with_write java_persisted_state_def)

lemma java_with_write_stored[simp]:
  "java_stored_persisted_state (java_with_write state node pending remaining failed) other = java_stored_persisted_state state other"
  by (cases "other = node"; cases "java_node state node"; cases "java_node state other";
      simp_all add: java_node_with_write java_stored_persisted_state_def)

lemma java_with_write_messages[simp]:
  "java_messages (java_with_write state node pending remaining failed) = java_messages state"
  by (simp add: java_with_write_def)

lemma java_with_write_started[simp]:
  "java_started (java_with_write state node pending remaining failed) other = java_started state other"
  by (cases "other = node"; cases "java_node state node"; cases "java_node state other";
      simp_all add: java_node_with_write java_started_def)

lemma java_with_write_decommissioned[simp]:
  "java_decommissioned (java_with_write state node pending remaining failed) other = java_decommissioned state other"
  by (cases "other = node"; cases "java_node state node"; cases "java_node state other";
      simp_all add: java_node_with_write java_decommissioned_def)

lemma java_with_write_active[simp]:
  "java_active (java_with_write state node pending remaining failed) other = java_active state other"
  by (cases "other = node"; cases "java_node state node"; cases "java_node state other";
      simp_all add: java_node_with_write java_active_def)

lemma java_with_write_recorded[simp]:
  "java_recorded (java_with_write state node pending remaining failed) other = java_recorded state other"
  by (cases "other = node"; cases "java_node state node"; cases "java_node state other";
      simp_all add: java_node_with_write java_recorded_def)

lemma java_with_write_copies[simp]:
  "java_copies (java_with_write state node pending remaining failed) other = java_copies state other"
  by (cases "other = node"; cases "java_node state node"; cases "java_node state other";
      simp_all add: java_node_with_write java_copies_def)

lemma java_with_write_running[simp]:
  "java_running (java_with_write state node pending remaining failed) other = java_running state other"
  by (cases "other = node"; cases "java_node state node"; cases "java_node state other";
      simp_all add: java_node_with_write java_running_def)

lemma java_with_write_pending_same[simp]:
  "java_started state node \<Longrightarrow>
    java_pending (java_with_write state node pending remaining failed) node = map_option fst pending"
  by (cases "java_node state node")
     (simp_all add: java_node_with_write java_pending_def java_started_def)

lemma java_with_write_writing_same[simp]:
  "java_started state node \<Longrightarrow> java_writing (java_with_write state node pending remaining failed) node = pending"
  by (cases "java_node state node")
     (simp_all add: java_node_with_write java_writing_def java_started_def)

lemma java_with_write_target_same[simp]:
  "java_started state node \<Longrightarrow>
    java_target (java_with_write state node pending remaining failed) node = map_option snd pending"
  by (cases "java_node state node")
     (simp_all add: java_node_with_write java_target_def java_started_def)

lemma java_with_write_remaining_same[simp]:
  "java_started state node \<Longrightarrow> java_remaining (java_with_write state node pending remaining failed) node = remaining"
  by (cases "java_node state node")
     (simp_all add: java_node_with_write java_remaining_def java_started_def)

lemma java_with_write_failed_same[simp]:
  "java_started state node \<Longrightarrow> java_failed (java_with_write state node pending remaining failed) node = failed"
  by (cases "java_node state node")
     (simp_all add: java_node_with_write java_failed_def java_started_def)

lemma java_with_write_other[simp]:
  "other \<noteq> node \<Longrightarrow> java_pending (java_with_write state node pending remaining failed) other = java_pending state other"
  "other \<noteq> node \<Longrightarrow> java_target (java_with_write state node pending remaining failed) other = java_target state other"
  "other \<noteq> node \<Longrightarrow> java_remaining (java_with_write state node pending remaining failed) other = java_remaining state other"
  "other \<noteq> node \<Longrightarrow> java_failed (java_with_write state node pending remaining failed) other = java_failed state other"
  by (simp_all add: java_node_with_write java_pending_def java_target_def java_remaining_def java_failed_def)

text \<open>
  \<open>java_with_persisted_state state node persisted_state\<close> is \<open>state\<close> in which \<open>node\<close>, if it is running, has persisted \<open>persisted_state\<close>. It changes nothing else.
  A running master-eligible node persists in memory (\<open>persisted_state_of\<close> of its memory, which this does not change), and so does a
  running data node (\<open>completed_persisted_state\<close>, which the call of the worker sets), so the stored persisted state of such a node is not
  read and this does not store it.
  The last step of a write persists the persisted state that the write has been making (\<open>Java_Writer_completeCommit\<close> in \<open>Model\<close>).
\<close>

fun lifecycle_with_persisted_state :: "on_disk_state \<Rightarrow> node_lifecycle \<Rightarrow> node_lifecycle" where
  "lifecycle_with_persisted_state persisted_state Never_Started = Never_Started"
| "lifecycle_with_persisted_state persisted_state (Started paths memory) =
    Started (if node_role memory = Coordinating_Only then paths\<lparr>paths_persisted_state := persisted_state\<rparr> else paths) memory"
| "lifecycle_with_persisted_state persisted_state (Starting paths loaded ephemeral)
   = Starting paths loaded ephemeral"
| "lifecycle_with_persisted_state persisted_state Decommissioned = Decommissioned"

definition java_with_persisted_state :: "java_state \<Rightarrow> node \<Rightarrow> on_disk_state \<Rightarrow> java_state" where
  "java_with_persisted_state state node persisted_state =
    state\<lparr>java_node := (java_node state)(node := lifecycle_with_persisted_state persisted_state (java_node state node))\<rparr>"

lemma java_node_with_persisted_state:
  "java_node (java_with_persisted_state state node persisted_state) other
    = (if other = node then lifecycle_with_persisted_state persisted_state (java_node state node) else java_node state other)"
  by (simp add: java_with_persisted_state_def)

lemma java_with_persisted_state_messages[simp]:
  "java_messages (java_with_persisted_state state node persisted_state) = java_messages state"
  by (simp add: java_with_persisted_state_def)

lemma java_with_persisted_state_memory[simp]:
  "java_memory (java_with_persisted_state state node persisted_state) other = java_memory state other"
  by (cases "other = node"; cases "java_node state node"; cases "java_node state other";
      simp_all add: java_node_with_persisted_state java_memory_def)

lemma java_with_persisted_state_started[simp]:
  "java_started (java_with_persisted_state state node persisted_state) other = java_started state other"
  by (cases "other = node"; cases "java_node state node"; cases "java_node state other";
      simp_all add: java_node_with_persisted_state java_started_def)

lemma java_with_persisted_state_running[simp]:
  "java_running (java_with_persisted_state state node persisted_state) other = java_running state other"
  by (cases "other = node"; cases "java_node state node"; cases "java_node state other";
      simp_all add: java_node_with_persisted_state java_running_def)

lemma java_with_persisted_state_decommissioned[simp]:
  "java_decommissioned (java_with_persisted_state state node persisted_state) other = java_decommissioned state other"
  by (cases "other = node"; cases "java_node state node"; cases "java_node state other";
      simp_all add: java_node_with_persisted_state java_decommissioned_def)

lemma java_with_persisted_state_active[simp]:
  "java_active (java_with_persisted_state state node persisted_state) other = java_active state other"
  by (cases "other = node"; cases "java_node state node"; cases "java_node state other";
      simp_all add: java_node_with_persisted_state java_active_def)

lemma java_with_persisted_state_recorded[simp]:
  "java_recorded (java_with_persisted_state state node persisted_state) other = java_recorded state other"
  by (cases "other = node"; cases "java_node state node"; cases "java_node state other";
      simp_all add: java_node_with_persisted_state java_recorded_def)

lemma java_with_persisted_state_copies[simp]:
  "java_copies (java_with_persisted_state state node persisted_state) other = java_copies state other"
  by (cases "other = node"; cases "java_node state node"; cases "java_node state other";
      simp_all add: java_node_with_persisted_state java_copies_def)

lemma java_with_persisted_state_pending[simp]:
  "java_pending (java_with_persisted_state state node persisted_state) other = java_pending state other"
  by (cases "other = node"; cases "java_node state node"; cases "java_node state other";
      simp_all add: java_node_with_persisted_state java_pending_def)

lemma java_with_persisted_state_target[simp]:
  "java_target (java_with_persisted_state state node persisted_state) other = java_target state other"
  by (cases "other = node"; cases "java_node state node"; cases "java_node state other";
      simp_all add: java_node_with_persisted_state java_target_def)

lemma java_with_persisted_state_remaining[simp]:
  "java_remaining (java_with_persisted_state state node persisted_state) other = java_remaining state other"
  by (cases "other = node"; cases "java_node state node"; cases "java_node state other";
      simp_all add: java_node_with_persisted_state java_remaining_def)

lemma java_with_persisted_state_failed[simp]:
  "java_failed (java_with_persisted_state state node persisted_state) other = java_failed state other"
  by (cases "other = node"; cases "java_node state node"; cases "java_node state other";
      simp_all add: java_node_with_persisted_state java_failed_def)

lemma java_with_persisted_state_same[simp]:
  "java_running state node \<Longrightarrow> java_persisted_state (java_with_persisted_state
                                                       state
                                                       node
                                                       persisted_state) node
                             =
                              (if node_role (java_memory state node) = Coordinating_Only
                               then persisted_state
                               else java_persisted_state state node)"
  by (cases "java_node state node")
     (simp_all add: java_node_with_persisted_state java_persisted_state_def running_persisted_state_def java_running_def java_memory_def)

lemma java_with_persisted_state_other[simp]:
  "other \<noteq> node \<Longrightarrow> java_persisted_state (java_with_persisted_state state node persisted_state) other = java_persisted_state state other"
  by (simp add: java_node_with_persisted_state java_persisted_state_def)

lemma java_with_persisted_state_idem:
  "java_with_persisted_state state node (java_persisted_state state node) = state"
proof (cases "java_node state node")
  case Never_Started
  then show ?thesis by (simp add: java_with_persisted_state_def fun_upd_idem_iff)
next
  case (Started paths memory)
  then show ?thesis by (simp add: java_with_persisted_state_def java_persisted_state_def running_persisted_state_def fun_upd_idem_iff)
next
  case (Starting paths loaded ephemeral)
  then show ?thesis by (simp add: java_with_persisted_state_def java_persisted_state_def fun_upd_idem_iff)
next
  case Decommissioned
  then show ?thesis by (simp add: java_with_persisted_state_def fun_upd_idem_iff)
qed

text \<open>
  \<open>java_with_stored state node persisted_state\<close> is \<open>state\<close> in which the stored persisted state (\<open>paths_persisted_state\<close>) of \<open>node\<close> is \<open>persisted_state\<close>, if the
  node reads it: a node that is starting up (its in-memory state is fixed, \<open>starting_memory\<close>, and does not read the stored state) and a node that is
  running as a coordinating-only node (\<open>running_persisted_state\<close>). For any other node it changes nothing (a running master-eligible or
  data node persists in memory). It is the bookkeeping step of \<open>java_with_guarantee\<close> (\<open>Data_Paths\<close>): the model's stored persisted state of such a
  node follows what its paths guarantee. The in-memory state of a running node does not change, and nothing Java does changes.
\<close>

fun lifecycle_with_stored :: "on_disk_state \<Rightarrow> node_lifecycle \<Rightarrow> node_lifecycle" where
  "lifecycle_with_stored persisted_state Never_Started = Never_Started"
| "lifecycle_with_stored persisted_state (Started paths memory) =
    Started (if node_role memory = Coordinating_Only then paths\<lparr>paths_persisted_state := persisted_state\<rparr> else paths) memory"
| "lifecycle_with_stored persisted_state (Starting paths loaded ephemeral)
   = Starting (paths\<lparr>paths_persisted_state := persisted_state\<rparr>) loaded ephemeral"
| "lifecycle_with_stored persisted_state Decommissioned = Decommissioned"

definition java_with_stored :: "java_state \<Rightarrow> node \<Rightarrow> on_disk_state \<Rightarrow> java_state" where
  "java_with_stored state node persisted_state =
    state\<lparr>java_node := (java_node state)(node := lifecycle_with_stored persisted_state (java_node state node))\<rparr>"

lemma java_node_with_stored:
  "java_node (java_with_stored state node persisted_state) other
    = (if other = node then lifecycle_with_stored persisted_state (java_node state node) else java_node state other)"
  by (simp add: java_with_stored_def)

lemma java_with_stored_node_other[simp]:
  "other \<noteq> node \<Longrightarrow> java_node (java_with_stored state node persisted_state) other = java_node state other"
  by (simp add: java_node_with_stored)

lemma java_with_stored_messages[simp]:
  "java_messages (java_with_stored state node persisted_state) = java_messages state"
  by (simp add: java_with_stored_def)

lemma java_with_stored_started[simp]:
  "java_started (java_with_stored state node persisted_state) other = java_started state other"
  by (cases "other = node"; cases "java_node state node"; cases "java_node state other";
      simp_all add: java_node_with_stored java_started_def)

lemma java_with_stored_running[simp]:
  "java_running (java_with_stored state node persisted_state) other = java_running state other"
  by (cases "other = node"; cases "java_node state node"; cases "java_node state other";
      simp_all add: java_node_with_stored java_running_def)

lemma java_with_stored_starting[simp]:
  "java_starting (java_with_stored state node persisted_state) other = java_starting state other"
  by (cases "other = node"; cases "java_node state node"; cases "java_node state other";
      simp_all add: java_node_with_stored java_starting_def)

lemma java_with_stored_decommissioned[simp]:
  "java_decommissioned (java_with_stored state node persisted_state) other = java_decommissioned state other"
  by (cases "other = node"; cases "java_node state node"; cases "java_node state other";
      simp_all add: java_node_with_stored java_decommissioned_def)

lemma java_with_stored_active[simp]:
  "java_active (java_with_stored state node persisted_state) other = java_active state other"
  by (cases "other = node"; cases "java_node state node"; cases "java_node state other";
      simp_all add: java_node_with_stored java_active_def)

lemma java_with_stored_recorded[simp]:
  "java_recorded (java_with_stored state node persisted_state) other = java_recorded state other"
  by (cases "other = node"; cases "java_node state node"; cases "java_node state other";
      simp_all add: java_node_with_stored java_recorded_def)

lemma java_with_stored_copies[simp]:
  "java_copies (java_with_stored state node persisted_state) other = java_copies state other"
  by (cases "other = node"; cases "java_node state node"; cases "java_node state other";
      simp_all add: java_node_with_stored java_copies_def)

lemma java_with_stored_pending[simp]:
  "java_pending (java_with_stored state node persisted_state) other = java_pending state other"
  by (cases "other = node"; cases "java_node state node"; cases "java_node state other";
      simp_all add: java_node_with_stored java_pending_def)

lemma java_with_stored_target[simp]:
  "java_target (java_with_stored state node persisted_state) other = java_target state other"
  by (cases "other = node"; cases "java_node state node"; cases "java_node state other";
      simp_all add: java_node_with_stored java_target_def)

lemma java_with_stored_writing[simp]:
  "java_writing (java_with_stored state node persisted_state) other = java_writing state other"
  by (cases "other = node"; cases "java_node state node"; cases "java_node state other";
      simp_all add: java_node_with_stored java_writing_def)

lemma java_with_stored_remaining[simp]:
  "java_remaining (java_with_stored state node persisted_state) other = java_remaining state other"
  by (cases "other = node"; cases "java_node state node"; cases "java_node state other";
      simp_all add: java_node_with_stored java_remaining_def)

lemma java_with_stored_failed[simp]:
  "java_failed (java_with_stored state node persisted_state) other = java_failed state other"
  by (cases "other = node"; cases "java_node state node"; cases "java_node state other";
      simp_all add: java_node_with_stored java_failed_def)

text \<open>
  A node reads the stored persisted state when it is starting up or running as a coordinating-only node (\<open>stored_node\<close>). For any other node
  \<open>java_with_stored\<close> is the identity. The in-memory state of a node does not change, whether it is running or starting up.
\<close>

definition stored_node :: "java_state \<Rightarrow> node \<Rightarrow> bool" where
  "stored_node state node \<longleftrightarrow>
    java_starting state node
    \<or> (java_running state node \<and> node_role (java_memory state node) = Coordinating_Only)"

lemma java_running_not_starting: "java_running state node \<Longrightarrow> \<not> java_starting state node"
  by (cases "java_node state node") (simp_all add: java_running_def java_starting_def)

lemma stored_node_running:
  assumes "java_running state node" "stored_node state node"
  shows "node_role (java_memory state node) = Coordinating_Only"
  using assms java_running_not_starting unfolding stored_node_def by blast

lemma java_with_stored_noop:
  assumes "\<not> stored_node state node"
  shows "java_with_stored state node persisted_state = state"
proof (cases "java_node state node")
  case Never_Started
  then show ?thesis by (simp add: java_with_stored_def fun_upd_idem_iff)
next
  case (Started paths memory)
  then show ?thesis using assms
    by (simp add: java_with_stored_def stored_node_def java_running_def java_memory_def java_starting_def fun_upd_idem_iff)
next
  case (Starting paths loaded ephemeral)
  then show ?thesis using assms by (simp add: stored_node_def java_starting_def)
next
  case Decommissioned
  then show ?thesis by (simp add: java_with_stored_def fun_upd_idem_iff)
qed

lemma java_with_stored_memory[simp]:
  "java_memory (java_with_stored state node persisted_state) other = java_memory state other"
  by (cases "other = node"; cases "java_node state node"; cases "java_node state other";
      simp_all add: java_node_with_stored java_memory_def)

lemma java_with_stored_persisted_state_other[simp]:
  "other \<noteq> node \<Longrightarrow> java_persisted_state (java_with_stored state node persisted_state) other = java_persisted_state state other"
  by (cases "java_node state node"; cases "java_node state other"; simp_all add: java_node_with_stored java_persisted_state_def)

lemma java_with_stored_persisted_state:
  assumes "stored_node state node"
  shows "java_persisted_state (java_with_stored state node persisted_state) node = persisted_state"
  using assms
  by (cases "java_node state node")
     (simp_all add: stored_node_def java_node_with_stored java_persisted_state_def running_persisted_state_def
        java_starting_def java_running_def java_memory_def)

lemma java_with_stored_stored_node[simp]:
  "stored_node (java_with_stored state node persisted_state) other = stored_node state other"
  unfolding stored_node_def
  by (cases "other = node"; cases "java_node state node"; cases "java_node state other";
      simp_all add: java_node_with_stored java_memory_def java_running_def java_starting_def)

lemma java_with_write_starting[simp]:
  "java_starting (java_with_write state node pending remaining failed) other = java_starting state other"
  by (cases "other = node"; cases "java_node state node"; cases "java_node state other";
      simp_all add: java_node_with_write java_starting_def)

lemma java_with_copies_starting[simp]:
  "java_starting (java_with_copies state node copies) other = java_starting state other"
  by (cases "other = node"; cases "java_node state node"; cases "java_node state other";
      simp_all add: java_node_with_copies java_starting_def)

lemma stored_node_with_write[simp]:
  "stored_node (java_with_write state node pending remaining failed) other = stored_node state other"
  by (simp add: stored_node_def)

lemma stored_node_with_copies[simp]:
  "stored_node (java_with_copies state node copies) other = stored_node state other"
  by (simp add: stored_node_def)

text \<open>
  \<open>java_with_recorded state node recorded\<close> is \<open>state\<close> in which the recorded paths of \<open>node\<close>, if it has started, are
  \<open>recorded\<close>. It changes nothing else. The last step of a write sets them (\<open>Java_Writer_completeCommit\<close> in \<open>Model\<close>).
\<close>

fun lifecycle_with_recorded :: "data_path set \<Rightarrow> node_lifecycle \<Rightarrow> node_lifecycle" where
  "lifecycle_with_recorded recorded Never_Started = Never_Started"
| "lifecycle_with_recorded recorded (Started paths memory) = Started (paths\<lparr>paths_recorded := recorded\<rparr>) memory"
| "lifecycle_with_recorded recorded (Starting paths loaded ephemeral)
   = Starting (paths\<lparr>paths_recorded := recorded\<rparr>) loaded ephemeral"
| "lifecycle_with_recorded recorded Decommissioned = Decommissioned"

definition java_with_recorded :: "java_state \<Rightarrow> node \<Rightarrow> data_path set \<Rightarrow> java_state" where
  "java_with_recorded state node recorded =
    state\<lparr>java_node := (java_node state)(node := lifecycle_with_recorded recorded (java_node state node))\<rparr>"

lemma java_node_with_recorded:
  "java_node (java_with_recorded state node recorded) other
    = (if other = node then lifecycle_with_recorded recorded (java_node state node) else java_node state other)"
  by (simp add: java_with_recorded_def)

lemma java_with_recorded_memory[simp]:
  "java_memory (java_with_recorded state node recorded) other = java_memory state other"
  by (cases "other = node"; cases "java_node state node"; cases "java_node state other";
      simp_all add: java_node_with_recorded java_memory_def)

lemma java_with_recorded_persisted_state[simp]:
  "java_persisted_state (java_with_recorded state node recorded) other = java_persisted_state state other"
  by (cases "other = node"; cases "java_node state node"; cases "java_node state other";
      simp_all add: java_node_with_recorded java_persisted_state_def)

lemma java_with_recorded_stored[simp]:
  "java_stored_persisted_state (java_with_recorded state node recorded) other = java_stored_persisted_state state other"
  by (cases "other = node"; cases "java_node state node"; cases "java_node state other";
      simp_all add: java_node_with_recorded java_stored_persisted_state_def)

lemma java_with_recorded_messages[simp]:
  "java_messages (java_with_recorded state node recorded) = java_messages state"
  by (simp add: java_with_recorded_def)

lemma java_with_recorded_started[simp]:
  "java_started (java_with_recorded state node recorded) other = java_started state other"
  by (cases "other = node"; cases "java_node state node"; cases "java_node state other";
      simp_all add: java_node_with_recorded java_started_def)

lemma java_with_recorded_starting[simp]:
  "java_starting (java_with_recorded state node recorded) other = java_starting state other"
  by (cases "other = node"; cases "java_node state node"; cases "java_node state other";
      simp_all add: java_node_with_recorded java_starting_def)

lemma java_with_recorded_running[simp]:
  "java_running (java_with_recorded state node recorded) other = java_running state other"
  by (cases "other = node"; cases "java_node state node"; cases "java_node state other";
      simp_all add: java_node_with_recorded java_running_def)

lemma java_with_recorded_decommissioned[simp]:
  "java_decommissioned (java_with_recorded state node recorded) other = java_decommissioned state other"
  by (cases "other = node"; cases "java_node state node"; cases "java_node state other";
      simp_all add: java_node_with_recorded java_decommissioned_def)

lemma java_with_recorded_active[simp]:
  "java_active (java_with_recorded state node recorded) other = java_active state other"
  by (cases "other = node"; cases "java_node state node"; cases "java_node state other";
      simp_all add: java_node_with_recorded java_active_def)

lemma java_with_recorded_copies[simp]:
  "java_copies (java_with_recorded state node recorded) other = java_copies state other"
  by (cases "other = node"; cases "java_node state node"; cases "java_node state other";
      simp_all add: java_node_with_recorded java_copies_def)

lemma java_with_recorded_pending[simp]:
  "java_pending (java_with_recorded state node recorded) other = java_pending state other"
  by (cases "other = node"; cases "java_node state node"; cases "java_node state other";
      simp_all add: java_node_with_recorded java_pending_def)

lemma java_with_recorded_target[simp]:
  "java_target (java_with_recorded state node recorded) other = java_target state other"
  by (cases "other = node"; cases "java_node state node"; cases "java_node state other";
      simp_all add: java_node_with_recorded java_target_def)

lemma java_with_recorded_remaining[simp]:
  "java_remaining (java_with_recorded state node recorded) other = java_remaining state other"
  by (cases "other = node"; cases "java_node state node"; cases "java_node state other";
      simp_all add: java_node_with_recorded java_remaining_def)

lemma java_with_recorded_failed[simp]:
  "java_failed (java_with_recorded state node recorded) other = java_failed state other"
  by (cases "other = node"; cases "java_node state node"; cases "java_node state other";
      simp_all add: java_node_with_recorded java_failed_def)

lemma java_with_recorded_same[simp]:
  "java_started state node \<Longrightarrow> java_recorded (java_with_recorded state node recorded) node = recorded"
  by (cases "java_node state node")
     (simp_all add: java_node_with_recorded java_recorded_def java_started_def)

lemma java_with_recorded_other[simp]:
  "other \<noteq> node \<Longrightarrow> java_recorded (java_with_recorded state node recorded) other = java_recorded state other"
  by (simp add: java_node_with_recorded java_recorded_def)

definition no_on_disk_state :: "on_disk_state" where
  "no_on_disk_state =
    \<lparr>
      on_disk_term                    = 0,
      on_disk_position                = position_zero,
      on_disk_value                   = initial_value,
      on_disk_accepted_configuration  = {},
      on_disk_committed_configuration = {}
    \<rparr>"
definition path_on_disk_state :: "path_store \<Rightarrow> data_path \<Rightarrow> on_disk_state" where
  "path_on_disk_state store path = (case store path of None \<Rightarrow> no_on_disk_state | Some on_disk_state \<Rightarrow> on_disk_state)"


section \<open>The guarantee of the recorded paths: a term and a position\<close>

text \<open>
  \<^bold>\<open>Why a pair.\<close> The value and the configurations of a stale copy are of no consequence, and non-stale copies of equal rank agree (\<open>nonstale_agree_ok\<close>), so what
  the recorded paths guarantee to a restart can be described by a term and a position alone. \<open>guarantee_of_paths store paths\<close> is the pair of the
  least term and the least position that the copies on \<open>paths\<close> hold, where a path that holds nothing counts as the empty on-disk state (\<open>path_on_disk_state\<close>), and
  the guarantee of no path is that of the empty on-disk state, term zero and the zero position. The two components are minimised \<^emph>\<open>separately\<close>, as \<open>messages_bounded_ok\<close> compares
  term and position separately. Separately, and not as the term and position of one least copy, is the right choice for the proofs, because the
  persisted state of a node has a lower bound in each component by \<open>recorded_holds\<close>, and each component of the guarantee is attained by some recorded path, but
  not necessarily by the same path (\<open>glb_of_paths\<close> asks for one path that attains both, which holds in the states that \<open>derived_at\<close> describes and not in all of the others).
  The term is a natural number, so its least is \<open>Inf\<close>; the least position exists because positions are ordered lexicographically by two natural numbers.
\<close>

lemma position_le_pair:
  fixes first second :: position
  shows "first \<le> second \<longleftrightarrow> (position_term first, position_version first) \<le> (position_term second, position_version second)"
  unfolding less_eq_position_ext_def less_eq_prod_def by (auto intro: less_imp_le)

lemma position_least_exists:
  fixes positions :: "position set"
  assumes "positions \<noteq> {}"
  shows "\<exists>least\<in>positions. \<forall>other\<in>positions. least \<le> other"
proof -
  let ?key = "\<lambda>position::position. (position_term position, position_version position)"
  obtain some_position where "some_position \<in> positions" using assms by blast
  then have "?key some_position \<in> ?key ` positions" by blast
  then have least_key: "(LEAST key. key \<in> ?key ` positions) \<in> ?key ` positions" by (rule LeastI)
  have below: "\<And>other. other \<in> positions \<Longrightarrow> (LEAST key. key \<in> ?key ` positions) \<le> ?key other"
  proof -
    fix other
    assume "other \<in> positions"
    then have "?key other \<in> ?key ` positions" by (rule imageI)
    then show "(LEAST key. key \<in> ?key ` positions) \<le> ?key other" by (rule Least_le)
  qed
  obtain least where least: "least \<in> positions" "?key least = (LEAST key. key \<in> ?key ` positions)"
    by (rule imageE[OF least_key]) (rule that, assumption, simp)
  show ?thesis
  proof (rule bexI[OF _ least(1)], intro ballI)
    fix other
    assume "other \<in> positions"
    then have "?key least \<le> ?key other" using below[of other] least(2) by simp
    then show "least \<le> other" by (rule position_le_pair[THEN iffD2])
  qed
qed

definition path_term :: "path_store \<Rightarrow> data_path \<Rightarrow> nat" where
  "path_term store path = on_disk_term (path_on_disk_state store path)"

definition path_position :: "path_store \<Rightarrow> data_path \<Rightarrow> position" where
  "path_position store path = on_disk_position (path_on_disk_state store path)"

definition guarantee_term :: "path_store \<Rightarrow> data_path set \<Rightarrow> nat" where
  "guarantee_term store paths = (if paths = {} then 0 else Inf (path_term store ` paths))"

definition guarantee_position :: "path_store \<Rightarrow> data_path set \<Rightarrow> position" where
  "guarantee_position store paths =
    (if paths = {} then position_zero
     else SOME least. (\<exists>path\<in>paths. path_position store path = least)
          \<and> (\<forall>path\<in>paths. least \<le> path_position store path))"

definition guarantee_of_paths :: "path_store \<Rightarrow> data_path set \<Rightarrow> nat \<times> position" where
  "guarantee_of_paths store paths = (guarantee_term store paths, guarantee_position store paths)"

lemma guarantee_of_paths_fst[simp]: "fst (guarantee_of_paths store paths) = guarantee_term store paths"
  by (simp add: guarantee_of_paths_def)

lemma guarantee_of_paths_snd[simp]: "snd (guarantee_of_paths store paths) = guarantee_position store paths"
  by (simp add: guarantee_of_paths_def)

lemma guarantee_term_spec:
  assumes "paths \<noteq> {}"
  shows "(\<exists>path\<in>paths. path_term store path = guarantee_term store paths)
         \<and> (\<forall>path\<in>paths. guarantee_term store paths \<le> path_term store path)"
proof -
  have attained: "guarantee_term store paths \<in> path_term store ` paths"
    unfolding guarantee_term_def using assms by (simp, intro Inf_nat_def1) blast
  have lower: "\<And>path. path \<in> paths \<Longrightarrow> guarantee_term store paths \<le> path_term store path"
    unfolding guarantee_term_def using assms by (auto intro!: cInf_lower bdd_belowI[of _ 0])
  show ?thesis using attained lower by auto
qed

lemma guarantee_position_spec:
  assumes "paths \<noteq> {}"
  shows "(\<exists>path\<in>paths. path_position store path = guarantee_position store paths)
         \<and> (\<forall>path\<in>paths. guarantee_position store paths \<le> path_position store path)"
proof -
  have exists: "\<exists>least. (\<exists>path\<in>paths. path_position store path = least)
                        \<and> (\<forall>path\<in>paths. least \<le> path_position store path)"
    using position_least_exists[of "path_position store ` paths"] assms by auto
  show ?thesis unfolding guarantee_position_def using assms someI_ex[OF exists] by simp
qed

lemma guarantee_of_paths_empty:
  "guarantee_of_paths store {} = (on_disk_term no_on_disk_state, on_disk_position no_on_disk_state)"
  by (simp add: guarantee_of_paths_def guarantee_term_def guarantee_position_def no_on_disk_state_def)

text \<open>
  If every path holds the same on-disk state then the guarantee is its term and position. If a lower bound is attained by some path then it is the least,
  and conversely (each component).
\<close>

lemma guarantee_of_paths_const:
  assumes nonempty: "paths \<noteq> {}" and same: "\<And>path. path \<in> paths \<Longrightarrow> path_on_disk_state store path = on_disk_state"
  shows "guarantee_of_paths store paths = (on_disk_term on_disk_state, on_disk_position on_disk_state)"
proof -
  obtain path_term_holder where holder: "path_term_holder \<in> paths"
    "path_term store path_term_holder = guarantee_term store paths" using guarantee_term_spec[OF nonempty] by blast
  obtain path_position_holder where holder_position: "path_position_holder \<in> paths"
    "path_position store path_position_holder = guarantee_position store paths" using guarantee_position_spec[OF nonempty] by blast
  show ?thesis
    using holder holder_position same unfolding guarantee_of_paths_def path_term_def path_position_def by simp
qed

lemma guarantee_term_iff:
  assumes nonempty: "paths \<noteq> {}" and lower: "\<And>path. path \<in> paths \<Longrightarrow> bound \<le> path_term store path"
  shows "guarantee_term store paths = bound \<longleftrightarrow> (\<exists>path\<in>paths. path_term store path = bound)"
proof
  assume "guarantee_term store paths = bound"
  then show "\<exists>path\<in>paths. path_term store path = bound" using guarantee_term_spec[OF nonempty] by metis
next
  assume "\<exists>path\<in>paths. path_term store path = bound"
  then obtain path where path: "path \<in> paths" "path_term store path = bound" by blast
  obtain other where other: "other \<in> paths" "path_term store other = guarantee_term store paths"
    using guarantee_term_spec[OF nonempty] by blast
  show "guarantee_term store paths = bound"
    using guarantee_term_spec[OF nonempty] path other lower[OF other(1)] by (metis order_antisym)
qed

lemma guarantee_position_iff:
  assumes nonempty: "paths \<noteq> {}" and lower: "\<And>path. path \<in> paths \<Longrightarrow> bound \<le> path_position store path"
  shows "guarantee_position store paths = bound \<longleftrightarrow> (\<exists>path\<in>paths. path_position store path = bound)"
proof
  assume "guarantee_position store paths = bound"
  then show "\<exists>path\<in>paths. path_position store path = bound" using guarantee_position_spec[OF nonempty] by metis
next
  assume "\<exists>path\<in>paths. path_position store path = bound"
  then obtain path where path: "path \<in> paths" "path_position store path = bound" by blast
  obtain other where other: "other \<in> paths" "path_position store other = guarantee_position store paths"
    using guarantee_position_spec[OF nonempty] by blast
  show "guarantee_position store paths = bound"
    using guarantee_position_spec[OF nonempty] path other lower[OF other(1)] by (metis order_antisym)
qed

text \<open>
  \<^bold>\<open>The guarantee of a node.\<close> \<open>node_guarantee state node\<close> is the guarantee of the copies on the recorded paths of \<open>node\<close>. Its relation to the stored persisted state is proved in \<open>Persisted_State\<close>.
\<close>

definition node_guarantee :: "java_state \<Rightarrow> node \<Rightarrow> nat \<times> position" where
  "node_guarantee state node = guarantee_of_paths (java_copies state node) (java_recorded state node)"

text \<open>
  \<^bold>\<open>The guarantee as an on-disk state.\<close> \<open>guarantee_state store paths\<close> is a copy on \<open>paths\<close> of least rank, whose term is the least term of the copies on \<open>paths\<close> (\<open>guarantee_term\<close>), and the empty on-disk state if no path is given or some path holds nothing. Why it is a state and not a pair, and what it satisfies in the reachable states (\<open>java_guarantee_state\<close>), is in \<open>Persisted_State\<close>.
\<close>

definition guarantee_state :: "path_store \<Rightarrow> data_path set \<Rightarrow> on_disk_state" where
  "guarantee_state store paths =
    (if paths = {} \<or> (\<exists>path\<in>paths. store path = None) then no_on_disk_state
     else (SOME best. (\<exists>path\<in>paths. store path = Some best)
           \<and> (\<forall>path\<in>paths. \<forall>copy. store path = Some copy \<longrightarrow> on_disk_state_order best \<le> on_disk_state_order copy))
          \<lparr>on_disk_term := guarantee_term store paths\<rparr>)"

definition node_guarantee_state :: "java_state \<Rightarrow> node \<Rightarrow> on_disk_state" where
  "node_guarantee_state state node = guarantee_state (java_copies state node) (java_recorded state node)"

text \<open>
  \<open>java_to_starting state node action remaining\<close> is \<open>state\<close> in which \<open>node\<close> is starting up and writing \<open>action\<close>,
  with the paths \<open>remaining\<close> still to reach. This is the first step of every start: the process has restarted, so the
  in-memory state of the node is gone, and what stays is its paths and the persisted state. The new process has
  a new ephemeral ID, which Java makes before it writes anything, so this is where the ID is bumped: it is one more than the ID of
  the incarnation that the node had, or of the start that this one interrupts. A node that has never started has nothing
  on any path and the ID 0, so it starts up with the ID 1. A node that is decommissioned stays as it is.
  \<open>java_finish_start state node new_role read_state paths\<close> is the last step: the node, which is starting up, starts running with
  the in-memory state that it read, which is \<open>read_state\<close> as seen by a node with role \<open>new_role\<close>, and the ephemeral ID that it
  was given when it started up, with \<open>paths\<close> as its active paths. A node that starts as coordinating-only has written
  nothing: it keeps the persisted state that it had (which, for a node that has never started, is the empty persisted state
  \<open>unstarted_persisted_state\<close>), and its in-memory state is the on-disk state that it read, which a restart finds ahead of the persisted
  one, and it keeps its recorded paths. Any other node has written the on-disk state that it read to every path, and that is its
  persisted state, and its recorded paths are \<open>paths\<close> (a node that has never started, whose paths hold nothing and whose
  persisted state is the empty on-disk state, records the paths that it is given in the same way; and when the start has written
  the paths, the last step of the write sets the recorded paths again, see \<open>Java_Writer_completeCommit\<close>).
\<close>

text \<open>
  The persisted state that a start is writing: the on-disk state that it read.
\<close>

fun start_on_disk_state :: "java_action \<Rightarrow> on_disk_state" where
  "start_on_disk_state (Java_GatewayMetaState_start node new_role paths read_state) = read_state"
| "start_on_disk_state action = unstarted_persisted_state"

fun lifecycle_to_starting_keep :: "java_action \<Rightarrow> data_path set \<Rightarrow> node_lifecycle \<Rightarrow> node_lifecycle" where
  "lifecycle_to_starting_keep action remaining Never_Started =
    Starting
        \<lparr>
          paths_persisted_state = unstarted_persisted_state,
          paths_copies          = (\<lambda>_. None),
          paths_active          = {},
          paths_recorded        = {},
          paths_pending         = Some (action, start_on_disk_state action),
          paths_remaining       = remaining,
          paths_failed          = False
        \<rparr>
        (start_on_disk_state action)
        (Suc 0)"
| "lifecycle_to_starting_keep action remaining (Started paths memory) =
    Starting
        (paths\<lparr>
          paths_persisted_state := running_persisted_state memory (paths_persisted_state paths),
          paths_pending         := Some (action, start_on_disk_state action),
          paths_remaining       := remaining,
          paths_failed          := False
        \<rparr>)
        (start_on_disk_state action)
        (Suc (ephemeral_id memory))"
| "lifecycle_to_starting_keep action remaining (Starting paths loaded ephemeral) =
    Starting
        (paths\<lparr>
          paths_pending   := Some (action, start_on_disk_state action),
          paths_remaining := remaining,
          paths_failed    := False
        \<rparr>)
        (start_on_disk_state action)
        (Suc ephemeral)"
| "lifecycle_to_starting_keep action remaining Decommissioned = Decommissioned"

definition java_to_starting_keep :: "java_state \<Rightarrow> node \<Rightarrow> java_action \<Rightarrow> data_path set \<Rightarrow> java_state" where
  "java_to_starting_keep state node action remaining =
    state\<lparr>java_node := (java_node state)(node := lifecycle_to_starting_keep
                                                     action
                                                     remaining
                                                     (java_node state node))\<rparr>"

lemma java_node_to_starting_keep:
  "java_node (java_to_starting_keep state node action remaining) other
    = (if other = node then lifecycle_to_starting_keep action remaining (java_node state node) else java_node state other)"
  by (simp add: java_to_starting_keep_def)

lemma java_to_starting_keep_messages[simp]:
  "java_messages (java_to_starting_keep state node action remaining) = java_messages state"
  by (simp add: java_to_starting_keep_def)

lemma java_to_starting_keep_other[simp]:
  assumes "other \<noteq> node"
  shows "java_memory (java_to_starting_keep state node action remaining) other = java_memory state other"
    "java_persisted_state (java_to_starting_keep state node action remaining) other = java_persisted_state state other"
    "java_copies (java_to_starting_keep state node action remaining) other = java_copies state other"
    "java_active (java_to_starting_keep state node action remaining) other = java_active state other"
    "java_recorded (java_to_starting_keep state node action remaining) other = java_recorded state other"
    "java_pending (java_to_starting_keep state node action remaining) other = java_pending state other"
    "java_target (java_to_starting_keep state node action remaining) other = java_target state other"
    "java_remaining (java_to_starting_keep state node action remaining) other = java_remaining state other"
    "java_failed (java_to_starting_keep state node action remaining) other = java_failed state other"
    "java_started (java_to_starting_keep state node action remaining) other = java_started state other"
    "java_running (java_to_starting_keep state node action remaining) other = java_running state other"
    "java_starting (java_to_starting_keep state node action remaining) other = java_starting state other"
    "java_decommissioned (java_to_starting_keep state node action remaining) other = java_decommissioned state other"
  using assms
  by (simp_all add: java_node_to_starting_keep java_memory_def java_persisted_state_def java_copies_def java_active_def
        java_recorded_def java_pending_def java_target_def java_remaining_def java_failed_def java_started_def java_running_def
        java_starting_def java_decommissioned_def)

lemma java_to_starting_keep_decommissioned:
  assumes "java_decommissioned state node"
  shows "java_to_starting_keep state node action remaining = state"
proof -
  have "lifecycle_to_starting_keep action remaining (java_node state node) = java_node state node"
    using assms by (simp add: java_decommissioned_def)
  then show ?thesis by (simp add: java_to_starting_keep_def)
qed

lemma java_to_starting_keep_same:
  assumes "java_started state node"
  shows "java_memory (java_to_starting_keep state node action remaining) node
         = starting_memory (start_on_disk_state action) (Suc (ephemeral_id (java_memory state node)))
         \<and> java_persisted_state (java_to_starting_keep state node action remaining) node = java_persisted_state state node
         \<and> java_copies (java_to_starting_keep state node action remaining) node = java_copies state node
         \<and> java_active (java_to_starting_keep state node action remaining) node = java_active state node
         \<and> java_recorded (java_to_starting_keep state node action remaining) node = java_recorded state node
         \<and> java_pending (java_to_starting_keep state node action remaining) node = Some action
         \<and> java_target (java_to_starting_keep state node action remaining) node = Some (start_on_disk_state action)
         \<and> java_remaining (java_to_starting_keep state node action remaining) node = remaining
         \<and> java_failed (java_to_starting_keep state node action remaining) node = False
         \<and> java_started (java_to_starting_keep state node action remaining) node
         \<and> \<not> java_running (java_to_starting_keep state node action remaining) node
         \<and> java_starting (java_to_starting_keep state node action remaining) node
         \<and> \<not> java_decommissioned (java_to_starting_keep state node action remaining) node"
proof (cases "java_node state node")
  case Never_Started
  then show ?thesis using assms by (simp add: java_started_def)
next
  case Started
  then show ?thesis
    by (simp_all add: java_node_to_starting_keep java_memory_def java_persisted_state_def java_copies_def java_active_def
          java_recorded_def java_pending_def java_target_def java_remaining_def java_failed_def java_started_def java_running_def
          java_starting_def java_decommissioned_def)
next
  case Starting
  then show ?thesis
    by (simp_all add: java_node_to_starting_keep java_memory_def java_persisted_state_def java_copies_def java_active_def
          java_recorded_def java_pending_def java_target_def java_remaining_def java_failed_def java_started_def java_running_def
          java_starting_def java_decommissioned_def)
next
  case Decommissioned
  then show ?thesis using assms by (simp add: java_started_def)
qed

lemma java_to_starting_keep_copies[simp]:
  "java_copies (java_to_starting_keep state node action remaining) other = java_copies state other"
  by (cases "other = node"; cases "java_node state node")
     (simp_all add: java_node_to_starting_keep java_copies_def)

lemma java_to_starting_keep_persisted_state[simp]:
  "java_persisted_state (java_to_starting_keep state node action remaining) other = java_persisted_state state other"
  by (cases "other = node"; cases "java_node state node")
     (simp_all add: java_node_to_starting_keep java_persisted_state_def)

lemma java_to_starting_keep_recorded[simp]:
  "java_recorded (java_to_starting_keep state node action remaining) other = java_recorded state other"
  by (cases "other = node"; cases "java_node state node")
     (simp_all add: java_node_to_starting_keep java_recorded_def)


text \<open>
  \<open>java_to_starting state node action remaining\<close> is the first step of a start as the model has it: \<open>java_to_starting_keep\<close> followed by the update of the stored persisted state to what the recorded paths guarantee (\<open>lifecycle_to_starting\<close> stores
  \<open>guarantee_state\<close> of the copies and the recorded paths of the node that it makes starting up, a function of the paths and nothing else). The in-memory state of a node that is starting up is built once, here, from the state that the start reads
  (\<open>starting_memory\<close>), and does not follow the stored persisted state. This is bookkeeping of the model, as for every step of a write that is not the last (\<open>java_with_guarantee\<close>, in \<open>Data_Paths\<close>):
  the stored persisted state of a node that reads it follows what the paths guarantee a restart, and Java does not change. \<open>java_to_starting_eq\<close> in \<open>Data_Paths\<close> says that this is \<open>java_to_starting_keep\<close> followed by \<open>java_with_guarantee\<close>.
\<close>

fun lifecycle_to_starting :: "java_action \<Rightarrow> data_path set \<Rightarrow> node_lifecycle \<Rightarrow> node_lifecycle" where
  "lifecycle_to_starting action remaining Never_Started
   = lifecycle_to_starting_keep action remaining Never_Started"
| "lifecycle_to_starting action remaining (Started paths memory) =
    Starting
        (paths\<lparr>
          paths_persisted_state := guarantee_state (paths_copies paths) (paths_recorded paths),
          paths_pending         := Some (action, start_on_disk_state action),
          paths_remaining       := remaining,
          paths_failed          := False
        \<rparr>)
        (start_on_disk_state action)
        (Suc (ephemeral_id memory))"
| "lifecycle_to_starting action remaining (Starting paths loaded ephemeral) =
    Starting
        (paths\<lparr>
          paths_persisted_state := guarantee_state (paths_copies paths) (paths_recorded paths),
          paths_pending         := Some (action, start_on_disk_state action),
          paths_remaining       := remaining,
          paths_failed          := False
        \<rparr>)
        (start_on_disk_state action)
        (Suc ephemeral)"
| "lifecycle_to_starting action remaining Decommissioned = Decommissioned"

definition java_to_starting :: "java_state \<Rightarrow> node \<Rightarrow> java_action \<Rightarrow> data_path set \<Rightarrow> java_state" where
  "java_to_starting state node action remaining =
    state\<lparr>java_node := (java_node state)(node := lifecycle_to_starting
                                                     action
                                                     remaining
                                                     (java_node state node))\<rparr>"

lemma java_node_to_starting:
  "java_node (java_to_starting state node action remaining) other
    = (if other = node then lifecycle_to_starting action remaining (java_node state node) else java_node state other)"
  by (simp add: java_to_starting_def)

lemma java_to_starting_messages[simp]:
  "java_messages (java_to_starting state node action remaining) = java_messages state"
  by (simp add: java_to_starting_def)

lemma java_to_starting_copies[simp]:
  "java_copies (java_to_starting state node action remaining) other = java_copies state other"
  by (cases "other = node"; cases "java_node state node")
     (simp_all add: java_node_to_starting java_copies_def)

lemma java_to_starting_recorded[simp]:
  "java_recorded (java_to_starting state node action remaining) other = java_recorded state other"
  by (cases "other = node"; cases "java_node state node")
     (simp_all add: java_node_to_starting java_recorded_def)

lemma java_to_starting_persisted_state_other[simp]:
  "other \<noteq> node \<Longrightarrow> java_persisted_state (java_to_starting state node action remaining) other = java_persisted_state state other"
  by (simp add: java_node_to_starting java_persisted_state_def)

lemma java_to_starting_memory_other[simp]:
  "other \<noteq> node \<Longrightarrow> java_memory (java_to_starting state node action remaining) other = java_memory state other"
  by (simp add: java_node_to_starting java_memory_def)


definition java_finish_start ::
  "java_state \<Rightarrow> node \<Rightarrow> role \<Rightarrow> on_disk_state \<Rightarrow> data_path set \<Rightarrow> java_state" where
  "java_finish_start state node new_role read_state paths =
    java_start
        state
        node
        (if new_role = Coordinating_Only then java_persisted_state state node else read_state)
        ((memory_of_persisted_state new_role read_state)\<lparr>ephemeral_id := java_ephemeral_id state node\<rparr>)
        paths
        (if new_role = Coordinating_Only then java_recorded state node else paths)"

text \<open>
  Persisting the persisted state and the memory that a node already has changes nothing.
\<close>

lemma java_set_same:
  assumes "java_running state node"
  shows "java_set state node (java_persisted_state state node) (java_memory state node) = state"
proof (cases "java_node state node")
  case (Started paths memory)
  then show ?thesis
    by (cases paths)
       (simp add: java_set_def java_memory_def java_persisted_state_def running_persisted_state_def java_stored_persisted_state_def java_copies_def java_active_def java_recorded_def
                  java_pending_def java_writing_def java_remaining_def java_failed_def fun_upd_idem_iff)
qed (use assms in \<open>simp_all add: java_running_def\<close>)

text \<open>
  A node that has not started, or that is decommissioned, has the role of a coordinating-only
  node, as far as the accessors go. So a node with any other role has started.
\<close>

lemma java_started_of_role:
  "node_role (java_memory state node) \<noteq> Coordinating_Only \<Longrightarrow> java_started state node"
  by (cases "java_node state node") (simp_all add: java_memory_def java_started_def unstarted_memory_def)

lemma java_running_started[simp]: "java_running state node \<Longrightarrow> java_started state node"
  by (auto simp: java_running_def java_started_def)

lemma java_running_of_role:
  "node_role (java_memory state node) \<noteq> Coordinating_Only \<Longrightarrow> java_running state node"
  by (cases "java_node state node")
     (simp_all add: java_memory_def java_running_def unstarted_memory_def memory_of_persisted_state_def)

lemma java_running_of_won:
  "election_won (java_memory state node) \<Longrightarrow> java_running state node"
  by (cases "java_node state node")
     (simp_all add: java_memory_def java_running_def unstarted_memory_def memory_of_persisted_state_def)

lemma java_started_of_won:
  "election_won (java_memory state node) \<Longrightarrow> java_started state node"
  by (cases "java_node state node") (simp_all add: java_memory_def java_started_def unstarted_memory_def)

lemma java_started_memory[simp]:
  "java_started state node \<Longrightarrow> \<not> java_decommissioned state node"
  by (auto simp: java_started_def java_decommissioned_def)

text \<open>
  The node that a call is made on. A call changes only the state of this node, apart from the messages.
  \<open>write_action action\<close> says that the call \<open>action\<close> is one of the calls of \<open>CoordinationState\<close> that write the
  persisted state of a master-eligible node, through its \<open>LucenePersistedState\<close>, to every path: the bootstrap,
  a vote, the acceptance of a publication, and the commit. So are a write of the worker of an \<open>AsyncPersistedState\<close>
  and the start of a node that is not coordinating-only, whose \<open>LucenePersistedState\<close> writes the state that it
  read to every path (\<open>Java_GatewayMetaState_start\<close>); a coordinating-only node writes nothing when it starts.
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
| "action_node (Java_CoordinationState_handleJoin
                    voter
                    voter_role
                    candidate
                    join_term
                    voter_position)
   =
    candidate"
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
| "action_node (Java_GatewayMetaState_start node new_role paths read_state) = node"
| "action_node (Java_Writer_prepareCommit action) = action_node action"
| "action_node (Java_Writer_completeCommit action path) = action_node action"
| "action_node (Java_Writer_completeCommit_fails action) = action_node action"
| "action_node (Java_Decommission node) = node"
| "action_node (Java_AsyncPersistedState_doRun_claim node) = node"
| "action_node (Java_AsyncPersistedState_doRun_setCurrentTerm node) = node"
| "action_node (Java_AsyncPersistedState_doRun_setLastAcceptedState node) = node"

text \<open>
  \<open>is_start action\<close> says that \<open>action\<close> is the start of a node. \<open>writer_paths state action\<close> is the set of paths that the
  steps of the write \<open>action\<close> have to reach: the paths that a node is started with, or else the active paths of the node.
\<close>

fun is_start :: "java_action \<Rightarrow> bool" where
  "is_start (Java_GatewayMetaState_start node new_role paths read_state) = True"
| "is_start action = False"

fun writer_paths :: "java_state \<Rightarrow> java_action \<Rightarrow> data_path set" where
  "writer_paths state (Java_GatewayMetaState_start node new_role paths read_state) = paths"
| "writer_paths state action = java_active state (action_node action)"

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
| "write_action (Java_GatewayMetaState_start node new_role paths read_state) = (new_role \<noteq> Coordinating_Only)"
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

text \<open>
  Persisting what the node already persists, with an in-memory state that has the role and the \<open>completed_persisted_state\<close> that the node has,
  and that is not master-eligible, changes nothing that \<open>java_persisted_state\<close> says.
\<close>

lemma java_set_nonmaster_same:
  assumes running: "java_running state node"
  assumes nonmaster: "node_role mem \<noteq> Master_Eligible"
  assumes role: "node_role mem = node_role (java_memory state node)"
  assumes completed: "completed_persisted_state mem = completed_persisted_state (java_memory state node)"
  shows "java_persisted_state (java_set state node (java_persisted_state state node) mem) node = java_persisted_state state node"
proof -
  obtain paths memory where node: "java_node state node = Started paths memory" using running by (auto simp: java_running_def)
  have fields: "node_role mem = node_role memory" "completed_persisted_state mem = completed_persisted_state memory"
    using role completed node by (simp_all add: java_memory_def)
  have lhs: "java_persisted_state (java_set state node (java_persisted_state state node) mem) node
             = running_persisted_state mem
                 (if node_role mem = Master_Eligible \<or> node_role mem = Data_Only then java_stored_persisted_state state node
                  else java_persisted_state state node)"
    by simp
  have rhs: "java_persisted_state state node = running_persisted_state memory (paths_persisted_state paths)"
    by (simp add: java_persisted_state_def node)
  have stored: "java_stored_persisted_state state node = paths_persisted_state paths"
    by (simp add: java_stored_persisted_state_def node)
  show ?thesis
    unfolding lhs rhs
    using nonmaster fields
    by (cases "node_role memory") (simp_all add: running_persisted_state_def stored)
qed

lemma java_pending_started: "java_pending state node \<noteq> None \<Longrightarrow> java_started state node"
  by (cases "java_node state node") (simp_all add: java_pending_def java_started_def)

lemma java_pending_target: "java_pending state node = Some action \<Longrightarrow> \<exists>target. java_target state node = Some target"
  by (cases "java_node state node") (auto simp: java_pending_def java_target_def)

end
