theory Model
  imports Base
begin

section \<open>Method-boundary model of CoordinationState.java\<close>

text \<open>
  A transcription of \<open>CoordinationState.java\<close> at the boundaries of its method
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
    \<open>claim_pair\<close> describe what the paths of a node can hold. They are proved to hold in every reachable state
    (\<open>Copies\<close>), so the only contract of a restart is \<open>restart_paths_ok\<close>.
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
  The lifecycle of a node. A node that has never started has no state: it has no disk and no
  in-memory state, and no call except \<open>Java_GatewayMetaState_start\<close> or \<open>Java_Decommission\<close> does anything to it.
  The first \<open>Java_GatewayMetaState_start\<close> starts it, from an empty disk. A started node has what it has written to disk, to every one of its
  data paths (\<open>node_paths\<close>), and its in-memory state, and a restart replaces its in-memory state with what
  it reads back from the data paths that it is given. A decommissioned node has no state any more, and is never started again: nothing
  restarts it, and nothing else does anything to it. Each start gives the node a new ephemeral ID.
\<close>

datatype node_lifecycle =
    Never_Started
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

definition unstarted_disk :: "on_disk_state" where
  "unstarted_disk =
    \<lparr>
      disk_term                    = 0,
      disk_position                = position_zero,
      disk_value                   = undefined,
      disk_accepted_configuration  = {},
      disk_committed_configuration = {}
    \<rparr>"

definition unstarted_memory :: "node_memory_state" where
  "unstarted_memory =
    \<lparr>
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
      node_role                      = Coordinating_Only,
      new_current_term_queued                    = False,
      new_state_queued                   = False,
      claimed_term                   = None,
      claimed_state                  = None,
      startup_persisted              = None,
      ephemeral_id                   = 0
    \<rparr>"

definition java_memory :: "java_state \<Rightarrow> node \<Rightarrow> node_memory_state" where
  "java_memory state node =
    (case java_node state node of Started _ memory \<Rightarrow> memory | _ \<Rightarrow> unstarted_memory)"

definition java_disk :: "java_state \<Rightarrow> node \<Rightarrow> on_disk_state" where
  "java_disk state node =
    (case java_node state node of Started paths _ \<Rightarrow> paths_acked paths | _ \<Rightarrow> unstarted_disk)"

text \<open>
  What the data paths of a node hold, and which of them the node writes to. A node that has not started has
  nothing on any path and no active paths, and neither has a node that is decommissioned.
\<close>

definition java_copies :: "java_state \<Rightarrow> node \<Rightarrow> path_store" where
  "java_copies state node =
    (case java_node state node of Started paths _ \<Rightarrow> paths_copies paths | _ \<Rightarrow> (\<lambda>_. None))"

definition java_active :: "java_state \<Rightarrow> node \<Rightarrow> data_path set" where
  "java_active state node =
    (case java_node state node of Started paths _ \<Rightarrow> paths_active paths | _ \<Rightarrow> {})"

definition java_pending :: "java_state \<Rightarrow> node \<Rightarrow> java_action option" where
  "java_pending state node =
    (case java_node state node of Started paths _ \<Rightarrow> paths_pending paths | _ \<Rightarrow> None)"

definition java_remaining :: "java_state \<Rightarrow> node \<Rightarrow> data_path set" where
  "java_remaining state node =
    (case java_node state node of Started paths _ \<Rightarrow> paths_remaining paths | _ \<Rightarrow> {})"

definition java_failed :: "java_state \<Rightarrow> node \<Rightarrow> bool" where
  "java_failed state node =
    (case java_node state node of Started paths _ \<Rightarrow> paths_failed paths | _ \<Rightarrow> False)"

definition java_started :: "java_state \<Rightarrow> node \<Rightarrow> bool" where
  "java_started state node \<longleftrightarrow> (\<exists>disk memory. java_node state node = Started disk memory)"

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
  \<open>java_start state node disk memory paths\<close> is \<open>state\<close> with \<open>node\<close> started with the given disk and in-memory
  state, and the set \<open>paths\<close> of active paths. The disk is written to every active path, and the other paths keep
  what they held.

  \<open>java_set state node disk memory\<close> acknowledges \<open>disk\<close> and replaces the in-memory state of \<open>node\<close>, which keeps its
  active paths and the write that is in progress, or that has failed. If \<open>disk\<close> is not the disk that the node
  already had, then the paths are written with it, as the writer of a node that is not master-eligible does, and as
  the steps of a write of a master-eligible node have already done. If it is, then the paths keep what they hold,
  so that what a failed write left behind survives the calls of the node that do not write.
\<close>

text \<open>
  \<^bold>\<open>Java.\<close> The constructor of \<open>LucenePersistedState\<close> writes the state that it is given to every path
  (\<^url>\<open>https://github.com/elastic/elasticsearch/blob/be75010224a4bb68f3ef58f00851d4901fd6db0d/server/src/main/java/org/elasticsearch/gateway/GatewayMetaState.java#L601\<close>),
  and \<open>setCurrentTerm\<close> and \<open>setLastAcceptedState\<close> write the new state to every path before they return
  (\<^url>\<open>https://github.com/elastic/elasticsearch/blob/be75010224a4bb68f3ef58f00851d4901fd6db0d/server/src/main/java/org/elasticsearch/gateway/GatewayMetaState.java#L646\<close>,
  \<^url>\<open>https://github.com/elastic/elasticsearch/blob/be75010224a4bb68f3ef58f00851d4901fd6db0d/server/src/main/java/org/elasticsearch/gateway/GatewayMetaState.java#L674\<close>).
\<close>

definition java_start ::
  "java_state \<Rightarrow> node \<Rightarrow> on_disk_state \<Rightarrow> node_memory_state \<Rightarrow> data_path set \<Rightarrow> java_state" where
  "java_start state node disk memory paths =
    state\<lparr>java_node := (java_node state)(node := Started
      \<lparr>
        paths_acked     = disk,
        paths_copies    = write_paths (java_copies state node) paths disk,
        paths_active    = paths,
        paths_pending   = None,
        paths_remaining = {},
        paths_failed    = False
      \<rparr>
      memory)\<rparr>"

definition java_set ::
  "java_state \<Rightarrow> node \<Rightarrow> on_disk_state \<Rightarrow> node_memory_state \<Rightarrow> java_state" where
  "java_set state node disk memory =
    state\<lparr>java_node := (java_node state)(node := Started
      \<lparr>
        paths_acked     = disk,
        paths_copies    = (if disk = java_disk state node
                           then java_copies state node
                           else write_paths (java_copies state node) (java_active state node) disk),
        paths_active    = java_active state node,
        paths_pending   = java_pending state node,
        paths_remaining = java_remaining state node,
        paths_failed    = java_failed state node
      \<rparr>
      memory)\<rparr>"

lemma java_start_simps[simp]:
  "java_memory (java_start state node disk memory paths) node = memory"
  "java_disk (java_start state node disk memory paths) node = disk"
  "other \<noteq> node \<Longrightarrow> java_memory (java_start state node disk memory paths) other = java_memory state other"
  "other \<noteq> node \<Longrightarrow> java_disk (java_start state node disk memory paths) other = java_disk state other"
  "java_messages (java_start state node disk memory paths) = java_messages state"
  "java_started (java_start state node disk memory paths) node"
  "other \<noteq> node \<Longrightarrow> java_started (java_start state node disk memory paths) other = java_started state other"
  "\<not> java_decommissioned (java_start state node disk memory paths) node"
  "other \<noteq> node \<Longrightarrow> java_decommissioned (java_start state node disk memory paths) other = java_decommissioned state other"
  "other \<noteq> node \<Longrightarrow> java_node (java_start state node disk memory paths) other = java_node state other"
  "java_active (java_start state node disk memory paths) node = paths"
  "java_copies (java_start state node disk memory paths) node
   = write_paths (java_copies state node) paths disk"
  "other \<noteq> node \<Longrightarrow> java_active (java_start state node disk memory paths) other = java_active state other"
  "other \<noteq> node \<Longrightarrow> java_copies (java_start state node disk memory paths) other = java_copies state other"
  "java_pending (java_start state node disk memory paths) node = None"
  "other \<noteq> node \<Longrightarrow> java_pending (java_start state node disk memory paths) other = java_pending state other"
  "java_remaining (java_start state node disk memory paths) node = {}"
  "other \<noteq> node \<Longrightarrow> java_remaining (java_start state node disk memory paths) other = java_remaining state other"
  "java_failed (java_start state node disk memory paths) node = False"
  "other \<noteq> node \<Longrightarrow> java_failed (java_start state node disk memory paths) other = java_failed state other"
  by (simp_all add: java_start_def java_memory_def java_disk_def java_started_def java_decommissioned_def
        java_copies_def java_active_def java_pending_def java_remaining_def java_failed_def)

lemma java_set_simps[simp]:
  "java_memory (java_set state node disk memory) node = memory"
  "java_disk (java_set state node disk memory) node = disk"
  "other \<noteq> node \<Longrightarrow> java_memory (java_set state node disk memory) other = java_memory state other"
  "other \<noteq> node \<Longrightarrow> java_disk (java_set state node disk memory) other = java_disk state other"
  "java_messages (java_set state node disk memory) = java_messages state"
  "java_started (java_set state node disk memory) node"
  "other \<noteq> node \<Longrightarrow> java_started (java_set state node disk memory) other = java_started state other"
  "\<not> java_decommissioned (java_set state node disk memory) node"
  "other \<noteq> node \<Longrightarrow> java_decommissioned (java_set state node disk memory) other = java_decommissioned state other"
  "other \<noteq> node \<Longrightarrow> java_node (java_set state node disk memory) other = java_node state other"
  "java_active (java_set state node disk memory) node = java_active state node"
  "java_copies (java_set state node disk memory) node
   = (if disk = java_disk state node
      then java_copies state node
      else write_paths (java_copies state node) (java_active state node) disk)"
  "other \<noteq> node \<Longrightarrow> java_active (java_set state node disk memory) other = java_active state other"
  "other \<noteq> node \<Longrightarrow> java_copies (java_set state node disk memory) other = java_copies state other"
  "java_pending (java_set state node disk memory) node = java_pending state node"
  "other \<noteq> node \<Longrightarrow> java_pending (java_set state node disk memory) other = java_pending state other"
  "java_remaining (java_set state node disk memory) node = java_remaining state node"
  "other \<noteq> node \<Longrightarrow> java_remaining (java_set state node disk memory) other = java_remaining state other"
  "java_failed (java_set state node disk memory) node = java_failed state node"
  "other \<noteq> node \<Longrightarrow> java_failed (java_set state node disk memory) other = java_failed state other"
  by (simp_all add: java_set_def java_memory_def java_disk_def java_started_def java_decommissioned_def
        java_copies_def java_active_def java_pending_def java_remaining_def java_failed_def)

lemma java_set_messages[simp]:
  "java_memory (state\<lparr>java_messages := new_messages\<rparr>) node = java_memory state node"
  "java_disk (state\<lparr>java_messages := new_messages\<rparr>) node = java_disk state node"
  "java_started (state\<lparr>java_messages := new_messages\<rparr>) node = java_started state node"
  "java_decommissioned (state\<lparr>java_messages := new_messages\<rparr>) node = java_decommissioned state node"
  "java_node (state\<lparr>java_messages := new_messages\<rparr>) node = java_node state node"
  "java_copies (state\<lparr>java_messages := new_messages\<rparr>) node = java_copies state node"
  "java_active (state\<lparr>java_messages := new_messages\<rparr>) node = java_active state node"
  "java_pending (state\<lparr>java_messages := new_messages\<rparr>) node = java_pending state node"
  "java_remaining (state\<lparr>java_messages := new_messages\<rparr>) node = java_remaining state node"
  "java_failed (state\<lparr>java_messages := new_messages\<rparr>) node = java_failed state node"
  by (simp_all add: java_memory_def java_disk_def java_started_def java_decommissioned_def java_copies_def
        java_active_def java_pending_def java_remaining_def java_failed_def)

text \<open>
  \<open>java_with_copies state node copies\<close> is \<open>state\<close> in which the paths of \<open>node\<close> hold \<open>copies\<close>, if \<open>node\<close> has
  started. It changes nothing else.
\<close>

fun lifecycle_with_copies :: "path_store \<Rightarrow> node_lifecycle \<Rightarrow> node_lifecycle" where
  "lifecycle_with_copies copies Never_Started = Never_Started"
| "lifecycle_with_copies copies (Started paths memory) = Started (paths\<lparr>paths_copies := copies\<rparr>) memory"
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

lemma java_with_copies_disk[simp]:
  "java_disk (java_with_copies state node copies) other = java_disk state other"
  by (cases "other = node"; cases "java_node state node"; cases "java_node state other";
      simp_all add: java_node_with_copies java_disk_def)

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
  has started, is \<open>pending\<close>, the paths that the write has still to reach are \<open>remaining\<close>, and the writer of
  \<open>node\<close> has failed if \<open>failed\<close>. It changes nothing else.
\<close>

fun lifecycle_with_write ::
  "java_action option \<Rightarrow> data_path set \<Rightarrow> bool \<Rightarrow> node_lifecycle \<Rightarrow> node_lifecycle" where
  "lifecycle_with_write pending remaining failed Never_Started = Never_Started"
| "lifecycle_with_write pending remaining failed (Started paths memory) =
    Started (paths\<lparr>
      paths_pending   := pending,
      paths_remaining := remaining,
      paths_failed    := failed
    \<rparr>) memory"
| "lifecycle_with_write pending remaining failed Decommissioned = Decommissioned"

definition java_with_write ::
  "java_state \<Rightarrow> node \<Rightarrow> java_action option \<Rightarrow> data_path set \<Rightarrow> bool \<Rightarrow> java_state" where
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

lemma java_with_write_disk[simp]:
  "java_disk (java_with_write state node pending remaining failed) other = java_disk state other"
  by (cases "other = node"; cases "java_node state node"; cases "java_node state other";
      simp_all add: java_node_with_write java_disk_def)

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

lemma java_with_write_copies[simp]:
  "java_copies (java_with_write state node pending remaining failed) other = java_copies state other"
  by (cases "other = node"; cases "java_node state node"; cases "java_node state other";
      simp_all add: java_node_with_write java_copies_def)

lemma java_with_write_pending_same[simp]:
  "java_started state node \<Longrightarrow> java_pending (java_with_write state node pending remaining failed) node = pending"
  by (cases "java_node state node")
     (simp_all add: java_node_with_write java_pending_def java_started_def)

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
  "other \<noteq> node \<Longrightarrow> java_remaining (java_with_write state node pending remaining failed) other = java_remaining state other"
  "other \<noteq> node \<Longrightarrow> java_failed (java_with_write state node pending remaining failed) other = java_failed state other"
  by (simp_all add: java_node_with_write java_pending_def java_remaining_def java_failed_def)

text \<open>
  Acknowledging the disk and the memory that a node already has changes nothing.
\<close>

lemma java_set_same:
  assumes "java_started state node"
  shows "java_set state node (java_disk state node) (java_memory state node) = state"
proof (cases "java_node state node")
  case (Started paths memory)
  then show ?thesis
    by (cases paths)
       (simp add: java_set_def java_memory_def java_disk_def java_copies_def java_active_def java_pending_def
                  java_remaining_def java_failed_def fun_upd_idem_iff)
qed (use assms in \<open>simp_all add: java_started_def\<close>)

text \<open>
  A node that has not started, or that is decommissioned, has the role of a coordinating-only
  node, as far as the accessors go. So a node with any other role has started.
\<close>

lemma java_started_of_role:
  "node_role (java_memory state node) \<noteq> Coordinating_Only \<Longrightarrow> java_started state node"
  by (cases "java_node state node") (simp_all add: java_memory_def java_started_def unstarted_memory_def)

lemma java_started_of_won:
  "election_won (java_memory state node) \<Longrightarrow> java_started state node"
  by (cases "java_node state node") (simp_all add: java_memory_def java_started_def unstarted_memory_def)

lemma java_started_memory[simp]:
  "java_started state node \<Longrightarrow> \<not> java_decommissioned state node"
  by (auto simp: java_started_def java_decommissioned_def)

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

definition no_on_disk_state :: "on_disk_state" where
  "no_on_disk_state =
    \<lparr>
      disk_term                    = 0,
      disk_position                = position_zero,
      disk_value                   = initial_value,
      disk_accepted_configuration  = {},
      disk_committed_configuration = {}
    \<rparr>"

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
  \<^bold>\<open>What a restart reads from the data paths.\<close> \<open>load_best_on_disk_state store paths disk\<close> says that a restart that is
  given the paths \<open>paths\<close> reads \<open>disk\<close>. If no path holds anything it reads an empty disk, as a node that starts for the first
  time does. Otherwise it keeps a copy that is greatest in \<open>on_disk_state_order\<close>, and catches its current term up to the
  greatest current term that any of the paths holds. Several copies can be greatest, because the order does not tell
  them apart, and the relation allows each of them: which one the implementation keeps depends on the order of
  the paths. A node has finitely many paths, so a node that has not been decommissioned can always restart
  (\<open>load_best_on_disk_state_exists\<close>).

  \<^bold>\<open>This is a change to Elasticsearch.\<close> \<open>loadBestOnDiskState\<close> throws a \<open>CorruptStateException\<close>, and the node does
  not start, if the current term of the best state is below the greatest current term on any path ("inconsistent
  terms found"). The model has it keep the best state, and use the greater term: \<open>PersistedClusterStateService\<close>
  would return the best \<open>OnDiskState\<close> with its current term replaced by the maximum that it saw, and the
  restart writes that state to every path, as it does today. A greater current term on a path only records a term that
  the node joined, which a node may always join, so nothing is lost. What stays an error is a path that holds a state
  that the model does not follow (see \<open>restart_paths_ok\<close>).
\<close>

text \<open>
  \<^bold>\<open>Java.\<close> \<open>PersistedClusterStateService.loadBestOnDiskState\<close>
  (\<^url>\<open>https://github.com/elastic/elasticsearch/blob/be75010224a4bb68f3ef58f00851d4901fd6db0d/server/src/main/java/org/elasticsearch/gateway/PersistedClusterStateService.java#L459\<close>),
  which ends by throwing the \<open>CorruptStateException\<close> ("inconsistent terms found") that this definition replaces
  (\<^url>\<open>https://github.com/elastic/elasticsearch/blob/be75010224a4bb68f3ef58f00851d4901fd6db0d/server/src/main/java/org/elasticsearch/gateway/PersistedClusterStateService.java#L590\<close>).
\<close>

definition load_best_on_disk_state :: "path_store \<Rightarrow> data_path set \<Rightarrow> on_disk_state \<Rightarrow> bool" where
  "load_best_on_disk_state store paths disk \<longleftrightarrow>
    (path_copies store paths = {} \<and> disk = no_on_disk_state)
    \<or> (\<exists>best\<in>path_copies store paths.
         (\<forall>other\<in>path_copies store paths. on_disk_state_order other \<le> on_disk_state_order best)
         \<and> (\<forall>other\<in>path_copies store paths. disk_term other \<le> disk_term disk)
         \<and> (\<exists>other\<in>path_copies store paths. disk_term other = disk_term disk)
         \<and> disk = best\<lparr>disk_term := disk_term disk\<rparr>)"

definition best_on_disk_state :: "path_store \<Rightarrow> data_path set \<Rightarrow> on_disk_state" where
  "best_on_disk_state store paths = (SOME disk. load_best_on_disk_state store paths disk)"

text \<open>
  \<^bold>\<open>What the paths of a node can hold.\<close> The operator can remove paths, which keep what they held, and add paths,
  which may hold nothing, or an older copy that the node left behind. A restart is possible at any time, whatever the node
  was doing: it drops the write that the node was making, if any, and reads what is on the paths that it is given. The
  node's own writes leave copies on its paths that are ahead of the disk that it has acknowledged: a write that fails
  leaves some paths written and some not, and a restart that follows may read them. Every copy on a path is either
  strictly earlier than the acknowledged disk in the order of copies, or ahead of it in one of the ways below, with any
  term, because a path that was left out while the node joined a later term keeps the term that it had (\<open>ahead_any\<close>).
  That every path of every reachable state is like this is proved (\<open>copies_ok\<close>), so the only contract of a restart is
  \<open>restart_paths_ok\<close>.

  \<open>ahead_ok\<close> says that a copy is a base disk, with a term that is not behind the term of \<open>acked\<close> (the restart catches the
  term up). A base disk is one of the following (\<open>ahead_base\<close>).

  \<^item> \<open>acked\<close> itself, which with a later term is what a vote leaves behind.
  \<^item> The disk that accepting a publish request makes, for a request that was sent, from a position after the position
    of \<open>acked\<close>, in the term of \<open>acked\<close> or an earlier one. A publication of an earlier term is one that the node
    accepted, without responding to it, before it joined the term that it is in now.
  \<^item> The disk that applying a commit makes, for a commit that was sent for the accepted position of \<open>acked\<close>: the
    committed configuration becomes the accepted one.
  \<^item> The disk that bootstrapping makes, for a node that has no state yet: the initial value and configurations.
  \<^item> The stale disk that a write of a node that is not master-eligible makes: a position that is not behind the position
    of \<open>acked\<close>, in a term that \<open>acked\<close> has joined, with a value that a worker could claim at that position
    (\<open>claim_pair\<close>), and the stale marker as both configurations. A worker of a data node writes such a disk when it
    writes the state that it claimed, and a coordinating-only node when it replaces its disk with the empty state. The
    value of a disk with stale configurations is of no consequence: the node can never win an election from it.

  A copy that a restart reads is simulated by the abstract node catching up with it (\<open>Disk\<close>), as it does with the disk of a
  node that is not master-eligible. The caller may not remove every path that holds the acknowledged disk, which loses
  what the node acknowledged.
\<close>

text \<open>
  A value that a node can hold at a position: the initial value at a position of term zero, or the value of a publish
  request that was sent for the position (\<open>published_pair\<close>). A persistence worker claims a value that is
  published, or the initial one at a position that was published (\<open>claim_pair\<close>), because it writes the stale
  configuration with it.
\<close>

definition published_pair :: "message set \<Rightarrow> position \<Rightarrow> cluster_state \<Rightarrow> bool" where
  "published_pair messages position value \<longleftrightarrow>
    (position_term position = 0 \<and> value = initial_value)
    \<or> (\<exists>destination sender request. Publish_Msg sender destination request value \<in> messages
                                    \<and> publication_position request = position)"

text \<open>
  A position that a node can hold: the zero position of a term of zero, or the position of a publish request that was sent.
\<close>

definition published_position :: "message set \<Rightarrow> position \<Rightarrow> bool" where
  "published_position messages position \<longleftrightarrow>
    position_term position = 0
    \<or> (\<exists>destination sender request value. Publish_Msg sender destination request value \<in> messages
                                          \<and> publication_position request = position)"

definition claim_pair :: "message set \<Rightarrow> position \<Rightarrow> cluster_state \<Rightarrow> bool" where
  "claim_pair messages position value \<longleftrightarrow> published_pair messages position value
                                        \<or> (value = initial_value
                                           \<and> published_position messages position)"

lemma published_pair_position: "published_pair messages position value \<Longrightarrow> published_position messages position"
  unfolding published_pair_def published_position_def by blast

lemma claim_pair_position: "claim_pair messages position value \<Longrightarrow> published_position messages position"
  unfolding claim_pair_def using published_pair_position by blast

lemma published_position_mono:
  "published_position messages position \<Longrightarrow> messages \<subseteq> more_messages \<Longrightarrow> published_position more_messages position"
  unfolding published_position_def by blast

definition ahead_base ::
  "config \<Rightarrow> message set \<Rightarrow> on_disk_state \<Rightarrow> on_disk_state \<Rightarrow> bool" where
  "ahead_base initial_configuration messages acked base \<longleftrightarrow>
    base = acked
    \<or> (\<exists>sender destination request payload.
         Publish_Msg sender destination request payload \<in> messages
         \<and> position_term (publication_position request) \<le> disk_term acked
         \<and> disk_position acked < publication_position request
         \<and> base = \<lparr>
           disk_term                    = disk_term acked,
           disk_position                = publication_position request,
           disk_value                   = payload,
           disk_accepted_configuration  = publication_config request,
           disk_committed_configuration = publication_previous_config request
         \<rparr>
         \<and> 0 < position_term (publication_position request)
         \<and> publication_config request \<noteq> stale_config)
    \<or> (\<exists>leader destination commit_position.
         Commit_Msg leader destination commit_position \<in> messages
         \<and> commit_position = disk_position acked
         \<and> position_term commit_position \<le> disk_term acked
         \<and> disk_accepted_configuration acked \<noteq> {}
         \<and> disk_accepted_configuration acked \<noteq> stale_config
         \<and> base = acked\<lparr>disk_committed_configuration := disk_accepted_configuration acked\<rparr>)
    \<or> (disk_accepted_configuration acked = {}
       \<and> position_term (disk_position acked) = 0
       \<and> base = acked\<lparr>
         disk_value                   := initial_value,
         disk_accepted_configuration  := initial_configuration,
         disk_committed_configuration := initial_configuration
       \<rparr>)
    \<or> (\<exists>other_position other_value.
         position_term other_position \<le> disk_term acked
         \<and> normalized (disk_position acked) \<le> normalized other_position
         \<and> claim_pair messages other_position other_value
         \<and> base = acked\<lparr>
           disk_position                := other_position,
           disk_value                   := other_value,
           disk_accepted_configuration  := stale_config,
           disk_committed_configuration := stale_config
         \<rparr>)"

definition ahead_any ::
  "config \<Rightarrow> message set \<Rightarrow> on_disk_state \<Rightarrow> on_disk_state \<Rightarrow> bool" where
  "ahead_any initial_configuration messages acked copy \<longleftrightarrow>
    (\<exists>base later.
       ahead_base initial_configuration messages acked base
       \<and> copy = base\<lparr>disk_term := later\<rparr>)"

definition ahead_ok ::
  "config \<Rightarrow> message set \<Rightarrow> on_disk_state \<Rightarrow> on_disk_state \<Rightarrow> bool" where
  "ahead_ok initial_configuration messages acked copy \<longleftrightarrow>
    (\<exists>base later.
       ahead_base initial_configuration messages acked base
       \<and> disk_term acked \<le> later
       \<and> copy = base\<lparr>disk_term := later\<rparr>)"

text \<open>
  A step that only the node can take, which does not leave anything on the paths that a restart could read: the stale write
  of the worker of a data node, and the replacement of the disk of a coordinating-only node. The new disk has stale
  configurations and a position and a term that are not behind those of the old one. \<open>disk_step\<close> is a step that the
  acknowledged disk of a node can take.
\<close>

definition stale_step :: "on_disk_state \<Rightarrow> on_disk_state \<Rightarrow> bool" where
  "stale_step acked next_disk \<longleftrightarrow>
    disk_accepted_configuration next_disk = stale_config
    \<and> disk_committed_configuration next_disk = stale_config
    \<and> normalized (disk_position acked) \<le> normalized (disk_position next_disk)
    \<and> disk_term acked \<le> disk_term next_disk
    \<and> position_term (disk_position next_disk) \<le> disk_term next_disk"

definition disk_step ::
  "config \<Rightarrow> message set \<Rightarrow> on_disk_state \<Rightarrow> on_disk_state \<Rightarrow> bool" where
  "disk_step initial_configuration messages acked next_disk \<longleftrightarrow>
    ahead_ok initial_configuration messages acked next_disk \<or> stale_step acked next_disk"

text \<open>
  \<^bold>\<open>What every path of a node can hold.\<close> A disk with the stale marker as its accepted configuration has it as its
  committed one (\<open>disk_wf\<close>), and the term of its position is not later than its term: no write makes a disk that does not. \<open>copies_ok initial_configuration state\<close> says that
  every started node has such a disk, and that a coordinating-only node that has not replaced its disk
  remembers a position that was published, and that every copy that a path holds, whether the path is active or was left
  out of a restart, is strictly earlier than the acknowledged disk of the node in the order of copies, or is ahead of
  it in a way that a write of the node could have left (\<open>ahead_any\<close>). It holds in every reachable state
  (\<open>java_invariants\<close> in \<open>Refinement\<close>), so the contract of a restart does not have to ask for it.
\<close>

definition disk_wf :: "on_disk_state \<Rightarrow> bool" where
  "disk_wf disk \<longleftrightarrow>
    (disk_accepted_configuration disk = stale_config \<longrightarrow> disk_committed_configuration disk = stale_config)
    \<and> position_term (disk_position disk) \<le> disk_term disk"

definition copies_ok :: "config \<Rightarrow> java_state \<Rightarrow> bool" where
  "copies_ok initial_configuration state \<longleftrightarrow>
    (\<forall>node. java_started state node \<longrightarrow>
       disk_wf (java_disk state node)
       \<and> (\<forall>startup_term startup_position.
             startup_persisted (java_memory state node) = Some (startup_term, startup_position) \<longrightarrow>
             published_position (java_messages state) startup_position))
    \<and> (\<forall>node path copy. java_copies state node path = Some copy \<longrightarrow>
         on_disk_state_order copy < on_disk_state_order (java_disk state node)
         \<or> ahead_any initial_configuration (java_messages state) (java_disk state node) copy)"

text \<open>
  The contract of a restart, which is what the operator chooses: the set of paths is finite, and some path that is
  given holds the disk that the node acknowledged, so a restart does not lose it.
\<close>

definition restart_paths_ok :: "path_store \<Rightarrow> data_path set \<Rightarrow> on_disk_state \<Rightarrow> bool" where
  "restart_paths_ok store paths acked \<longleftrightarrow> finite paths \<and> (\<exists>path\<in>paths. store path = Some acked)"

lemma ahead_ok_acked: "ahead_ok initial_configuration messages acked acked"
proof -
  have "ahead_base initial_configuration messages acked acked" unfolding ahead_base_def by simp
  moreover have "acked = acked\<lparr>disk_term := disk_term acked\<rparr>" by simp
  ultimately show ?thesis unfolding ahead_ok_def by blast
qed

lemma restart_paths_ok_read:
  assumes ok: "restart_paths_ok store paths acked"
  assumes copies: "\<forall>path copy. store path = Some copy \<longrightarrow>
                    on_disk_state_order copy < on_disk_state_order acked
                    \<or> ahead_any initial_configuration messages acked copy"
  assumes read: "load_best_on_disk_state store paths disk"
  shows "ahead_ok initial_configuration messages acked disk"
proof -
  from ok obtain home where home: "home \<in> paths" "store home = Some acked" unfolding restart_paths_ok_def by blast
  then have acked_in: "acked \<in> path_copies store paths" unfolding path_copies_def by blast
  from read acked_in obtain best where best_in: "best \<in> path_copies store paths"
    and best_max: "\<And>other. other \<in> path_copies store paths \<Longrightarrow> on_disk_state_order other \<le> on_disk_state_order best"
    and disk_eq: "disk = best\<lparr>disk_term := disk_term disk\<rparr>"
    and term_ge: "\<And>other. other \<in> path_copies store paths \<Longrightarrow> disk_term other \<le> disk_term disk"
    unfolding load_best_on_disk_state_def by auto
  have ge: "on_disk_state_order acked \<le> on_disk_state_order best" by (rule best_max[OF acked_in])
  from best_in obtain path where "path \<in> paths" "store path = Some best" unfolding path_copies_def by blast
  with copies have "on_disk_state_order best < on_disk_state_order acked
                    \<or> ahead_any initial_configuration messages acked best"
    by blast
  with ge have "ahead_any initial_configuration messages acked best" by auto
  then obtain base later where base: "ahead_base initial_configuration messages acked base"
    and best_eq: "best = base\<lparr>disk_term := later\<rparr>"
    unfolding ahead_any_def by blast
  have "disk_term best \<le> disk_term disk" by (rule term_ge[OF best_in])
  have acked_le: "disk_term acked \<le> disk_term disk" by (rule term_ge[OF acked_in])
  moreover have "disk = base\<lparr>disk_term := disk_term disk\<rparr>" using disk_eq best_eq by simp
  ultimately show ?thesis using base unfolding ahead_ok_def by blast
qed

lemma load_best_on_disk_state_exists:
  assumes paths: "finite paths"
  shows "\<exists>disk. load_best_on_disk_state store paths disk"
proof (cases "path_copies store paths = {}")
  case True
  then show ?thesis unfolding load_best_on_disk_state_def by auto
next
  case nonempty: False
  have finite_copies: "finite (path_copies store paths)"
  proof (rule finite_subset)
    show "path_copies store paths \<subseteq> (\<lambda>path. the (store path)) ` paths"
    proof (rule subsetI)
      fix copy assume "copy \<in> path_copies store paths"
      then obtain path where "path \<in> paths" "store path = Some copy" unfolding path_copies_def by blast
      then show "copy \<in> (\<lambda>path. the (store path)) ` paths" by (intro image_eqI[of _ _ path]) simp_all
    qed
    show "finite ((\<lambda>path. the (store path)) ` paths)" using paths by (rule finite_imageI)
  qed
  obtain best where best_in: "best \<in> path_copies store paths"
    and best_max: "\<And>other. other \<in> path_copies store paths \<Longrightarrow> on_disk_state_order other \<le> on_disk_state_order best"
    using position_maximum[OF finite_copies nonempty, of on_disk_state_order] by blast
  let ?terms = "disk_term ` path_copies store paths"
  have finite_terms: "finite ?terms" using finite_copies by (rule finite_imageI)
  have terms_nonempty: "?terms \<noteq> {}" using nonempty by simp
  let ?top = "Max ?terms"
  have top_in: "?top \<in> ?terms" using Max_in[OF finite_terms terms_nonempty] .
  have top_ge: "\<And>other. other \<in> path_copies store paths \<Longrightarrow> disk_term other \<le> ?top"
    using Max_ge[OF finite_terms] by blast
  show ?thesis unfolding load_best_on_disk_state_def
    by (rule exI[of _ "best\<lparr>disk_term := ?top\<rparr>"], rule disjI2, rule bexI[OF _ best_in])
       (use top_in top_ge best_max in auto)
qed

lemma restart_paths_ok_reads:
  assumes ok: "java_started state node \<longrightarrow> restart_paths_ok
                                             (java_copies state node)
                                             paths
                                             (java_disk state node)"
  assumes copies: "copies_ok initial_configuration state"
  shows "java_started state node \<longrightarrow> (\<exists>disk. load_best_on_disk_state (java_copies state node) paths disk) \<longrightarrow>
           ahead_ok
               initial_configuration
               (java_messages state)
               (java_disk state node)
               (best_on_disk_state (java_copies state node) paths)"
proof (intro impI)
  assume started: "java_started state node" and readable: "\<exists>disk. load_best_on_disk_state
                                                                      (java_copies state node)
                                                                      paths
                                                                      disk"
  have read: "load_best_on_disk_state (java_copies state node) paths (best_on_disk_state (java_copies state node) paths)"
    using readable unfolding best_on_disk_state_def by (rule someI_ex)
  have all_legit: "\<forall>path copy. java_copies state node path = Some copy \<longrightarrow>
          on_disk_state_order copy < on_disk_state_order (java_disk state node)
          \<or> ahead_any initial_configuration (java_messages state) (java_disk state node) copy"
    using copies unfolding copies_ok_def by blast
  from restart_paths_ok_read[OF ok[rule_format, OF started] all_legit read]
  show "ahead_ok
            initial_configuration
            (java_messages state)
            (java_disk state node)
            (best_on_disk_state (java_copies state node) paths)" .
qed

lemma best_on_disk_state_unstarted:
  assumes "\<not> java_started state node" "\<not> java_decommissioned state node"
  shows "best_on_disk_state (java_copies state node) paths = no_on_disk_state"
proof -
  from assms have never: "java_copies state node = (\<lambda>_. None)"
    by (cases "java_node state node") (simp_all add: java_copies_def java_started_def java_decommissioned_def)
  have empty: "path_copies (java_copies state node) paths = {}" by (simp add: never path_copies_def)
  have reads: "load_best_on_disk_state (java_copies state node) paths no_on_disk_state"
    using empty unfolding load_best_on_disk_state_def by simp
  have unique: "\<And>disk. load_best_on_disk_state (java_copies state node) paths disk \<Longrightarrow> disk = no_on_disk_state"
    using empty unfolding load_best_on_disk_state_def by simp
  show ?thesis unfolding best_on_disk_state_def
    by (rule some_equality[of "load_best_on_disk_state (java_copies state node) paths" no_on_disk_state, OF reads unique])
qed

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
