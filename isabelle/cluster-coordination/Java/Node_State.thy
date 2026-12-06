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
  \<^item> \<open>java_disk\<close> and \<open>java_copies\<close>: the persisted state that the node last acknowledged, and what each of its
    data paths holds.
  \<^item> \<open>java_start\<close>: a node starts with the state that it read. \<open>java_set\<close>: a call replaces the in-memory state of a node,
    and the disk that it acknowledged.
\<close>

text \<open>
  The lifecycle of a node. A node that has never started has no state: it has no disk and no
  in-memory state, and no call except \<open>Java_GatewayMetaState_start\<close> or \<open>Java_Decommission\<close> does anything to it.
  The first \<open>Java_GatewayMetaState_start\<close> starts it, from an empty disk. A started node has what it has written to disk, to every one of its
  data paths (except that a coordinating-only node writes nothing when it starts, and the start of any other node writes the paths one at a time) (\<open>node_paths\<close>), and its in-memory state, and a restart replaces its in-memory state with what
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
      new_current_term_queued        = False,
      new_state_queued               = False,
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
  \<open>java_start state node disk memory paths written\<close> is \<open>state\<close> with \<open>node\<close> started with the given disk and in-memory
  state, and the set \<open>paths\<close> of active paths. The disk is written to every path in \<open>written\<close>, and the other paths
  keep what they held. A node that writes its state when it starts has already written every path in \<open>paths\<close> by the
  time that it starts (the steps of the write, see \<open>Java_Writer_completeCommit\<close>); one that does not, a coordinating-only
  node, has \<open>written\<close> empty.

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
  "java_state \<Rightarrow> node \<Rightarrow> on_disk_state \<Rightarrow> node_memory_state \<Rightarrow> data_path set \<Rightarrow> data_path set \<Rightarrow>
    java_state" where
  "java_start state node disk memory paths written =
    state\<lparr>java_node := (java_node state)(node := Started
      \<lparr>
        paths_acked     = disk,
        paths_copies    = write_paths (java_copies state node) written disk,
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
  "java_memory (java_start state node disk memory paths written) node = memory"
  "java_disk (java_start state node disk memory paths written) node = disk"
  "other \<noteq> node \<Longrightarrow> java_memory (java_start state node disk memory paths written) other = java_memory state other"
  "other \<noteq> node \<Longrightarrow> java_disk (java_start state node disk memory paths written) other = java_disk state other"
  "java_messages (java_start state node disk memory paths written) = java_messages state"
  "java_started (java_start state node disk memory paths written) node"
  "other \<noteq> node \<Longrightarrow> java_started (java_start state node disk memory paths written) other = java_started state other"
  "\<not> java_decommissioned (java_start state node disk memory paths written) node"
  "other \<noteq> node \<Longrightarrow> java_decommissioned (java_start state node disk memory paths written) other = java_decommissioned state other"
  "other \<noteq> node \<Longrightarrow> java_node (java_start state node disk memory paths written) other = java_node state other"
  "java_active (java_start state node disk memory paths written) node = paths"
  "java_copies (java_start state node disk memory paths written) node
   = write_paths (java_copies state node) written disk"
  "other \<noteq> node \<Longrightarrow> java_active (java_start state node disk memory paths written) other = java_active state other"
  "other \<noteq> node \<Longrightarrow> java_copies (java_start state node disk memory paths written) other = java_copies state other"
  "java_pending (java_start state node disk memory paths written) node = None"
  "other \<noteq> node \<Longrightarrow> java_pending (java_start state node disk memory paths written) other = java_pending state other"
  "java_remaining (java_start state node disk memory paths written) node = {}"
  "other \<noteq> node \<Longrightarrow> java_remaining (java_start state node disk memory paths written) other = java_remaining state other"
  "java_failed (java_start state node disk memory paths written) node = False"
  "other \<noteq> node \<Longrightarrow> java_failed (java_start state node disk memory paths written) other = java_failed state other"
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
| "action_node (Java_GatewayMetaState_start node new_role paths disk) = node"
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
  "is_start (Java_GatewayMetaState_start node new_role paths disk) = True"
| "is_start action = False"

fun writer_paths :: "java_state \<Rightarrow> java_action \<Rightarrow> data_path set" where
  "writer_paths state (Java_GatewayMetaState_start node new_role paths disk) = paths"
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
| "write_action (Java_GatewayMetaState_start node new_role paths disk) = (new_role \<noteq> Coordinating_Only)"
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

end
