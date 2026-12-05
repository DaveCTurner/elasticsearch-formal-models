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
    the last accepted state later. A coordinating-only node uses an \<open>InMemoryPersistedState\<close>, which
    writes nothing, but Java starts it from an empty state and overwrites its disk with it. The model
    gives a coordinating-only node the fix described at \<open>replaced_disk\<close>: it starts from its disk, and
    replaces its disk once, when it first commits a state. A restart reads the state back from disk.

  The messages set contains every message that calls have returned. A join vote names its candidate
  by persistent node ID. Delivery of a stored join vote after the candidate restarts represents
  resending a cached vote to its new incarnation. The model permits this without tracking when the
  caller resends the vote.
  Publications, responses and commits are addressed to an ephemeral ID (\<open>address\<close>) and are only
  delivered while the recipient has that ID. A publication is addressed to the current ephemeral ID
  of every node, and a commit to the ephemeral IDs that were sent the publication.
\<close>

text \<open>
  The lifecycle of a node. A node that has never started has no state: it has no disk and no
  in-memory state, and no call except \<open>Java_Restart\<close> or \<open>Java_Decommission\<close> does anything to it.
  The first \<open>Java_Restart\<close> starts it, from an empty disk. A started node has what it has written to disk, to every one of its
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

definition unstarted_disk :: "node_disk_state" where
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
      term_queued                    = False,
      state_queued                   = False,
      claimed_term                   = None,
      claimed_state                  = None,
      startup_persisted              = None,
      ephemeral_id                   = 0
    \<rparr>"

definition java_memory :: "java_state \<Rightarrow> node \<Rightarrow> node_memory_state" where
  "java_memory state node =
    (case java_node state node of Started _ memory \<Rightarrow> memory | _ \<Rightarrow> unstarted_memory)"

definition java_disk :: "java_state \<Rightarrow> node \<Rightarrow> node_disk_state" where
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

definition java_start ::
  "java_state \<Rightarrow> node \<Rightarrow> node_disk_state \<Rightarrow> node_memory_state \<Rightarrow> data_path set \<Rightarrow> java_state" where
  "java_start state node disk memory paths =
    state\<lparr>java_node := (java_node state)(node := Started
      \<lparr>
        paths_acked   = disk,
        paths_copies  = write_paths (java_copies state node) paths disk,
        paths_active  = paths,
        paths_pending = None,
        paths_failed  = False
      \<rparr>
      memory)\<rparr>"

definition java_set ::
  "java_state \<Rightarrow> node \<Rightarrow> node_disk_state \<Rightarrow> node_memory_state \<Rightarrow> java_state" where
  "java_set state node disk memory =
    state\<lparr>java_node := (java_node state)(node := Started
      \<lparr>
        paths_acked   = disk,
        paths_copies  = (if disk = java_disk state node
                         then java_copies state node
                         else write_paths (java_copies state node) (java_active state node) disk),
        paths_active  = java_active state node,
        paths_pending = java_pending state node,
        paths_failed  = java_failed state node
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
  "java_failed (java_start state node disk memory paths) node = False"
  "other \<noteq> node \<Longrightarrow> java_failed (java_start state node disk memory paths) other = java_failed state other"
  by (simp_all add: java_start_def java_memory_def java_disk_def java_started_def java_decommissioned_def
        java_copies_def java_active_def java_pending_def java_failed_def)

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
  "java_failed (java_set state node disk memory) node = java_failed state node"
  "other \<noteq> node \<Longrightarrow> java_failed (java_set state node disk memory) other = java_failed state other"
  by (simp_all add: java_set_def java_memory_def java_disk_def java_started_def java_decommissioned_def
        java_copies_def java_active_def java_pending_def java_failed_def)

lemma java_set_messages[simp]:
  "java_memory (state\<lparr>java_messages := new_messages\<rparr>) node = java_memory state node"
  "java_disk (state\<lparr>java_messages := new_messages\<rparr>) node = java_disk state node"
  "java_started (state\<lparr>java_messages := new_messages\<rparr>) node = java_started state node"
  "java_decommissioned (state\<lparr>java_messages := new_messages\<rparr>) node = java_decommissioned state node"
  "java_node (state\<lparr>java_messages := new_messages\<rparr>) node = java_node state node"
  "java_copies (state\<lparr>java_messages := new_messages\<rparr>) node = java_copies state node"
  "java_active (state\<lparr>java_messages := new_messages\<rparr>) node = java_active state node"
  "java_pending (state\<lparr>java_messages := new_messages\<rparr>) node = java_pending state node"
  "java_failed (state\<lparr>java_messages := new_messages\<rparr>) node = java_failed state node"
  by (simp_all add: java_memory_def java_disk_def java_started_def java_decommissioned_def java_copies_def
        java_active_def java_pending_def java_failed_def)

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

lemma java_with_copies_failed[simp]:
  "java_failed (java_with_copies state node copies) other = java_failed state other"
  by (cases "other = node"; cases "java_node state node"; cases "java_node state other";
      simp_all add: java_node_with_copies java_failed_def)

text \<open>
  \<open>java_with_write state node pending failed\<close> is \<open>state\<close> in which the call that \<open>node\<close> is writing, if it has
  started, is \<open>pending\<close>, and the writer of \<open>node\<close> has failed if \<open>failed\<close>. It changes nothing else.
\<close>

fun lifecycle_with_write :: "java_action option \<Rightarrow> bool \<Rightarrow> node_lifecycle \<Rightarrow> node_lifecycle" where
  "lifecycle_with_write pending failed Never_Started = Never_Started"
| "lifecycle_with_write pending failed (Started paths memory) =
    Started (paths\<lparr>paths_pending := pending, paths_failed := failed\<rparr>) memory"
| "lifecycle_with_write pending failed Decommissioned = Decommissioned"

definition java_with_write :: "java_state \<Rightarrow> node \<Rightarrow> java_action option \<Rightarrow> bool \<Rightarrow> java_state" where
  "java_with_write state node pending failed =
    state\<lparr>java_node := (java_node state)(node := lifecycle_with_write
                                                     pending
                                                     failed
                                                     (java_node state node))\<rparr>"

lemma java_node_with_write:
  "java_node (java_with_write state node pending failed) other
    = (if other = node then lifecycle_with_write pending failed (java_node state node) else java_node state other)"
  by (simp add: java_with_write_def)

lemma java_with_write_memory[simp]:
  "java_memory (java_with_write state node pending failed) other = java_memory state other"
  by (cases "other = node"; cases "java_node state node"; cases "java_node state other";
      simp_all add: java_node_with_write java_memory_def)

lemma java_with_write_disk[simp]:
  "java_disk (java_with_write state node pending failed) other = java_disk state other"
  by (cases "other = node"; cases "java_node state node"; cases "java_node state other";
      simp_all add: java_node_with_write java_disk_def)

lemma java_with_write_messages[simp]:
  "java_messages (java_with_write state node pending failed) = java_messages state"
  by (simp add: java_with_write_def)

lemma java_with_write_started[simp]:
  "java_started (java_with_write state node pending failed) other = java_started state other"
  by (cases "other = node"; cases "java_node state node"; cases "java_node state other";
      simp_all add: java_node_with_write java_started_def)

lemma java_with_write_decommissioned[simp]:
  "java_decommissioned (java_with_write state node pending failed) other = java_decommissioned state other"
  by (cases "other = node"; cases "java_node state node"; cases "java_node state other";
      simp_all add: java_node_with_write java_decommissioned_def)

lemma java_with_write_active[simp]:
  "java_active (java_with_write state node pending failed) other = java_active state other"
  by (cases "other = node"; cases "java_node state node"; cases "java_node state other";
      simp_all add: java_node_with_write java_active_def)

lemma java_with_write_copies[simp]:
  "java_copies (java_with_write state node pending failed) other = java_copies state other"
  by (cases "other = node"; cases "java_node state node"; cases "java_node state other";
      simp_all add: java_node_with_write java_copies_def)

lemma java_with_write_pending_same[simp]:
  "java_started state node \<Longrightarrow> java_pending (java_with_write state node pending failed) node = pending"
  by (cases "java_node state node")
     (simp_all add: java_node_with_write java_pending_def java_started_def)

lemma java_with_write_failed_same[simp]:
  "java_started state node \<Longrightarrow> java_failed (java_with_write state node pending failed) node = failed"
  by (cases "java_node state node")
     (simp_all add: java_node_with_write java_failed_def java_started_def)

lemma java_with_write_other[simp]:
  "other \<noteq> node \<Longrightarrow> java_pending (java_with_write state node pending failed) other = java_pending state other"
  "other \<noteq> node \<Longrightarrow> java_failed (java_with_write state node pending failed) other = java_failed state other"
  by (simp_all add: java_node_with_write java_pending_def java_failed_def)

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
                  java_failed_def fun_upd_idem_iff)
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
  One action for each call of \<open>CoordinationState\<close> from its caller, one for a restart, and
  one for each write of the worker of an \<open>AsyncPersistedState\<close>. Each takes the node that makes
  the call, then the arguments of the call, then the further arguments that the caller derives
  from them.

  \<^item> \<open>Java_Set_Initial_State node initial_position new_value initial_accepted_config
    initial_committed_config\<close>: \<open>setInitialState\<close> with an initial state that has position
    \<open>initial_position\<close>, the value \<open>new_value\<close>, and the given last accepted and last committed
    configurations.
  \<^item> \<open>Java_Handle_Start_Join voter candidate new_term\<close>: \<open>handleStartJoin\<close> for a
    \<open>StartJoinRequest\<close> that makes \<open>voter\<close> vote for \<open>candidate\<close> in \<open>new_term\<close>.
  \<^item> \<open>Java_Handle_Join voter voter_role candidate join_term voter_position\<close>: \<open>handleJoin\<close> on
    \<open>candidate\<close> for the \<open>Join\<close> from \<open>voter\<close>, which was sent while it had role \<open>voter_role\<close>, in
    \<open>join_term\<close> with last accepted position \<open>voter_position\<close>.
  \<^item> \<open>Java_Handle_Client_Value leader new_term version new_value new_config previous_config\<close>:
    \<open>handleClientValue\<close> for the cluster state with the given term, version, \<open>new_value\<close>, last
    accepted configuration and last committed configuration.
  \<^item> \<open>Java_Handle_Publish_Request node request new_value\<close>: \<open>handlePublishRequest\<close>.
  \<^item> \<open>Java_Handle_Publish_Response voter voter_role leader position\<close>: \<open>handlePublishResponse\<close> on
    \<open>leader\<close> for the \<open>PublishResponse\<close> with position \<open>position\<close> from \<open>voter\<close>, which was sent
    while it had role \<open>voter_role\<close>.
  \<^item> \<open>Java_Handle_Commit node leader position\<close>: \<open>handleCommit\<close> on \<open>node\<close> for the
    \<open>ApplyCommitRequest\<close> with position \<open>position\<close> from \<open>leader\<close>. The first commit of a
    coordinating-only node also replaces its disk (see \<open>replaced_disk\<close>).
  \<^item> \<open>Java_Restart node new_role paths\<close>: a restart of \<open>node\<close>, with a new ephemeral ID and the role
    \<open>new_role\<close>, in which \<open>CoordinationState\<close> is rebuilt from the persisted state that is read from the data paths
    \<open>paths\<close>, which are then the active paths of the node. This may be a different set of paths from the one
    that the node had. The first start of a node finds nothing on any path and reads an empty disk, which has the
    value \<open>initial_value\<close> and the zero position (see \<open>restart_read\<close>).
  \<^item> \<open>Java_Prepare_Write action\<close>, \<open>Java_Write_Path action path\<close>, \<open>Java_Fail_Write action\<close> and
    \<open>Java_Finish_Write action\<close>: the steps of a call \<open>action\<close> of a master-eligible node that writes its
    persisted state to its data paths (\<open>Writer.commit\<close>): the writer prepares the commit on every path, which
    changes nothing that a restart reads, then completes the commit on one path at a time, in any order, and then
    the call returns. If completing a commit fails, after it has reached some paths and not others, the writer
    refuses every later write until the node restarts (\<open>Java_Fail_Write\<close>, see \<open>java_call\<close> for the change to
    Elasticsearch that this assumes). The node's other calls wait for a write that is in progress, but not for a
    write that has failed.
  \<^item> \<open>Java_Restart_In_Write action new_role paths\<close>: a restart, with the role \<open>new_role\<close> and the paths \<open>paths\<close>, of
    a node whose call \<open>action\<close> is writing, or has failed while writing. The paths that the write had reached hold
    what it was writing, and the others hold what they held.
  \<^item> \<open>Java_Decommission node\<close>: the node is removed from the cluster for good. Whatever it has is gone,
    and it is never restarted.
  \<^item> \<open>Java_Claim_Persist node\<close>, \<open>Java_Persist_Term node\<close> and \<open>Java_Persist_State node\<close>: the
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

  \<^bold>\<open>The fix for coordinating-only nodes.\<close> Java does not read the disk of a coordinating-only node, and
  writes an empty state over it (\<open>createInMemoryPersistedState\<close>). The term and the position of the
  last accepted state, which a node that was master-eligible voted from, are lost, and the node may
  vote again in terms in which it already voted. An operator who gives a node the wrong role by mistake
  cannot put it right either. The fix is this:

  \<^item> A coordinating-only node reads the term and the last accepted state of its disk, like any other
    node, and writes nothing when it starts, so nothing is destroyed.
  \<^item> The first time that it commits a state, it replaces its disk once (\<open>replaced_disk\<close>). A commit
    is always ahead of the position that the node started with, because it only reaches an ephemeral ID
    that was sent the publication, and that publication was made after the node started. So a quorum of
    masters elsewhere holds a state that is newer than the disk. The new disk has the term and the
    position of the last accepted state that the node read at startup, an empty value and the stale
    marker in both configurations. The term and the position are what constrain the messages that the
    node could send if it were master-eligible. The stale marker means that the disk can never be used
    to win an election. The messages that the node sends as a node that is not master-eligible do not
    matter.
  \<^item> It writes nothing after that, so its disk stays as that stale, empty state.

  A coordinating-only node remembers, in \<open>startup_persisted\<close>, the term and the position that it read, until
  it has replaced its disk, so it does so only once. A node that is restarted from the replaced disk, in any
  role, reads the stale configurations and the empty value, and so can never win an election from it.
\<close>

definition empty_disk :: "node_disk_state" where
  "empty_disk =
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

definition replaced_disk :: "nat \<Rightarrow> position \<Rightarrow> node_disk_state" where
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
  \<open>Java_Restart\<close> gives the node its new one.
\<close>

definition memory_of_disk :: "role \<Rightarrow> node_disk_state \<Rightarrow> node_memory_state" where
  "memory_of_disk new_role node_disk_state =
    \<lparr>
      current_term                   = disk_term node_disk_state,
      last_accepted_position         = disk_position node_disk_state,
      last_accepted_value            = disk_value node_disk_state,
      last_accepted_configuration    = disk_accepted_configuration node_disk_state,
      last_committed_configuration   = disk_committed_configuration node_disk_state,
      join_votes                     = {},
      started_join_since_last_reboot = False,
      election_won                   = False,
      last_published_version         = 0,
      last_published_configuration   = disk_accepted_configuration node_disk_state,
      publish_votes                  = {},
      node_role                      = new_role,
      term_queued                    = False,
      state_queued                   = False,
      claimed_term                   = None,
      claimed_state                  = None,
      startup_persisted              = (if new_role = Coordinating_Only
                                        then Some (disk_term node_disk_state, disk_position node_disk_state)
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
  "java_state \<Rightarrow> node \<Rightarrow> bool \<Rightarrow> node_memory_state \<Rightarrow> node_disk_state \<Rightarrow> java_state" where
  "java_persist state node condition new_node_memory_state new_node_disk_state =
    (if java_started state node \<and> condition
     then java_set state node new_node_disk_state new_node_memory_state
     else state)"

lemma java_persist_changed:
  "java_persist state node condition new_node_memory_state new_node_disk_state \<noteq> state \<Longrightarrow>
    java_started state node \<and> condition"
  by (cases "java_started state node \<and> condition") (simp_all add: java_persist_def)

text \<open>
  \<^bold>\<open>What a restart reads from the data paths.\<close> \<open>restart_read store paths disk\<close> says that a restart that is
  given the paths \<open>paths\<close> reads \<open>disk\<close>. If no path holds anything it reads an empty disk, as a node that starts for the first
  time does. Otherwise it keeps a copy that is greatest in \<open>disk_rank\<close>, and catches its current term up to the
  greatest current term that any of the paths holds. Several copies can be greatest, because the order does not tell
  them apart, and the relation allows each of them: which one the implementation keeps depends on the order of
  the paths. A node has finitely many paths, so a node that has not been decommissioned can always restart
  (\<open>restart_read_exists\<close>).

  \<^bold>\<open>This is a change to Elasticsearch.\<close> \<open>loadBestOnDiskState\<close> throws a \<open>CorruptStateException\<close>, and the node does
  not start, if the current term of the best state is below the greatest current term on any path ("inconsistent
  terms found"). The model has it keep the best state, and use the greater term: \<open>PersistedClusterStateService\<close>
  would return the best \<open>OnDiskState\<close> with its current term replaced by the maximum that it saw, and the
  restart writes that state to every path, as it does today. A greater current term on a path only records a term that
  the node joined, which a node may always join, so nothing is lost. What stays an error is a path that holds a state
  that the model does not follow (see \<open>restart_paths_ok\<close>).
\<close>

definition restart_read :: "path_store \<Rightarrow> data_path set \<Rightarrow> node_disk_state \<Rightarrow> bool" where
  "restart_read store paths disk \<longleftrightarrow>
    (path_copies store paths = {} \<and> disk = empty_disk)
    \<or> (\<exists>best\<in>path_copies store paths.
         (\<forall>other\<in>path_copies store paths. disk_rank other \<le> disk_rank best)
         \<and> (\<forall>other\<in>path_copies store paths. disk_term other \<le> disk_term disk)
         \<and> (\<exists>other\<in>path_copies store paths. disk_term other = disk_term disk)
         \<and> disk = best\<lparr>disk_term := disk_term disk\<rparr>)"

definition read_disk :: "path_store \<Rightarrow> data_path set \<Rightarrow> node_disk_state" where
  "read_disk store paths = (SOME disk. restart_read store paths disk)"

text \<open>
  \<^bold>\<open>What the caller must preserve when it changes the paths of a node.\<close> The operator can remove paths, which keep
  what they held, and add paths, which may hold nothing, an older copy, or a copy that the node's own writes could
  have produced. \<open>restart_paths_ok messages store paths acked\<close> says so: some path holds \<open>acked\<close>, the disk that the
  node last acknowledged, and every other copy is one of the following. A node only ever has finitely many active
  paths, so \<open>paths\<close> is finite.

  \<^item> It is strictly earlier in the order of copies. Its term may be ahead: the restart catches the term up.
  \<^item> It is \<open>acked\<close> with a later term (\<open>term_successor\<close>): what a vote leaves behind.
  \<^item> It is the disk that accepting a publish request in the term of \<open>acked\<close> makes (\<open>publish_successor\<close>), for a
    request that was sent, from a position after the position of \<open>acked\<close>, possibly with a later term. This is what a
    write that failed after it reached the path leaves behind, if the path was left out of a restart and is brought
    back.

  A restart that reads such a copy is where the node would be if the write had succeeded: the abstract node
  catches up with it, as it does with the disk of a node that is not master-eligible. The caller may not remove every
  path that holds \<open>acked\<close>, which loses what the node acknowledged, or add a copy that is ahead of \<open>acked\<close> in any
  other way: the model does not follow it. Which write left a copy is not tracked, only that it is one that a
  write could have left: commits and the initial state are not covered.

  \<open>crash_paths_ok store paths acked written\<close> is the same for a restart after a write that failed having
  reached some paths. The paths hold \<open>acked\<close>, the disk \<open>written\<close> that the write was making, or
  something that is earlier than both, with a term that is not ahead, and at least one of them holds \<open>acked\<close> or
  \<open>written\<close>. The write does not make a disk that is behind \<open>acked\<close>, in the order and in the term, which every
  write satisfies. So the restart reads \<open>acked\<close> or \<open>written\<close> exactly, and does not have a term to catch up.
\<close>

definition term_successor :: "node_disk_state \<Rightarrow> node_disk_state \<Rightarrow> bool" where
  "term_successor acked copy \<longleftrightarrow>
    disk_term acked < disk_term copy \<and> copy = acked\<lparr>disk_term := disk_term copy\<rparr>"

definition publish_successor :: "message set \<Rightarrow> node_disk_state \<Rightarrow> node_disk_state \<Rightarrow> bool" where
  "publish_successor messages acked copy \<longleftrightarrow>
    (\<exists>sender destination request payload.
       Publish_Msg sender destination request payload \<in> messages
       \<and> position_term (publication_position request) = disk_term acked
       \<and> \<not> (position_term (publication_position request) = position_term (disk_position acked)
            \<and> position_version (publication_position request) \<le> position_version (disk_position acked))
       \<and> disk_term acked \<le> disk_term copy
       \<and> copy = \<lparr>
         disk_term                    = disk_term copy,
         disk_position                = publication_position request,
         disk_value                   = payload,
         disk_accepted_configuration  = publication_config request,
         disk_committed_configuration = publication_previous_config request
       \<rparr>)"

definition restart_paths_ok ::
  "message set \<Rightarrow> path_store \<Rightarrow> data_path set \<Rightarrow> node_disk_state \<Rightarrow> bool" where
  "restart_paths_ok messages store paths acked \<longleftrightarrow>
    finite paths
    \<and> (\<exists>path\<in>paths. store path = Some acked)
    \<and> (\<forall>path\<in>paths. \<forall>copy. store path = Some copy \<longrightarrow>
         copy = acked
         \<or> disk_rank copy < disk_rank acked
         \<or> term_successor acked copy
         \<or> publish_successor messages acked copy)"

definition crash_paths_ok ::
  "path_store \<Rightarrow> data_path set \<Rightarrow> node_disk_state \<Rightarrow> node_disk_state \<Rightarrow> bool" where
  "crash_paths_ok store paths acked written \<longleftrightarrow>
    finite paths
    \<and> disk_rank acked \<le> disk_rank written
    \<and> disk_term acked \<le> disk_term written
    \<and> (\<exists>path\<in>paths. store path = Some acked \<or> store path = Some written)
    \<and> (\<forall>path\<in>paths. \<forall>copy. store path = Some copy \<longrightarrow>
         copy = acked
         \<or> copy = written
         \<or> (disk_rank copy < disk_rank acked
            \<and> disk_rank copy < disk_rank written
            \<and> disk_term copy \<le> disk_term acked))"

lemma publish_successor_raise:
  assumes ps: "publish_successor messages acked best"
    and le: "disk_term best \<le> later"
  shows "publish_successor messages acked (best\<lparr>disk_term := later\<rparr>)"
proof -
  from ps obtain sender destination request payload where
    msg: "Publish_Msg sender destination request payload \<in> messages"
    and same_term: "position_term (publication_position request) = disk_term acked"
    and fresh: "\<not> (position_term (publication_position request) = position_term (disk_position acked)
                   \<and> position_version (publication_position request) \<le> position_version (disk_position acked))"
    and acked_le: "disk_term acked \<le> disk_term best"
    and best_eq: "best = \<lparr>
      disk_term                    = disk_term best,
      disk_position                = publication_position request,
      disk_value                   = payload,
      disk_accepted_configuration  = publication_config request,
      disk_committed_configuration = publication_previous_config request
    \<rparr>"
    unfolding publish_successor_def by blast
  have acked_le_later: "disk_term acked \<le> later" using acked_le le by (rule order_trans)
  have fields: "disk_position best = publication_position request"
    "disk_value best = payload"
    "disk_accepted_configuration best = publication_config request"
    "disk_committed_configuration best = publication_previous_config request"
    using arg_cong[where f = disk_position, OF best_eq] arg_cong[where f = disk_value, OF best_eq]
      arg_cong[where f = disk_accepted_configuration, OF best_eq]
      arg_cong[where f = disk_committed_configuration, OF best_eq]
    by simp_all
  show ?thesis unfolding publish_successor_def
  proof (rule exI[where x = sender], rule exI[where x = destination], rule exI[where x = request],
         rule exI[where x = payload], intro conjI)
    show "Publish_Msg sender destination request payload \<in> messages" by (rule msg)
    show "position_term (publication_position request) = disk_term acked" by (rule same_term)
    show "\<not> (position_term (publication_position request) = position_term (disk_position acked)
             \<and> position_version (publication_position request) \<le> position_version (disk_position acked))"
      by (rule fresh)
    show "disk_term acked \<le> disk_term (best\<lparr>disk_term := later\<rparr>)" using acked_le_later by simp
    show "best\<lparr>disk_term := later\<rparr> = \<lparr>
      disk_term                    = disk_term (best\<lparr>disk_term := later\<rparr>),
      disk_position                = publication_position request,
      disk_value                   = payload,
      disk_accepted_configuration  = publication_config request,
      disk_committed_configuration = publication_previous_config request
    \<rparr>"
      by (rule node_disk_state.equality) (simp_all add: fields unit_eq)
  qed
qed

lemma restart_paths_ok_read:
  assumes ok: "restart_paths_ok messages store paths acked"
  assumes read: "restart_read store paths disk"
  shows "disk = acked \<or> term_successor acked disk \<or> publish_successor messages acked disk"
proof -
  from ok obtain home where home: "home \<in> paths" "store home = Some acked" unfolding restart_paths_ok_def by blast
  then have acked_in: "acked \<in> path_copies store paths" unfolding path_copies_def by blast
  from read acked_in obtain best where best_in: "best \<in> path_copies store paths"
    and best_max: "\<And>other. other \<in> path_copies store paths \<Longrightarrow> disk_rank other \<le> disk_rank best"
    and term_ge: "\<And>other. other \<in> path_copies store paths \<Longrightarrow> disk_term other \<le> disk_term disk"
    and disk_eq: "disk = best\<lparr>disk_term := disk_term disk\<rparr>"
    unfolding restart_read_def by auto
  have ge: "disk_rank acked \<le> disk_rank best" by (rule best_max[OF acked_in])
  from best_in obtain path where "path \<in> paths" "store path = Some best" unfolding path_copies_def by blast
  with ok have kinds: "best = acked
                       \<or> disk_rank best < disk_rank acked
                       \<or> term_successor acked best
                       \<or> publish_successor messages acked best"
    unfolding restart_paths_ok_def by blast
  with ge have kinds': "best = acked
                        \<or> term_successor acked best
                        \<or> publish_successor messages acked best" by auto
  have best_term: "disk_term best \<le> disk_term disk" by (rule term_ge[OF best_in])
  show ?thesis
  proof (cases "disk_term best = disk_term disk")
    case True
    then have "disk = best" using disk_eq by (cases best) simp
    then show ?thesis using kinds' by simp
  next
    case False
    with best_term have later: "disk_term best < disk_term disk" by simp
    from kinds' show ?thesis
    proof (elim disjE)
      assume "best = acked"
      then show ?thesis using later disk_eq unfolding term_successor_def by auto
    next
      assume "term_successor acked best"
      then obtain best_term_value where acked_lt: "disk_term acked < best_term_value"
        and best_eq: "best = acked\<lparr>disk_term := best_term_value\<rparr>"
        unfolding term_successor_def by metis
      then have "disk_term best = best_term_value" by simp
      with later acked_lt have "disk_term acked < disk_term disk" by simp
      moreover have "disk = acked\<lparr>disk_term := disk_term disk\<rparr>" using disk_eq best_eq by simp
      ultimately show ?thesis unfolding term_successor_def by simp
    next
      assume ps: "publish_successor messages acked best"
      have "publish_successor messages acked (best\<lparr>disk_term := disk_term disk\<rparr>)"
        by (rule publish_successor_raise[OF ps best_term])
      then have "publish_successor messages acked disk" using disk_eq by simp
      then show ?thesis by simp
    qed
  qed
qed

lemma restart_read_exists:
  assumes paths: "finite paths"
  shows "\<exists>disk. restart_read store paths disk"
proof (cases "path_copies store paths = {}")
  case True
  then show ?thesis unfolding restart_read_def by auto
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
    and best_max: "\<And>other. other \<in> path_copies store paths \<Longrightarrow> disk_rank other \<le> disk_rank best"
    using position_maximum[OF finite_copies nonempty, of disk_rank] by blast
  let ?terms = "disk_term ` path_copies store paths"
  have finite_terms: "finite ?terms" using finite_copies by (rule finite_imageI)
  have terms_nonempty: "?terms \<noteq> {}" using nonempty by simp
  let ?top = "Max ?terms"
  have top_in: "?top \<in> ?terms" using Max_in[OF finite_terms terms_nonempty] .
  have top_ge: "\<And>other. other \<in> path_copies store paths \<Longrightarrow> disk_term other \<le> ?top"
    using Max_ge[OF finite_terms] by blast
  show ?thesis unfolding restart_read_def
    by (rule exI[of _ "best\<lparr>disk_term := ?top\<rparr>"], rule disjI2, rule bexI[OF _ best_in])
       (use top_in top_ge best_max in auto)
qed

lemma restart_paths_ok_reads:
  assumes ok: "java_started state node \<longrightarrow> restart_paths_ok
                                             (java_messages state)
                                             (java_copies state node)
                                             paths
                                             (java_disk state node)"
  shows "java_started state node \<longrightarrow> (\<exists>disk. restart_read (java_copies state node) paths disk) \<longrightarrow>
           read_disk (java_copies state node) paths = java_disk state node
           \<or> term_successor (java_disk state node) (read_disk (java_copies state node) paths)
           \<or> publish_successor
                 (java_messages state)
                 (java_disk state node)
                 (read_disk (java_copies state node) paths)"
proof (intro impI)
  assume started: "java_started state node" and readable: "\<exists>disk. restart_read
                                                                      (java_copies state node)
                                                                      paths
                                                                      disk"
  have "restart_read (java_copies state node) paths (read_disk (java_copies state node) paths)"
    using readable unfolding read_disk_def by (rule someI_ex)
  from restart_paths_ok_read[OF ok[rule_format, OF started] this]
  show "read_disk (java_copies state node) paths = java_disk state node
        \<or> term_successor (java_disk state node) (read_disk (java_copies state node) paths)
        \<or> publish_successor
              (java_messages state)
              (java_disk state node)
              (read_disk (java_copies state node) paths)" .
qed

lemma crash_paths_ok_read:
  assumes ok: "crash_paths_ok store paths acked written"
  assumes read: "restart_read store paths disk"
  shows "disk = acked \<or> disk = written"
proof -
  from ok have rank_le: "disk_rank acked \<le> disk_rank written" and term_le: "disk_term acked \<le> disk_term written"
    unfolding crash_paths_ok_def by blast+
  from ok obtain home where home: "home \<in> paths" "store home = Some acked
                                                  \<or> store home = Some written"
    unfolding crash_paths_ok_def by blast
  then obtain kept where kept: "kept \<in> path_copies store paths" "kept = acked \<or> kept = written"
    unfolding path_copies_def by blast
  from read kept(1) obtain best where best_in: "best \<in> path_copies store paths"
    and best_max: "\<And>other. other \<in> path_copies store paths \<Longrightarrow> disk_rank other \<le> disk_rank best"
    and term_ge: "\<And>other. other \<in> path_copies store paths \<Longrightarrow> disk_term other \<le> disk_term disk"
    and some_term: "\<exists>other\<in>path_copies store paths. disk_term other = disk_term disk"
    and disk_eq: "disk = best\<lparr>disk_term := disk_term disk\<rparr>"
    unfolding restart_read_def by auto
  have kinds: "\<And>copy. copy \<in> path_copies store paths \<Longrightarrow>
      copy = acked
      \<or> copy = written
      \<or> (disk_rank copy < disk_rank acked
         \<and> disk_rank copy < disk_rank written
         \<and> disk_term copy \<le> disk_term acked)"
    using ok unfolding crash_paths_ok_def path_copies_def by blast
  have kept_le: "disk_rank kept \<le> disk_rank best" by (rule best_max[OF kept(1)])
  have copy_term_le: "\<And>copy. copy \<in> path_copies store paths \<Longrightarrow> disk_term copy \<le> disk_term written"
  proof -
    fix copy assume in_copies: "copy \<in> path_copies store paths"
    from kinds[OF in_copies] show "disk_term copy \<le> disk_term written"
      using term_le by (auto intro: order_trans)
  qed
  from kinds[OF best_in] kept(2) kept_le have best_kind: "best = acked \<or> best = written" by auto
  have disk_term_eq: "disk_term disk = disk_term best"
  proof -
    from some_term obtain other where other_in: "other \<in> path_copies store paths"
      and other_term: "disk_term other = disk_term disk" by blast
    show ?thesis
    proof (cases "best = written")
      case True
      have "disk_term disk \<le> disk_term written" using other_term copy_term_le[OF other_in] by simp
      moreover have "disk_term written \<le> disk_term disk" using term_ge[OF best_in] True by simp
      ultimately show ?thesis using True by simp
    next
      case False
      with best_kind have acked_best: "best = acked" by simp
      have copies_le: "\<And>copy. copy \<in> path_copies store paths \<Longrightarrow> disk_term copy \<le> disk_term acked"
      proof -
        fix copy assume in_copies: "copy \<in> path_copies store paths"
        from kinds[OF in_copies] show "disk_term copy \<le> disk_term acked"
        proof (elim disjE)
          assume "copy = acked" then show ?thesis by simp
        next
          assume "copy = written"
          with in_copies best_max have "disk_rank written \<le> disk_rank best" by blast
          with acked_best rank_le have "disk_rank written = disk_rank acked" by simp
          then have "disk_term written = disk_term acked" unfolding disk_rank_def by simp
          then show ?thesis using \<open>copy = written\<close> by simp
        next
          assume "disk_rank copy < disk_rank acked
                  \<and> disk_rank copy < disk_rank written
                  \<and> disk_term copy \<le> disk_term acked"
          then show ?thesis by simp
        qed
      qed
      have "disk_term disk \<le> disk_term acked" using other_term copies_le[OF other_in] by simp
      moreover have "disk_term acked \<le> disk_term disk" using term_ge[OF best_in] acked_best by simp
      ultimately show ?thesis using acked_best by simp
    qed
  qed
  then have "disk = best" using disk_eq by (cases best) simp
  then show ?thesis using best_kind by simp
qed

lemma read_disk_unstarted:
  assumes "\<not> java_started state node" "\<not> java_decommissioned state node"
  shows "read_disk (java_copies state node) paths = empty_disk"
proof -
  from assms have never: "java_copies state node = (\<lambda>_. None)"
    by (cases "java_node state node") (simp_all add: java_copies_def java_started_def java_decommissioned_def)
  have empty: "path_copies (java_copies state node) paths = {}" by (simp add: never path_copies_def)
  have reads: "restart_read (java_copies state node) paths empty_disk"
    using empty unfolding restart_read_def by simp
  have unique: "\<And>disk. restart_read (java_copies state node) paths disk \<Longrightarrow> disk = empty_disk"
    using empty unfolding restart_read_def by simp
  show ?thesis unfolding read_disk_def
    by (rule some_equality[of "restart_read (java_copies state node) paths" empty_disk, OF reads unique])
qed

text \<open>
  The node that a call is made on. A call changes only the state of this node, apart from the messages.
  \<open>write_action action\<close> says that the call \<open>action\<close> is one of the calls of \<open>CoordinationState\<close> that write the
  persisted state of a master-eligible node, through its \<open>LucenePersistedState\<close>, to every path: the bootstrap,
  a vote, the acceptance of a publication, and the commit. A write of the worker of an \<open>AsyncPersistedState\<close> can
  also fail part way, but the model does not follow it.
\<close>

fun action_node :: "java_action \<Rightarrow> node" where
  "action_node (Java_Set_Initial_State
                    node
                    initial_position
                    new_value
                    initial_accepted_config
                    initial_committed_config)
   =
    node"
| "action_node (Java_Handle_Start_Join voter candidate new_term) = voter"
| "action_node (Java_Handle_Join voter voter_role candidate join_term voter_position) = candidate"
| "action_node (Java_Handle_Client_Value
                    leader
                    new_term
                    version
                    new_value
                    new_config
                    previous_config)
   =
    leader"
| "action_node (Java_Handle_Publish_Request node request new_value) = node"
| "action_node (Java_Handle_Publish_Response voter voter_role leader position) = leader"
| "action_node (Java_Handle_Commit node leader position) = node"
| "action_node (Java_Restart node new_role paths) = node"
| "action_node (Java_Prepare_Write action) = action_node action"
| "action_node (Java_Write_Path action path) = action_node action"
| "action_node (Java_Fail_Write action) = action_node action"
| "action_node (Java_Finish_Write action) = action_node action"
| "action_node (Java_Restart_In_Write action new_role paths) = action_node action"
| "action_node (Java_Decommission node) = node"
| "action_node (Java_Claim_Persist node) = node"
| "action_node (Java_Persist_Term node) = node"
| "action_node (Java_Persist_State node) = node"

fun write_action :: "java_action \<Rightarrow> bool" where
  "write_action
       (Java_Set_Initial_State
            node
            initial_position
            new_value
            initial_accepted_config
            initial_committed_config)
   =
    True"
| "write_action (Java_Handle_Start_Join voter candidate new_term) = True"
| "write_action (Java_Handle_Publish_Request node request new_value) = True"
| "write_action (Java_Handle_Commit node leader position) = True"
| "write_action action = False"

text \<open>
  \<open>write_step action\<close> says that \<open>action\<close> is a step of a write, or a restart in the middle of one. Every other action is
  a call that does everything it does in one step.
\<close>

fun write_step :: "java_action \<Rightarrow> bool" where
  "write_step (Java_Prepare_Write action) = True"
| "write_step (Java_Write_Path action path) = True"
| "write_step (Java_Fail_Write action) = True"
| "write_step (Java_Finish_Write action) = True"
| "write_step (Java_Restart_In_Write action new_role paths) = True"
| "write_step action = False"

lemma write_step_cases:
  assumes "write_step action"
  obtains (Java_Prepare_Write) inner where "action = Java_Prepare_Write inner"
  | (Java_Write_Path) inner path where "action = Java_Write_Path inner path"
  | (Java_Fail_Write) inner where "action = Java_Fail_Write inner"
  | (Java_Finish_Write) inner where "action = Java_Finish_Write inner"
  | (Java_Restart_In_Write) inner new_role paths where "action
                                                        = Java_Restart_In_Write inner new_role paths"
  using assms by (cases action) simp_all

lemma java_pending_started: "java_pending state node \<noteq> None \<Longrightarrow> java_started state node"
  by (cases "java_node state node") (simp_all add: java_pending_def java_started_def)

text \<open>
  A restart reads the paths that it is given (see \<open>restart_read\<close>) and writes what it read to every one of them,
  which become the node's active paths. A node that cannot start, because it is decommissioned or because the
  paths are inconsistent, does nothing.
\<close>

definition java_restart :: "java_state \<Rightarrow> node \<Rightarrow> role \<Rightarrow> data_path set \<Rightarrow> java_state" where
  "java_restart state node new_role paths =
    (if java_decommissioned state node \<or> \<not> (\<exists>disk. restart_read (java_copies state node) paths disk)
     then state
     else
       let old_disk = read_disk (java_copies state node) paths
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
       (Java_Set_Initial_State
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
| "java_call state (Java_Handle_Start_Join voter candidate new_term) =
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

| "java_call state (Java_Handle_Join voter voter_role candidate join_term voter_position) =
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
       (Java_Handle_Client_Value leader new_term version new_value new_config previous_config)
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
| "java_call state (Java_Handle_Publish_Request node request new_value) =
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
| "java_call state (Java_Handle_Publish_Response voter voter_role leader position) =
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
| "java_call state (Java_Handle_Commit node leader position) =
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
| "java_call state (Java_Restart node new_role paths) = java_restart state node new_role paths"
(* A call of a master-eligible node that writes its persisted state to the data paths (write_action) is made of
   several steps. The writer prepares its commit on every path, which writes nothing that a restart reads: if it
   fails then the call throws an exception, nothing has changed on disk, and the node carries on, so the model
   does not follow it. Java_Prepare_Write is the point after which the call is committing. The writer then
   completes the commit on the paths one at a time (Java_Write_Path), and the model lets it take them in any order.
   Once it has written every path (Java_Finish_Write) the call returns, and does what the call does, which
   includes the messages that it returns. While the call is writing it holds the mutex, and the node does nothing
   else. The node's disk, which is the one that it has acknowledged, and its in-memory state do not change until
   the call returns. The call is only a call of the node that the paths belong to and that changes its state.

   If completing a commit fails then the writer throws an IOError, having written some paths and not others
   (Java_Fail_Write). The call does not return, so it acknowledges nothing and sends no message, and its in-memory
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
   commit writes nothing and can keep being recovered from by the next full write. So, after Java_Fail_Write, no
   call writes any path until the node restarts, which is a flag that Java_Write_Path and Java_Finish_Write
   respect, and that a restart clears (java_start). Nothing is lost by letting the node go on, as it does in
   Java, until it halts. Its calls that do not write change its in-memory state and its messages, but
   not its paths (java_set), and a restart does not read memory. What a restart reads is then one of the
   copies that the failed write was choosing between (crash_paths_ok), and not a copy that is ahead of
   what the node has acknowledged since.

   A restart while the write is pending (Java_Restart_In_Write) reads the best of the paths that it is given. If it
   reads the disk that the call was writing then the node is where it would be if the call had completed, and
   then halted, so the model does what that does, including the messages that the call returns, which the model
   never has to deliver. Otherwise the node has lost the call, and the model does not add its messages. A
   restart that reads anything else is not allowed (crash_paths_ok). The model evaluates the call as it
   would be now, so the caller must respect the contract of the call at the time of the restart too: a call of
   the node that changed the in-memory state that the contract of the call depends on in the meantime is
   not covered. *)
| "java_call state (Java_Prepare_Write action) =
    (let node = action_node action
     in if write_action action
           \<and> java_started state node
           \<and> java_pending state node = None
           \<and> node_role (java_memory (java_call state action) node) = Master_Eligible
           \<and> java_call state action \<noteq> state
        then java_with_write state node (Some action) False
        else state)"
| "java_call state (Java_Write_Path action path) =
    (let node = action_node action
     in if java_pending state node = Some action
           \<and> \<not> java_failed state node
           \<and> path \<in> java_active state node
        then java_with_copies
                 state
                 node
                 ((java_copies state node)(path := Some (java_disk (java_call state action) node)))
        else state)"
| "java_call state (Java_Fail_Write action) =
    (let node = action_node action
     in if java_pending state node = Some action \<and> \<not> java_failed state node
        then java_with_write state node (Some action) True
        else state)"
| "java_call state (Java_Finish_Write action) =
    (let node = action_node action
     in if java_pending state node = Some action
           \<and> \<not> java_failed state node
           \<and> (\<forall>path\<in>java_active state node.
                 java_copies state node path = Some (java_disk (java_call state action) node))
        then java_with_write (java_call state action) node None False
        else state)"
| "java_call state (Java_Restart_In_Write action new_role paths) =
    (let node = action_node action;
         after_call = java_call state action;
         written = java_disk after_call node;
         crashed_copies = java_copies state node
     in if java_pending state node = Some action \<and> (\<exists>disk. restart_read crashed_copies paths disk)
        then (if read_disk crashed_copies paths = written
              then java_restart
                       (java_with_copies after_call node crashed_copies)
                       node
                       new_role
                       paths
              else java_restart state node new_role paths)
        else state)"
| "java_call state (Java_Decommission node) = state\<lparr>java_node := (java_node state)(node := Decommissioned)\<rparr>"
(* The worker of an AsyncPersistedState runs one task (doRun) at a time, on a single thread. The task
   claims the queued term and the queued state together, under the mutex, which clears the flags
   and reads the current term and last accepted state (Java_Claim_Persist). Then it writes the term
   that it claimed, and then the state that it claimed (Java_Persist_Term and Java_Persist_State),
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
   This is why Java_Claim_Persist needs no state of its own for the scheduler: its guard, that a
   flag is set and that the previous task has written everything that it claimed (so its claims
   are clear), says that a task is waiting and that the thread is free.

   Not modelled: a write that fails, in which case the worker logs the exception, and the task ends
   without writing what it still has to write. *)
| "java_call state (Java_Claim_Persist node) =
    (let node_memory_state = java_memory state node
     in java_put
            state
            node
            (node_role node_memory_state = Data_Only
             \<and> claimed_term node_memory_state = None
             \<and> claimed_state node_memory_state = None
             \<and> (term_queued node_memory_state \<or> state_queued node_memory_state))
            (node_memory_state\<lparr>
              term_queued   := False,
              state_queued  := False,
              claimed_term  := (if term_queued node_memory_state then Some (current_term node_memory_state) else None),
              claimed_state := (if state_queued node_memory_state
                                then Some (last_accepted_position node_memory_state, last_accepted_value node_memory_state)
                                else None)
            \<rparr>)
            {})"
| "java_call state (Java_Persist_Term node) =
    (let node_memory_state = java_memory state node
     in java_persist
            state
            node
            (node_role node_memory_state = Data_Only \<and> claimed_term node_memory_state \<noteq> None)
            (node_memory_state\<lparr>claimed_term := None\<rparr>)
            ((java_disk state node)\<lparr>disk_term := the (claimed_term node_memory_state)\<rparr>))"
| "java_call state (Java_Persist_State node) =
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

section \<open>Caller contract\<close>

text \<open>
  The class does not enforce everything that it relies on. The caller must
  ensure the following whenever a call changes the state. A call that changes nothing is always
  permitted, whether the class rejects it or not.

  \<^item> Configurations are made of node IDs (the stale marker excepted, and only the
    configurations that the caller supplies must be free of it). A node can change its roles across
    restarts (\<open>Java_Restart\<close>), so any ID may be master-eligible after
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
       (Java_Set_Initial_State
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
| "action_contract initial_configuration state (Java_Handle_Start_Join voter candidate new_term)
   =
    True"
| "action_contract
       initial_configuration
       state
       (Java_Handle_Join voter voter_role candidate join_term voter_position)
   =
    (node_role (java_memory state candidate) = Master_Eligible
     \<and> Join_Msg voter voter_role candidate join_term voter_position \<in> java_messages state)"
| "action_contract
       initial_configuration
       state
       (Java_Handle_Client_Value leader new_term version new_value new_config previous_config)
   =
    (node_role (java_memory state leader) = Master_Eligible
     \<and> new_config \<subseteq> range ConfigNode
     \<and> previous_config = last_committed_configuration (java_memory state leader))"
| "action_contract initial_configuration state (Java_Handle_Publish_Request node request new_value)
   =
    ((\<exists>sender. Publish_Msg sender (address_of state node) request new_value \<in> java_messages state)
     \<and> publication_config request \<subseteq> range ConfigNode
     \<and> publication_previous_config request \<subseteq> range ConfigNode)"
| "action_contract
       initial_configuration
       state
       (Java_Handle_Publish_Response voter voter_role leader position)
   =
    (node_role (java_memory state leader) = Master_Eligible
     \<and> Response_Msg voter voter_role (address_of state leader) position \<in> java_messages state)"
| "action_contract initial_configuration state (Java_Handle_Commit node leader position)
   =
    (let node_memory_state = java_memory state node
     in Commit_Msg leader (address_of state node) position \<in> java_messages state
        \<and> (election_won node_memory_state
           \<and> position_version position \<noteq> last_published_version node_memory_state \<longrightarrow>
            last_committed_configuration node_memory_state = last_accepted_configuration node_memory_state))"
| "action_contract initial_configuration state (Java_Restart node new_role paths) =
    (java_started state node \<longrightarrow> restart_paths_ok
                                   (java_messages state)
                                   (java_copies state node)
                                   paths
                                   (java_disk state node))"
| "action_contract initial_configuration state (Java_Prepare_Write action) = True"
| "action_contract initial_configuration state (Java_Write_Path action path) = True"
| "action_contract initial_configuration state (Java_Fail_Write action) = True"
| "action_contract initial_configuration state (Java_Finish_Write action) = True"
| "action_contract initial_configuration state (Java_Restart_In_Write action new_role paths) = True"
| "action_contract initial_configuration state (Java_Decommission node) = True"
| "action_contract initial_configuration state (Java_Claim_Persist node) = True"
| "action_contract initial_configuration state (Java_Persist_Term node) = True"
| "action_contract initial_configuration state (Java_Persist_State node) = True"

text \<open>
  The steps of a write (see \<open>java_call\<close>). The call that a node is writing must respect \<open>action_contract\<close>, and
  be a call that writes: it is a call of a master-eligible node. A node does nothing else while it is writing,
  apart from failing (\<open>Java_Fail_Write\<close>) and restarting (\<open>Java_Restart_In_Write\<close>), whose restart may only read
  what the paths hold if that is the disk that the node acknowledged or the disk that the call was writing
  (\<open>crash_paths_ok\<close>), or an empty disk if no path holds anything. The node's calls that do not write go on
  after the writer has failed. The calls that write are only made through the steps.
\<close>

fun caller_contract ::
  "config \<Rightarrow> java_state \<Rightarrow> java_action \<Rightarrow> bool" where
  "caller_contract initial_configuration state (Java_Prepare_Write action) =
    (write_action action
     \<and> node_role (java_memory (java_call state action) (action_node action)) = Master_Eligible
     \<and> java_pending state (action_node action) = None
     \<and> action_contract initial_configuration state action)"
| "caller_contract initial_configuration state (Java_Write_Path action path) =
    (java_pending state (action_node action) = Some action
     \<and> \<not> java_failed state (action_node action)
     \<and> write_action action)"
| "caller_contract initial_configuration state (Java_Fail_Write action) =
    (java_pending state (action_node action) = Some action
     \<and> \<not> java_failed state (action_node action)
     \<and> write_action action)"
| "caller_contract initial_configuration state (Java_Finish_Write action) =
    (java_pending state (action_node action) = Some action
     \<and> \<not> java_failed state (action_node action)
     \<and> write_action action
     \<and> action_contract initial_configuration state action)"
| "caller_contract initial_configuration state (Java_Restart_In_Write action new_role paths) =
    (java_pending state (action_node action) = Some action
     \<and> write_action action
     \<and> node_role (java_memory (java_call state action) (action_node action)) = Master_Eligible
     \<and> action_contract initial_configuration state action
     \<and> crash_paths_ok
           (java_copies state (action_node action))
           paths
           (java_disk state (action_node action))
           (java_disk (java_call state action) (action_node action)))"
| "caller_contract initial_configuration state action =
    (action_contract initial_configuration state action
     \<and> (java_pending state (action_node action) = None \<or> java_failed state (action_node action))
     \<and> \<not> (write_action action
          \<and> node_role (java_memory (java_call state action) (action_node action)) = Master_Eligible))"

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
