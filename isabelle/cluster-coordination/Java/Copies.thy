theory Copies
  imports Link "../Client/Values"
begin

section \<open>Every path holds a legitimate copy\<close>

text \<open>
  \<open>copies_ok\<close> (see \<open>Model\<close>) says that every copy on a path of a node is strictly earlier than the on-disk state that the
  node persisted, or ahead of it in a way that a write of the node could have left. This theory shows that it is
  preserved by every call that respects the caller contract, given the link to the abstract state, and that the values
  of the nodes are published. A call changes the persisted state that a node persists only by a legitimate step
  (\<open>persisted_state_step\<close>), and then every copy that was legitimate is still legitimate (\<open>ahead_trans\<close>). The copies that a call
  writes to the paths are the new on-disk state, or for the steps of a write the persisted state that the write is making, which is a
  legitimate step from the persisted state.
\<close>

lemma ahead_base_mono:
  assumes "ahead_base initial_configuration messages persisted_state base" "messages \<subseteq> more_messages"
  shows "ahead_base initial_configuration more_messages persisted_state base"
  using assms(1)
proof (cases rule: ahead_base_cases)
  case same
  then show ?thesis unfolding ahead_base_def by simp
next
  case (publish sender destination request payload)
  have mem: "Publish_Msg sender destination request payload \<in> more_messages" using publish(1) assms(2) by blast
  show ?thesis unfolding ahead_base_def
    by (rule disjI2, rule disjI1, rule exI[of _ sender], rule exI[of _ destination], rule exI[of _ request],
        rule exI[of _ payload]) (use publish mem in auto)
next
  case (commit leader destination commit_position)
  have mem: "Commit_Msg leader destination commit_position \<in> more_messages" using commit(1) assms(2) by blast
  show ?thesis unfolding ahead_base_def
    by (rule disjI2, rule disjI2, rule disjI1, rule exI[of _ leader], rule exI[of _ destination],
        rule exI[of _ commit_position]) (use commit mem in auto)
next
  case bootstrap
  show ?thesis unfolding ahead_base_def
    by (rule disjI2, rule disjI2, rule disjI2, rule disjI1) (use bootstrap in auto)
next
  case (stale_write other_position other_value)
  have mem: "claim_pair more_messages other_position other_value" using stale_write(3) assms(2) by (rule claim_pair_mono)
  show ?thesis unfolding ahead_base_def
    by (rule disjI2, rule disjI2, rule disjI2, rule disjI2)
       (use stale_write mem in \<open>auto intro!: exI[where x = other_position] exI[where x = other_value]\<close>)
qed

lemma ahead_any_mono:
  assumes "ahead_any initial_configuration messages persisted_state copy" "messages \<subseteq> more_messages"
  shows "ahead_any initial_configuration more_messages persisted_state copy"
  using assms unfolding ahead_any_def by (blast intro: ahead_base_mono)

lemma ahead_ok_mono:
  assumes "ahead_ok initial_configuration messages persisted_state copy" "messages \<subseteq> more_messages"
  shows "ahead_ok initial_configuration more_messages persisted_state copy"
  using assms unfolding ahead_ok_def by (blast intro: ahead_base_mono)

lemma persisted_state_step_mono:
  assumes "persisted_state_step initial_configuration messages persisted_state next_persisted_state" "messages \<subseteq> more_messages"
  shows "persisted_state_step
             initial_configuration
             more_messages
             persisted_state
             next_persisted_state"
  using assms unfolding persisted_state_step_def by (blast intro: ahead_ok_mono)

lemma ahead_ok_ahead_any:
  assumes "ahead_ok initial_configuration messages persisted_state copy"
  shows "ahead_any initial_configuration messages persisted_state copy"
  using assms unfolding ahead_ok_def ahead_any_def by blast

lemma on_disk_state_wf_term_up:
  assumes "on_disk_state_wf on_disk_state" "on_disk_term on_disk_state \<le> new_term"
  shows "on_disk_state_wf (on_disk_state\<lparr>on_disk_term := new_term\<rparr>)"
  using assms unfolding on_disk_state_wf_def by (auto intro: order_trans)

lemma ahead_base_term:
  assumes "ahead_base initial_configuration messages persisted_state base"
  shows "on_disk_term base = on_disk_term persisted_state"
  using assms by (cases rule: ahead_base_cases) simp_all

lemma on_disk_state_wf_ahead_base:
  assumes "on_disk_state_wf persisted_state" "ahead_base
                                                  initial_configuration
                                                  messages
                                                  persisted_state
                                                  base"
  shows "on_disk_state_wf base"
  using assms(2)
proof (cases rule: ahead_base_cases)
  case same
  then show ?thesis using assms(1) by simp
next
  case (publish sender destination request payload)
  then show ?thesis unfolding on_disk_state_wf_def by simp
next
  case (commit leader destination commit_position)
  then show ?thesis using assms(1) unfolding on_disk_state_wf_def by simp
next
  case bootstrap
  then show ?thesis using assms(1) unfolding on_disk_state_wf_def by simp
next
  case (stale_write other_position other_value)
  then show ?thesis unfolding on_disk_state_wf_def by simp
qed

lemma on_disk_state_wf_persisted_state_step:
  assumes "on_disk_state_wf persisted_state" "persisted_state_step
                                                  initial_configuration
                                                  messages
                                                  persisted_state
                                                  next_persisted_state"
  shows "on_disk_state_wf next_persisted_state"
proof -
  from assms(2) show ?thesis unfolding persisted_state_step_def
  proof
    assume "ahead_ok initial_configuration messages persisted_state next_persisted_state"
    then obtain base later where hb: "ahead_base initial_configuration messages persisted_state base"
      and le: "on_disk_term persisted_state \<le> later" and next_eq: "next_persisted_state = base\<lparr>on_disk_term := later\<rparr>"
      unfolding ahead_ok_def by blast
    have "on_disk_state_wf base" using assms(1) hb by (rule on_disk_state_wf_ahead_base)
    moreover have "on_disk_term base = on_disk_term persisted_state" using hb by (rule ahead_base_term)
    ultimately show ?thesis using le next_eq unfolding on_disk_state_wf_def by simp
  next
    assume "stale_step persisted_state next_persisted_state"
    then show ?thesis unfolding stale_step_def on_disk_state_wf_def by simp
  qed
qed

lemma started_alive: "java_started state node \<Longrightarrow> \<not> java_decommissioned state node"
  by (cases "java_node state node") (simp_all add: java_started_def java_decommissioned_def)

lemma persisted_state_of_queue[simp]: "persisted_state_of (queue_term memory) = persisted_state_of memory" "persisted_state_of (queue_state memory) = persisted_state_of memory"
  by (simp_all add: queue_term_def queue_state_def persisted_state_of_def)

lemma queue_memory_fields[simp]:
  "last_accepted_position (queue_term memory) = last_accepted_position memory"
  "last_accepted_value (queue_term memory) = last_accepted_value memory"
  "last_accepted_configuration (queue_term memory) = last_accepted_configuration memory"
  "last_committed_configuration (queue_term memory) = last_committed_configuration memory"
  "last_accepted_position (queue_state memory) = last_accepted_position memory"
  "last_accepted_value (queue_state memory) = last_accepted_value memory"
  "last_accepted_configuration (queue_state memory) = last_accepted_configuration memory"
  "last_committed_configuration (queue_state memory) = last_committed_configuration memory"
  by (simp_all add: queue_term_def queue_state_def)

lemma copies_ok_with_write[simp]:
  "copies_ok initial_configuration (java_with_write state node pending remaining failed) = copies_ok initial_configuration state"
  unfolding copies_ok_def by simp

lemma copies_ok_with_persisted_state_same:
  "copies_ok initial_configuration (java_with_persisted_state
                                        state
                                        node
                                        (java_persisted_state state node))
   =
    copies_ok initial_configuration state"
  by (simp add: java_with_persisted_state_idem)

lemma copies_ok_with_recorded[simp]:
  "copies_ok initial_configuration (java_with_recorded state node recorded) = copies_ok initial_configuration state"
  unfolding copies_ok_def by simp

lemma ahead_ok_published_position:
  assumes "ahead_ok initial_configuration messages persisted_state next_persisted_state"
  assumes "published_position messages (on_disk_position persisted_state)"
  shows "published_position messages (on_disk_position next_persisted_state)"
proof -
  from assms(1) obtain base later where hb: "ahead_base
                                                 initial_configuration
                                                 messages
                                                 persisted_state
                                                 base"
    and next_eq: "next_persisted_state = base\<lparr>on_disk_term := later\<rparr>"
    unfolding ahead_ok_def by blast
  from hb show ?thesis
  proof (cases rule: ahead_base_cases)
    case same
    then show ?thesis using assms(2) next_eq by simp
  next
    case (publish sender destination request payload)
    have "published_position messages (publication_position request)"
      unfolding published_position_def using publish(1) by blast
    then show ?thesis using publish(4) next_eq by simp
  next
    case (commit leader destination commit_position)
    then show ?thesis using assms(2) next_eq by simp
  next
    case bootstrap
    then show ?thesis using assms(2) next_eq by simp
  next
    case (stale_write other_position other_value)
    then show ?thesis using claim_pair_position next_eq by simp
  qed
qed

lemma copies_ok_set_copies:
  assumes ok: "copies_ok initial_configuration state" and started: "java_started state node"
  assumes legit: "\<And>path copy. new_store path = Some copy \<Longrightarrow>
      java_copies state node path = Some copy
      \<or> on_disk_state_order copy < on_disk_state_order (java_persisted_state state node)
      \<or> ahead_any initial_configuration (java_messages state) (java_persisted_state state node) copy"
  shows "copies_ok initial_configuration (java_with_copies state node new_store)"
proof -
  from ok have nodes: "\<And>n. java_started state n \<Longrightarrow> on_disk_state_wf (java_persisted_state state n)
                                                  \<and> (\<forall>startup_term startup_position.
                                                        startup_persisted (java_memory state n) = Some (startup_term, startup_position) \<longrightarrow>
                                                        published_position (java_messages state) startup_position)"
    and old: "\<And>n p c. java_copies state n p = Some c \<Longrightarrow>
      on_disk_state_order c < on_disk_state_order (java_persisted_state state n)
      \<or> ahead_any initial_configuration (java_messages state) (java_persisted_state state n) c"
    unfolding copies_ok_def by blast+
  show ?thesis unfolding copies_ok_def
  proof (rule conjI)
    show "\<forall>n. java_started (java_with_copies state node new_store) n \<longrightarrow>
            on_disk_state_wf (java_persisted_state (java_with_copies state node new_store) n)
            \<and> (\<forall>startup_term startup_position.
                  startup_persisted (java_memory (java_with_copies state node new_store) n)
                  = Some (startup_term, startup_position) \<longrightarrow>
                  published_position (java_messages (java_with_copies state node new_store)) startup_position)"
      using nodes by simp
  next
    show "\<forall>n p c. java_copies (java_with_copies state node new_store) n p = Some c \<longrightarrow>
            on_disk_state_order c < on_disk_state_order (java_persisted_state (java_with_copies
                                                                                   state
                                                                                   node
                                                                                   new_store) n)
            \<or> ahead_any
                  initial_configuration
                  (java_messages (java_with_copies state node new_store))
                  (java_persisted_state (java_with_copies state node new_store) n)
                  c"
    proof (intro allI impI)
      fix n p c
      assume copy: "java_copies (java_with_copies state node new_store) n p = Some c"
      show "on_disk_state_order c < on_disk_state_order (java_persisted_state (java_with_copies
                                                                                   state
                                                                                   node
                                                                                   new_store) n)
            \<or> ahead_any
                  initial_configuration
                  (java_messages (java_with_copies state node new_store))
                  (java_persisted_state (java_with_copies state node new_store) n)
                  c"
      proof (cases "n = node")
        case True
        with copy started have "new_store p = Some c" by simp
        from legit[OF this] show ?thesis using old True by auto
      next
        case False
        with copy have "java_copies state n p = Some c" by simp
        from old[OF this] show ?thesis by simp
      qed
    qed
  qed
qed

lemma copies_ok_patch_persisted_state:
  assumes ok: "copies_ok initial_configuration state" and started: "java_started state node"
  shows "copies_ok initial_configuration
           (java_with_copies
                state
                node
                ((java_copies state node)(path := Some (java_persisted_state state node))))"
proof (rule copies_ok_set_copies[OF ok started])
  fix other_path copy
  assume "((java_copies state node)(path := Some (java_persisted_state state node))) other_path = Some copy"
  then show "java_copies state node other_path = Some copy
             \<or> on_disk_state_order copy < on_disk_state_order (java_persisted_state state node)
             \<or> ahead_any
                   initial_configuration
                   (java_messages state)
                   (java_persisted_state state node)
                   copy"
    by (cases "other_path = path") (auto intro: ahead_any_same[where later = "on_disk_term (java_persisted_state state node)"])
qed

lemma copies_ok_write_one:
  assumes ok: "copies_ok initial_configuration state" and started: "java_started state node"
  assumes target: "ahead_ok
                       initial_configuration
                       (java_messages state)
                       (java_persisted_state state node)
                       target"
  shows "copies_ok initial_configuration
           (java_with_copies state node ((java_copies state node)(path := Some target)))"
proof (rule copies_ok_set_copies[OF ok started])
  fix other_path copy
  assume "((java_copies state node)(path := Some target)) other_path = Some copy"
  then show "java_copies state node other_path = Some copy
             \<or> on_disk_state_order copy < on_disk_state_order (java_persisted_state state node)
             \<or> ahead_any
                   initial_configuration
                   (java_messages state)
                   (java_persisted_state state node)
                   copy"
    using target ahead_ok_ahead_any by (cases "other_path = path") auto
qed

text \<open>
  \<^bold>\<open>Replacing the stored persisted state.\<close> The step \<open>java_with_stored\<close> (see \<open>Node_State\<close>) replaces the stored persisted state of a node that reads it (\<open>stored_node\<close>: it is
  starting up, or running as a coordinating-only node) and changes nothing that is not the persisted state of that node or the in-memory state of a node that is starting up. If the new
  state is a legitimate step ahead of the old one (\<open>ahead_ok\<close>), every copy stays legitimate (\<open>ahead_trans\<close>). The in-memory state of a node does not change (a node that is starting up
  has the fixed in-memory state \<open>starting_memory\<close>, which remembers no startup state), so what a start remembers stays published.
\<close>

lemma copies_ok_with_stored:
  assumes ok: "copies_ok initial_configuration state"
  assumes unique: "wire_unique (java_messages state)"
  assumes nonempty: "initial_configuration \<noteq> {}" and nonstale: "initial_configuration \<noteq> stale_config"
  assumes started: "java_started state node" and stored: "stored_node state node"
  assumes held: "claim_pair
                     (java_messages state)
                     (on_disk_position (java_persisted_state state node))
                     (on_disk_value (java_persisted_state state node))"
  assumes ahead: "ahead_ok
                      initial_configuration
                      (java_messages state)
                      (java_persisted_state state node)
                      new_persisted_state"
  shows "copies_ok initial_configuration (java_with_stored state node new_persisted_state)"
proof -
  have step: "persisted_state_step
                  initial_configuration
                  (java_messages state)
                  (java_persisted_state state node)
                  new_persisted_state"
    using ahead unfolding persisted_state_step_def by blast
  have wf_old: "on_disk_state_wf (java_persisted_state state node)" using ok started unfolding copies_ok_def by blast
  have wf_new: "on_disk_state_wf new_persisted_state" by (rule on_disk_state_wf_persisted_state_step[OF wf_old step])
  have old_nodes: "\<And>n. java_started state n \<Longrightarrow> on_disk_state_wf (java_persisted_state state n)
                                              \<and> (\<forall>startup_term startup_position.
                                                    startup_persisted (java_memory state n) = Some (startup_term, startup_position) \<longrightarrow>
                                                    published_position (java_messages state) startup_position)"
    and old_copies: "\<And>n p c. java_copies state n p = Some c \<Longrightarrow>
      on_disk_state_order c < on_disk_state_order (java_persisted_state state n)
      \<or> ahead_any initial_configuration (java_messages state) (java_persisted_state state n) c"
    using ok unfolding copies_ok_def by blast+
  show ?thesis unfolding copies_ok_def
  proof (intro conjI allI impI)
    fix other
    assume other_started: "java_started (java_with_stored state node new_persisted_state) other"
    show "on_disk_state_wf (java_persisted_state (java_with_stored state node new_persisted_state) other)"
    proof (cases "other = node")
      case True
      then show ?thesis using stored wf_new by (simp add: java_with_stored_persisted_state)
    next
      case False
      then show ?thesis using old_nodes other_started by simp
    qed
  next
    fix other startup_term startup_position
    assume other_started: "java_started (java_with_stored state node new_persisted_state) other"
      and some: "startup_persisted (java_memory (java_with_stored state node new_persisted_state) other) = Some (startup_term, startup_position)"
    show "published_position (java_messages (java_with_stored state node new_persisted_state)) startup_position"
    proof (cases "other = node")
      case False
      then show ?thesis using old_nodes other_started some by simp
    next
      case True
      then show ?thesis using old_nodes[OF started] some by simp
    qed
  next
    fix other path copy
    assume copy: "java_copies (java_with_stored state node new_persisted_state) other path = Some copy"
    show "on_disk_state_order copy < on_disk_state_order (java_persisted_state (java_with_stored
                                                                                    state
                                                                                    node
                                                                                    new_persisted_state) other)
          \<or> ahead_any
                initial_configuration
                (java_messages (java_with_stored state node new_persisted_state))
                (java_persisted_state (java_with_stored state node new_persisted_state) other)
                copy"
    proof (cases "other = node")
      case False
      then show ?thesis using old_copies copy by simp
    next
      case True
      from copy True have old: "java_copies state node path = Some copy" by simp
      from ahead_trans[OF unique nonempty nonstale held wf_old step old_copies[OF old]]
      show ?thesis using True stored by (simp add: java_with_stored_persisted_state)
    qed
  qed
qed

lemma recorded_ok_with_stored:
  assumes ok: "recorded_ok state" and stored: "stored_node state node"
  assumes holds: "recorded_holds
                      (java_copies state node)
                      (java_recorded state node)
                      new_persisted_state"
  assumes above: "\<not> on_disk_state_order new_persisted_state < on_disk_state_order no_on_disk_state"
  shows "recorded_ok (java_with_stored state node new_persisted_state)"
  unfolding recorded_ok_def
proof (intro allI impI)
  fix other
  assume other_started: "java_started (java_with_stored state node new_persisted_state) other"
  then have started_before: "java_started state other" by simp
  from ok started_before have old: "java_active state other \<noteq> {}"
    "recorded_holds
         (java_copies state other)
         (java_recorded state other)
         (java_persisted_state state other)"
    "\<not> on_disk_state_order (java_persisted_state state other) < on_disk_state_order no_on_disk_state"
    "\<And>path copy. java_copies state other path = Some copy \<Longrightarrow> \<not> on_disk_state_order copy < on_disk_state_order no_on_disk_state"
    unfolding recorded_ok_def by blast+
  show "java_active (java_with_stored state node new_persisted_state) other \<noteq> {}
        \<and> recorded_holds
              (java_copies (java_with_stored state node new_persisted_state) other)
              (java_recorded (java_with_stored state node new_persisted_state) other)
              (java_persisted_state (java_with_stored state node new_persisted_state) other)
        \<and> \<not> on_disk_state_order (java_persisted_state (java_with_stored
                                                           state
                                                           node
                                                           new_persisted_state) other)
            < on_disk_state_order no_on_disk_state
        \<and> (\<forall>path copy. java_copies (java_with_stored state node new_persisted_state) other path = Some copy \<longrightarrow>
             \<not> on_disk_state_order copy < on_disk_state_order no_on_disk_state)"
  proof (cases "other = node")
    case True
    then show ?thesis using old holds above stored by (simp add: java_with_stored_persisted_state)
  next
    case False
    then show ?thesis using old by simp
  qed
qed

lemma unstarted_copies: "\<not> java_started state node \<Longrightarrow> java_copies state node path = None"
  by (cases "java_node state node") (simp_all add: java_copies_def java_started_def)

text \<open>
  The paths of a node hold finitely many different copies in every reachable state (\<open>copies_finite\<close>, see
  \<open>Data_Paths\<close>), because every call that changes them is one of the steps of \<open>Node_State\<close>. This holds of every
  call, whether or not it respects the caller contract.
\<close>

lemma copies_finite_with_persisted_state[simp]:
  "copies_finite (java_with_persisted_state state node persisted_state) = copies_finite state"
  by (simp add: copies_finite_def)

lemma copies_finite_with_guarantee[simp]:
  "copies_finite (java_with_guarantee state node) = copies_finite state"
  by (simp add: copies_finite_def)

lemma copies_finite_initial: "copies_finite java_initial"
  by (simp add: copies_finite_def java_initial_def java_copies_def)

lemma copies_finite_put:
  "copies_finite state \<Longrightarrow> copies_finite (java_put state node condition memory new_messages)"
  by (simp add: java_put_def copies_finite_set copies_finite_messages)

lemma copies_finite_persist:
  "copies_finite state \<Longrightarrow> copies_finite (java_persist state node condition memory persisted_state)"
  by (simp add: java_persist_def copies_finite_set)

theorem copies_finite_call:
  assumes "copies_finite state"
  shows "copies_finite (java_call state action)"
  using assms
proof (induction action)
  case (Java_Writer_prepareCommit inner)
  then show ?case
    by (simp add: Let_def copies_finite_with_write split: if_splits)
next
  case (Java_Writer_completeCommit inner path)
  have call: "copies_finite (java_call state inner)"
    using Java_Writer_completeCommit by blast
  have inner: "copies_finite (java_complete state inner)"
  proof (cases "is_start inner")
    case False
    then show ?thesis using call by (simp add: java_complete_nonstart)
  next
    case True
    then obtain start_node new_role paths read_state where "inner = Java_GatewayMetaState_start
                                                                        start_node
                                                                        new_role
                                                                        paths
                                                                        read_state"
      by (cases inner) simp_all
    then show ?thesis
      using Java_Writer_completeCommit.prems copies_finite_start by (simp add: java_complete_start)
  qed
  have returned: "\<And>node target. copies_finite
      (java_with_copies
           (java_with_write
                (java_with_persisted_state (java_complete state inner) node target)
                node
                None
                {}
                False)
           node
           ((java_copies (java_complete state inner) node)(path := Some target)))"
    by (rule copies_finite_update_path[OF copies_finite_with_write[OF iffD2[OF copies_finite_with_persisted_state inner]] inner])
  have waiting: "\<And>node target remaining. copies_finite
      (java_with_write
           (java_with_copies state node ((java_copies state node)(path := Some target)))
           node
           (Some (inner, target))
           remaining
           False)"
    by (rule copies_finite_with_write[OF copies_finite_update_path[OF Java_Writer_completeCommit.prems Java_Writer_completeCommit.prems]])
  show ?case
    using Java_Writer_completeCommit.prems returned waiting
    by (auto simp: Let_def split: if_splits)
next
  case (Java_Writer_completeCommit_fails inner)
  then show ?case
    by (simp add: Let_def copies_finite_with_write split: if_splits)
next
  case (Java_Decommission node)
  then show ?case by (simp add: copies_finite_decommission)
qed (auto simp: Let_def copies_finite_put copies_finite_persist copies_finite_start
         split: option.splits prod.splits if_splits)

text \<open>
  \<^bold>\<open>The recorded paths.\<close> \<open>recorded_ok\<close> (see \<open>Data_Paths\<close>) is about the structure of the nodes only: what their paths hold, their recorded
  and active paths, and the on-disk states that they persisted. It does not mention the messages or the abstract state. The steps
  that change them are the steps of a write, a start, and the decommission of a node. Every other call is made of
  \<open>java_put\<close> and \<open>java_persist\<close>, which replace the in-memory state of a running node and what it persisted, and change
  nothing else of the node (\<open>plain_shape\<close>). Such a call keeps \<open>recorded_ok\<close> if it does not change the persisted state that the node
  persisted, which the caller contract says of a call that writes (a call that changes the persisted state is made in the steps of
  a write), and which is true of the other calls because they do not change what \<open>persisted_state_of\<close> says.
\<close>

lemma recorded_ok_with_write[simp]:
  "recorded_ok (java_with_write state node pending remaining failed) = recorded_ok state"
  unfolding recorded_ok_def by simp

lemma java_node_fields:
  assumes "java_node first node = java_node second node"
  shows "java_active first node = java_active second node"
    "java_copies first node = java_copies second node"
    "java_recorded first node = java_recorded second node"
    "java_persisted_state first node = java_persisted_state second node"
    "java_started first node = java_started second node"
  using assms by (simp_all add: java_active_def java_copies_def java_recorded_def java_persisted_state_def java_started_def)

lemma recorded_ok_initial: "recorded_ok java_initial"
  by (simp add: recorded_ok_def java_initial_def java_started_def)

definition plain_shape :: "java_state \<Rightarrow> java_state \<Rightarrow> node \<Rightarrow> bool" where
  "plain_shape state next_state node \<longleftrightarrow>
    next_state = state
    \<or> (java_running state node
       \<and> (\<exists>persisted_state memory messages. next_state = (java_set state node persisted_state memory)\<lparr>java_messages := messages\<rparr>))"

lemma plain_shape_put: "plain_shape state (java_put state node cond memory messages) node"
proof (cases "java_running state node \<and> cond")
  case True
  then have "java_put state node cond memory messages
             = (java_set
                    state
                    node
                    (if node_role memory = Master_Eligible then persisted_state_of memory else java_persisted_state state node)
                    memory)
                 \<lparr>java_messages := java_messages state \<union> messages\<rparr>"
    by (simp add: java_put_def)
  then show ?thesis unfolding plain_shape_def using True by blast
next
  case False
  then have "java_put state node cond memory messages = state" by (auto simp: java_put_def)
  then show ?thesis unfolding plain_shape_def by simp
qed

lemma plain_shape_persist: "plain_shape
                                state
                                (java_persist state node cond memory persisted_state)
                                node"
proof (cases "java_running state node \<and> cond")
  case True
  then have "java_persist state node cond memory persisted_state = (java_set
                                                                        state
                                                                        node
                                                                        persisted_state
                                                                        memory)\<lparr>java_messages := java_messages state\<rparr>"
    by (simp add: java_persist_def)
  then show ?thesis unfolding plain_shape_def using True by blast
next
  case False
  then have "java_persist state node cond memory persisted_state = state" by (auto simp: java_persist_def)
  then show ?thesis unfolding plain_shape_def by simp
qed

lemma plain_shape_call:
  assumes "\<not> write_step action" "\<not> is_start action" "\<And>node. action \<noteq> Java_Decommission node"
  shows "plain_shape state (java_call state action) (action_node action)"
proof (cases action)
  case (Java_Decommission node)
  then show ?thesis using assms(3)[of node] by simp
qed (use assms in \<open>simp_all add: Let_def plain_shape_put plain_shape_persist split: if_splits option.splits prod.splits\<close>)

lemma recorded_ok_plain:
  assumes ok: "recorded_ok state"
  assumes shape: "plain_shape state next_state node"
  assumes persisted_state: "java_persisted_state next_state node = java_persisted_state state node"
  shows "recorded_ok next_state"
proof -
  from shape show ?thesis
  proof (unfold plain_shape_def, elim disjE conjE exE)
    assume "next_state = state"
    then show ?thesis using ok by simp
  next
    fix new_persisted_state new_memory new_messages
    assume running: "java_running state node"
      and next_eq: "next_state = (java_set state node new_persisted_state new_memory)\<lparr>java_messages := new_messages\<rparr>"
    have node_persisted_state: "java_persisted_state next_state node = java_persisted_state state node" by (rule persisted_state)
    show ?thesis
    proof (rule recorded_ok_same[OF ok])
      fix other
      assume "java_started next_state other"
      then show "java_started state other" using running next_eq by (cases "other = node") simp_all
    next
      fix other
      assume "java_started next_state other"
      then show "java_active next_state other = java_active state other
                 \<and> java_copies next_state other = java_copies state other
                 \<and> java_recorded next_state other = java_recorded state other
                 \<and> java_persisted_state next_state other = java_persisted_state state other"
        using next_eq node_persisted_state by (cases "other = node") simp_all
    qed
  qed
qed

text \<open>
  A start that writes nothing: a node that is coordinating-only, or that has never started. A node that has never started has
  nothing on any path and records nothing, and the start leaves it so, or records the paths that it is given, which hold
  nothing, with the persisted state that it has, which is the empty on-disk state.
\<close>

lemma recorded_ok_start:
  assumes ok: "recorded_ok state"
  assumes paths: "paths \<noteq> {}"
  assumes unstarted_read: "\<not> java_started state node \<Longrightarrow> read_state = no_on_disk_state"
  assumes role: "new_role = Coordinating_Only \<or> \<not> java_started state node"
  assumes persisted: "node_role memory \<noteq> Coordinating_Only \<Longrightarrow> running_persisted_state memory unstarted_persisted_state
                      = (if new_role = Coordinating_Only then java_persisted_state state node else read_state)"
  shows "recorded_ok (java_start
                          state
                          node
                          (if new_role = Coordinating_Only then java_persisted_state state node else read_state)
                          memory
                          paths
                          (if new_role = Coordinating_Only then java_recorded state node else paths))"
proof (rule recorded_ok_def[THEN iffD2], intro allI impI)
  fix other
  assume started: "java_started (java_start
                                     state
                                     node
                                     (if new_role = Coordinating_Only then java_persisted_state state node else read_state)
                                     memory
                                     paths
                                     (if new_role = Coordinating_Only then java_recorded state node else paths)) other"
  show "java_active (java_start
                         state
                         node
                         (if new_role = Coordinating_Only then java_persisted_state state node else read_state)
                         memory
                         paths
                         (if new_role = Coordinating_Only then java_recorded state node else paths)) other \<noteq> {}
        \<and> recorded_holds
              (java_copies (java_start
                                state
                                node
                                (if new_role = Coordinating_Only then java_persisted_state state node else read_state)
                                memory
                                paths
                                (if new_role = Coordinating_Only then java_recorded state node else paths)) other)
              (java_recorded (java_start
                                  state
                                  node
                                  (if new_role = Coordinating_Only then java_persisted_state state node else read_state)
                                  memory
                                  paths
                                  (if new_role = Coordinating_Only then java_recorded state node else paths)) other)
              (java_persisted_state (java_start
                                         state
                                         node
                                         (if new_role = Coordinating_Only then java_persisted_state state node else read_state)
                                         memory
                                         paths
                                         (if new_role = Coordinating_Only then java_recorded state node else paths)) other)
        \<and> \<not> on_disk_state_order (java_persisted_state (java_start
                                                           state
                                                           node
                                                           (if new_role = Coordinating_Only then java_persisted_state state node else read_state)
                                                           memory
                                                           paths
                                                           (if new_role = Coordinating_Only then java_recorded state node else paths)) other)
             < on_disk_state_order no_on_disk_state
        \<and> (\<forall>path copy. java_copies
                           (java_start
                                state
                                node
                                (if new_role = Coordinating_Only then java_persisted_state state node else read_state)
                                memory
                                paths
                                (if new_role = Coordinating_Only then java_recorded state node else paths))
                           other
                           path
                       =
                        Some copy \<longrightarrow>
              \<not> on_disk_state_order copy < on_disk_state_order no_on_disk_state)"
  proof (cases "other = node")
    case other: False
    with started have "java_started state other" by simp
    with ok other show ?thesis unfolding recorded_ok_def by simp
  next
    case True
    show ?thesis
    proof (cases "java_started state node")
      case started_before: True
      with role have coordinating: "new_role = Coordinating_Only" by simp
      from ok started_before show ?thesis
        unfolding recorded_ok_def using True coordinating paths persisted by simp
    next
      case unstarted: False
      then have copies: "java_copies state node = (\<lambda>_. None)"
        by (cases "java_node state node") (simp_all add: java_copies_def java_started_def)
      have recorded_none: "java_recorded state node = {}"
        using unstarted by (cases "java_node state node") (simp_all add: java_recorded_def java_started_def)
      have persisted_state_none: "java_persisted_state state node = no_on_disk_state"
        using unstarted
        by (cases "java_node state node") (simp_all add: java_persisted_state_def java_started_def unstarted_persisted_state_eq)
      have read_empty: "read_state = no_on_disk_state" by (rule unstarted_read[OF unstarted])
      show ?thesis
        using True paths copies recorded_none persisted_state_none read_empty persisted
        by (cases "new_role = Coordinating_Only") (simp_all add: recorded_holds_def)
    qed
  qed
qed

lemma recorded_ok_to_starting_keep:
  assumes ok: "recorded_ok state" and started: "java_started state node"
  shows "recorded_ok (java_to_starting_keep state node action remaining)"
proof (rule recorded_ok_same[OF ok])
  fix other
  assume "java_started (java_to_starting_keep state node action remaining) other"
  then show "java_started state other"
    using started by (cases "other = node") simp_all
next
  fix other
  assume "java_started (java_to_starting_keep state node action remaining) other"
  then show "java_active (java_to_starting_keep state node action remaining) other = java_active state other
             \<and> java_copies (java_to_starting_keep state node action remaining) other = java_copies state other
             \<and> java_recorded (java_to_starting_keep state node action remaining) other = java_recorded state other
             \<and> java_persisted_state (java_to_starting_keep state node action remaining) other = java_persisted_state state other"
    using java_to_starting_keep_same[OF started, of action remaining] by (cases "other = node") simp_all
qed

lemma recorded_ok_decommission:
  assumes ok: "recorded_ok state"
  shows "recorded_ok (state\<lparr>java_node := (java_node state)(node := Decommissioned)\<rparr>)"
proof (rule recorded_ok_same[OF ok])
  fix other
  assume "java_started (state\<lparr>java_node := (java_node state)(node := Decommissioned)\<rparr>) other"
  then show "java_started state other" by (cases "other = node") (simp_all add: java_started_def)
next
  fix other
  assume "java_started (state\<lparr>java_node := (java_node state)(node := Decommissioned)\<rparr>) other"
  then have "other \<noteq> node" by (auto simp: java_started_def)
  then show "java_active (state\<lparr>java_node := (java_node state)(node := Decommissioned)\<rparr>) other = java_active state other
             \<and> java_copies (state\<lparr>java_node := (java_node state)(node := Decommissioned)\<rparr>) other = java_copies state other
             \<and> java_recorded (state\<lparr>java_node := (java_node state)(node := Decommissioned)\<rparr>) other = java_recorded state other
             \<and> java_persisted_state (state\<lparr>java_node := (java_node state)(node := Decommissioned)\<rparr>) other = java_persisted_state state other"
    by (simp add: java_active_def java_copies_def java_recorded_def java_persisted_state_def)
qed

text \<open>
  \<^bold>\<open>The paths that a node has not written.\<close> \<open>java_unwritten state node\<close> is the set of active paths that still hold the
  persisted state exactly: all the active paths while no write is pending, and the paths that the pending write has still to reach
  (\<open>java_remaining\<close>) while one is. \<open>derived_at state node\<close> is the invariant for a node that is running with a role that is
  not coordinating-only: its recorded paths are its active paths (a start that writes records the paths that it is given, which
  it makes active, and the last step of every write records the active paths), some active path has not been written, and
  every such path holds exactly the persisted state (or nothing, if the persisted state is the empty on-disk state). The paths that have
  been written hold the target of the write (\<open>writer_progress_ok\<close>), which is not below the persisted state (\<open>recorded_ok\<close>).
\<close>

definition java_unwritten :: "java_state \<Rightarrow> node \<Rightarrow> data_path set" where
  "java_unwritten state node =
    (if java_pending state node = None then java_active state node else java_remaining state node)"

definition derived_at :: "java_state \<Rightarrow> node \<Rightarrow> bool" where
  "derived_at state node \<longleftrightarrow>
    (java_running state node \<and> node_role (java_memory state node) \<noteq> Coordinating_Only \<longrightarrow>
       java_recorded state node = java_active state node
       \<and> java_unwritten state node \<noteq> {}
       \<and> java_unwritten state node \<subseteq> java_active state node
       \<and> (\<forall>path\<in>java_unwritten state node. path_on_disk_state (java_copies state node) path = java_persisted_state state node))"

definition derived_ok :: "java_state \<Rightarrow> bool" where
  "derived_ok state \<longleftrightarrow> (\<forall>node. derived_at state node)"

lemma derived_ok_initial: "derived_ok java_initial"
  by (simp add: derived_ok_def derived_at_def java_running_def java_initial_def)

lemma derived_at_cong:
  assumes "java_node first node = java_node second node"
  shows "derived_at first node = derived_at second node"
  by (simp add: derived_at_def java_unwritten_def java_running_def java_memory_def java_recorded_def java_active_def
        java_pending_def java_remaining_def java_copies_def java_persisted_state_def assms)

lemma derived_ok_update:
  assumes ok: "derived_ok state"
  assumes others: "\<And>other. other \<noteq> node \<Longrightarrow> java_node next_state other = java_node state other"
  assumes node: "derived_at next_state node"
  shows "derived_ok next_state"
  unfolding derived_ok_def
proof
  fix other
  show "derived_at next_state other"
  proof (cases "other = node")
    case True
    then show ?thesis using node by simp
  next
    case False
    then show ?thesis using derived_at_cong[OF others[OF False]] ok unfolding derived_ok_def by blast
  qed
qed

text \<open>
  Raising the stored persisted state of a node that reads it (\<open>java_with_guarantee\<close>) keeps the invariant: the invariant says something about a node that is running
  with a role that is not coordinating-only, and such a node does not read it.
\<close>

lemma derived_ok_with_guarantee:
  assumes "derived_ok state"
  shows "derived_ok (java_with_guarantee state node)"
proof (cases "stored_node state node")
  case False
  then show ?thesis using assms by (simp add: java_with_guarantee_noop)
next
  case stored: True
  show ?thesis unfolding derived_ok_def
  proof
    fix other
    show "derived_at (java_with_guarantee state node) other"
    proof (cases "other = node")
      case False
      then show ?thesis using assms derived_at_cong[of "java_with_guarantee state node" other state] unfolding derived_ok_def by simp
    next
      case same: True
      show ?thesis
      proof (cases "java_running state node")
        case running: True
        have "node_role (java_memory state node) = Coordinating_Only" by (rule stored_node_running[OF running stored])
        then show ?thesis using same running unfolding derived_at_def by simp
      next
        case not_running: False
        then show ?thesis using same unfolding derived_at_def by simp
      qed
    qed
  qed
qed

text \<open>
  A call that does not change the paths, the active paths, the recorded paths, the write or the persisted state of a node,
  and not its role, keeps the invariant. The calls of a node that do not write are of this kind (\<open>plain_shape\<close>).
\<close>

lemma derived_ok_plain:
  assumes ok: "derived_ok state"
  assumes shape: "plain_shape state next_state node"
  assumes persisted_state: "java_persisted_state next_state node = java_persisted_state state node"
  assumes role: "node_role (java_memory next_state node) = node_role (java_memory state node)"
  shows "derived_ok next_state"
  using shape
proof (unfold plain_shape_def, elim disjE conjE exE)
  assume "next_state = state"
  then show ?thesis using ok by simp
next
  fix new_persisted_state new_memory new_messages
  assume running: "java_running state node"
    and next_eq: "next_state = (java_set state node new_persisted_state new_memory)\<lparr>java_messages := new_messages\<rparr>"
  show ?thesis
  proof (rule derived_ok_update[OF ok, of node])
    fix other
    assume "other \<noteq> node"
    then show "java_node next_state other = java_node state other" using next_eq by simp
  next
    have old: "derived_at state node" using ok unfolding derived_ok_def by blast
    have next_running: "java_running next_state node" by (simp add: next_eq java_running_def java_set_def)
    show "derived_at next_state node"
    proof (cases "node_role (java_memory state node) = Coordinating_Only")
      case True
      then show ?thesis using role by (simp add: derived_at_def)
    next
      case False
      then have facts: "java_recorded state node = java_active state node
                        \<and> java_unwritten state node \<noteq> {}
                        \<and> java_unwritten state node \<subseteq> java_active state node
                        \<and> (\<forall>path\<in>java_unwritten state node.
                             path_on_disk_state (java_copies state node) path = java_persisted_state state node)"
        using old running unfolding derived_at_def by blast
      have unwritten: "java_unwritten next_state node = java_unwritten state node"
        by (simp add: next_eq java_unwritten_def)
      have fields: "java_recorded next_state node = java_recorded state node"
        "java_active next_state node = java_active state node"
        "java_copies next_state node = java_copies state node"
        by (simp_all add: next_eq)
      show ?thesis
        using facts role persisted_state next_running False unfolding derived_at_def
        by (simp add: unwritten fields)
    qed
  qed
qed


text \<open>
  A call that does not write leaves the role of the node that it changes as it was.
\<close>

lemma plain_call_role:
  assumes "\<not> write_step action" "\<not> is_start action" "\<And>node. action \<noteq> Java_Decommission node"
  shows "node_role (java_memory (java_call state action) (action_node action))
         = node_role (java_memory state (action_node action))"
proof (cases action)
  case (Java_Decommission node)
  then show ?thesis using assms(3)[of node] by simp
qed (use assms in \<open>simp_all add: Let_def java_put_def java_persist_def split: if_splits option.splits prod.splits\<close>)

text \<open>
  A start that writes nothing: a node that is coordinating-only (whose memory then has that role, so the invariant says
  nothing about it), or one that has never started, which records the paths that it is given, holds nothing on them, and
  persists the empty on-disk state.
\<close>

lemma derived_ok_java_start:
  assumes ok: "derived_ok state"
  assumes role: "node_role memory \<noteq> Coordinating_Only \<Longrightarrow>
                   recorded = paths
                   \<and> paths \<noteq> {}
                   \<and> \<not> java_started state node
                   \<and> persisted_state = no_on_disk_state"
  assumes persisted: "node_role memory \<noteq> Coordinating_Only \<Longrightarrow> running_persisted_state memory unstarted_persisted_state = persisted_state"
  shows "derived_ok (java_start state node persisted_state memory paths recorded)"
proof (rule derived_ok_update[OF ok, of node])
  fix other
  assume "other \<noteq> node"
  then show "java_node (java_start state node persisted_state memory paths recorded) other = java_node state other" by simp
next
  show "derived_at (java_start state node persisted_state memory paths recorded) node"
  proof (cases "node_role memory = Coordinating_Only")
    case True
    then show ?thesis by (simp add: derived_at_def)
  next
    case False
    from role[OF False] have facts: "recorded = paths" "paths \<noteq> {}" "\<not> java_started state node" "persisted_state = no_on_disk_state"
      by simp_all
    have copies: "java_copies state node = (\<lambda>_. None)"
      using facts(3) by (cases "java_node state node") (simp_all add: java_copies_def java_started_def)
    show ?thesis
      using facts copies False persisted
      by (simp add: derived_at_def java_unwritten_def path_on_disk_state_def)
  qed
qed

text \<open>
  The first step of a write that is not a start: the paths of the write are the active paths, and a node that has no write
  pending holds the persisted state on all of them.
\<close>

lemma derived_ok_prepare_write:
  assumes ok: "derived_ok state"
  assumes started: "java_started state node"
  assumes none: "java_pending state node = None"
  shows "derived_ok (java_with_write
                         state
                         node
                         (Some (action, target))
                         (java_active state node)
                         False)"
proof (rule derived_ok_update[OF ok, of node])
  fix other
  assume "other \<noteq> node"
  then show "java_node (java_with_write
                            state
                            node
                            (Some (action, target))
                            (java_active state node)
                            False) other
             =
              java_node state other"
    by (simp add: java_node_with_write)
next
  have old: "derived_at state node" using ok unfolding derived_ok_def by blast
  show "derived_at (java_with_write
                        state
                        node
                        (Some (action, target))
                        (java_active state node)
                        False) node"
    using old none started by (simp add: derived_at_def java_unwritten_def)
qed

lemma derived_ok_to_starting_keep:
  assumes ok: "derived_ok state" and started: "java_started state node"
  shows "derived_ok (java_to_starting_keep state node action remaining)"
proof (rule derived_ok_update[OF ok, of node])
  fix other
  assume "other \<noteq> node"
  then show "java_node (java_to_starting_keep state node action remaining) other = java_node state other"
    by (simp add: java_node_to_starting_keep)
next
  show "derived_at (java_to_starting_keep state node action remaining) node"
    using java_to_starting_keep_same[OF started, of action remaining] by (simp add: derived_at_def java_running_def)
qed

lemma derived_ok_to_starting:
  assumes ok: "derived_ok state" and started: "java_started state node"
  shows "derived_ok (java_to_starting state node action remaining)"
  unfolding java_to_starting_eq by (rule derived_ok_with_guarantee[OF derived_ok_to_starting_keep[OF ok started]])

text \<open>
  A step of a write that is not the last: it writes the target to one of the remaining paths and removes it. Every path that
  is still remaining holds what it held.
\<close>

lemma derived_ok_write_more:
  assumes ok: "derived_ok state"
  assumes pending: "java_pending state node = Some action"
  assumes path: "path \<in> java_remaining state node"
  assumes more: "java_remaining state node \<noteq> {path}"
  shows "derived_ok (java_with_write
                         (java_with_copies
                              state
                              node
                              ((java_copies state node)(path := Some target)))
                         node
                         (Some (action, target))
                         (java_remaining state node - {path})
                         False)"
proof (rule derived_ok_update[OF ok, of node])
  fix other
  assume "other \<noteq> node"
  then show "java_node (java_with_write
                            (java_with_copies
                                 state
                                 node
                                 ((java_copies state node)(path := Some target)))
                            node
                            (Some (action, target))
                            (java_remaining state node - {path})
                            False) other
             =
              java_node state other"
    by (simp add: java_node_with_write java_node_with_copies)
next
  have started: "java_started state node" by (rule java_pending_started) (simp add: pending)
  have old: "derived_at state node" using ok unfolding derived_ok_def by blast
  show "derived_at (java_with_write
                        (java_with_copies state node ((java_copies state node)(path := Some target)))
                        node
                        (Some (action, target))
                        (java_remaining state node - {path})
                        False) node"
  proof (cases "java_running state node \<and> node_role (java_memory state node) \<noteq> Coordinating_Only")
    case False
    then show ?thesis by (auto simp: derived_at_def)
  next
    case True
    then have facts: "java_recorded state node = java_active state node"
      "java_remaining state node \<noteq> {}" "java_remaining state node \<subseteq> java_active state node"
      "\<forall>other\<in>java_remaining state node. path_on_disk_state (java_copies state node) other = java_persisted_state state node"
      using old pending unfolding derived_at_def java_unwritten_def by simp_all
    have rest: "java_remaining state node - {path} \<noteq> {}" using path more by blast
    have holds: "\<forall>other\<in>java_remaining state node - {path}.
                   path_on_disk_state ((java_copies state node)(path := Some target)) other = java_persisted_state state node"
      using facts(4) by (auto simp: path_on_disk_state_def)
    show ?thesis
      using True facts(1,3) rest holds started
      by (auto simp: derived_at_def java_unwritten_def)
  qed
qed

text \<open>
  The last step of a write. The call has returned (\<open>completed\<close>), the node has no write pending, and every path of the write holds
  the target, which the node persists, and which are the recorded paths.
\<close>

lemma derived_ok_write_last:
  assumes ok: "derived_ok state"
  assumes started: "java_started completed node"
  assumes others: "\<And>other. other \<noteq> node \<Longrightarrow> java_node completed other = java_node state other"
  assumes active: "written = java_active completed node" "written \<noteq> {}"
  assumes holds: "\<And>path. path \<in> written \<Longrightarrow> path_on_disk_state new_copies path = java_persisted_state completed node"
  shows "derived_ok (java_with_recorded
                         (java_with_copies
                              (java_with_write completed node None {} False)
                              node
                              new_copies)
                         node
                         written)"
proof (rule derived_ok_update[OF ok, of node])
  fix other
  assume "other \<noteq> node"
  then show "java_node (java_with_recorded
                            (java_with_copies
                                 (java_with_write completed node None {} False)
                                 node
                                 new_copies)
                            node
                            written) other
             =
              java_node state other"
    using others by (simp add: java_node_with_recorded java_node_with_copies java_node_with_write)
next
  show "derived_at (java_with_recorded
                        (java_with_copies
                             (java_with_write completed node None {} False)
                             node
                             new_copies)
                        node
                        written) node"
    using started active holds by (simp add: derived_at_def java_unwritten_def)
qed

lemma derived_ok_fails:
  assumes ok: "derived_ok state" and started: "java_started state node"
  shows "derived_ok (java_with_write
                         state
                         node
                         (java_writing state node)
                         (java_remaining state node)
                         failed)"
proof (rule derived_ok_update[OF ok, of node])
  fix other
  assume "other \<noteq> node"
  then show "java_node (java_with_write
                            state
                            node
                            (java_writing state node)
                            (java_remaining state node)
                            failed) other
             =
              java_node state other"
    by (simp add: java_node_with_write)
next
  have old: "derived_at state node" using ok unfolding derived_ok_def by blast
  show "derived_at (java_with_write
                        state
                        node
                        (java_writing state node)
                        (java_remaining state node)
                        failed) node"
  proof -
    have unwritten: "java_unwritten (java_with_write
                                         state
                                         node
                                         (java_writing state node)
                                         (java_remaining state node)
                                         failed) node
                     =
                      java_unwritten state node"
      using started by (simp add: java_unwritten_def java_pending_writing)
    show ?thesis using old started unfolding derived_at_def by (simp add: unwritten)
  qed
qed

lemma derived_ok_decommission:
  assumes ok: "derived_ok state"
  shows "derived_ok (state\<lparr>java_node := (java_node state)(node := Decommissioned)\<rparr>)"
proof (rule derived_ok_update[OF ok, of node])
  fix other
  assume "other \<noteq> node"
  then show "java_node (state\<lparr>java_node := (java_node state)(node := Decommissioned)\<rparr>) other = java_node state other"
    by simp
next
  show "derived_at (state\<lparr>java_node := (java_node state)(node := Decommissioned)\<rparr>) node"
    by (simp add: derived_at_def java_running_def)
qed


text \<open>
  \<^bold>\<open>The stale copies are claims (\<open>stale_copies_ok\<close>).\<close> The copies of the paths change only in the steps of a write (a path takes the target of
  the write). Every other call leaves them as they were (a decommissioned node has none), and sends more messages, which keep a claimed
  pair claimed (\<open>stale_copy_ok_mono\<close>). A step of a write takes the target, which is ahead of the persisted state and well-formed
  (\<open>write_target_complete\<close>); if it is stale it claims a pair, because the persisted state does (\<open>values_published\<close>) and
  \<open>ahead_any_stale_claim\<close>.
\<close>

lemma stale_copies_ok_sub:
  assumes ok: "stale_copies_ok state"
  assumes messages: "java_messages state \<subseteq> java_messages next_state"
  assumes copies: "\<And>node path copy. java_copies next_state node path = Some copy \<Longrightarrow>
                     java_copies state node path = Some copy
                     \<or> stale_copy_ok (java_messages next_state) copy"
  shows "stale_copies_ok next_state"
  unfolding stale_copies_ok_def
proof (intro allI impI)
  fix node path copy
  assume copy: "java_copies next_state node path = Some copy"
  from copies[OF copy] show "stale_copy_ok (java_messages next_state) copy"
  proof
    assume "java_copies state node path = Some copy"
    then show ?thesis using ok messages stale_copy_ok_mono unfolding stale_copies_ok_def by blast
  qed blast
qed

lemma java_set_copies: "java_copies (java_set state node persisted_state memory) other = java_copies state other"
  by (cases "other = node"; cases "java_node state node")
     (simp_all add: java_set_def java_copies_def)

lemma java_start_copies: "java_copies (java_start state node persisted_state memory paths recorded) other = java_copies state other"
  by (cases "other = node"; cases "java_node state node")
     (simp_all add: java_start_def java_copies_def)

lemma copies_decommissioned:
  "java_copies (state\<lparr>java_node := (java_node state)(node := Decommissioned)\<rparr>) other
   = (if other = node then (\<lambda>_. None) else java_copies state other)"
  by (simp add: java_copies_def)

lemma copies_call_frame:
  assumes "\<And>inner path. action \<noteq> Java_Writer_completeCommit inner path"
  assumes "java_copies (java_call state action) node path = Some copy"
  shows "java_copies state node path = Some copy"
  using assms
  by (cases action)
     (auto simp: Let_def java_put_def java_persist_def java_set_copies java_start_copies copies_decommissioned
           split: option.splits prod.splits if_splits)

text \<open>
  \<^bold>\<open>The completed persisted state of a data node.\<close> A node that is running with role \<open>Data_Only\<close> has, in its in-memory state, the persisted state that
  its worker has completed (\<open>completed_persisted_state\<close>, the in-memory term and state of the \<open>LucenePersistedState\<close> that the
  \<open>AsyncPersistedState\<close> wraps), and it is the persisted state of the node (\<open>java_persisted_state\<close> reads it). A node that is running with another
  role has no such state. A start gives the delegate the on-disk state that was read, which is what the node persists then, and the last step of a
  write of the worker sets it to the persisted state that the worker has written (a worker that is writing has not changed it yet).
  So the invariant says only that the field is \<open>Some\<close> for a running data node and \<open>None\<close> for any other running node.
\<close>

definition completed_at :: "java_state \<Rightarrow> node \<Rightarrow> bool" where
  "completed_at state node \<longleftrightarrow>
    (java_running state node \<longrightarrow>
       (if node_role (java_memory state node) = Data_Only
        then completed_persisted_state (java_memory state node) \<noteq> None
        else completed_persisted_state (java_memory state node) = None))"

definition completed_ok :: "java_state \<Rightarrow> bool" where
  "completed_ok state \<longleftrightarrow> (\<forall>node. completed_at state node)"

lemma completed_ok_initial: "completed_ok java_initial"
  by (simp add: completed_ok_def completed_at_def java_running_def java_initial_def)

lemma completed_at_cong:
  assumes "java_node first node = java_node second node"
  shows "completed_at first node = completed_at second node"
  by (simp add: completed_at_def java_running_def java_memory_def java_persisted_state_def assms)

lemma completed_at_with_guarantee[simp]:
  "completed_at (java_with_guarantee state node) other = completed_at state other"
  by (cases "java_running state other"; cases "other = node") (simp_all add: completed_at_def)

lemma completed_ok_with_guarantee[simp]:
  "completed_ok (java_with_guarantee state node) = completed_ok state"
  by (simp add: completed_ok_def)

lemma completed_ok_update:
  assumes ok: "completed_ok state"
  assumes others: "\<And>other. other \<noteq> node \<Longrightarrow> java_node next_state other = java_node state other"
  assumes node: "completed_at next_state node"
  shows "completed_ok next_state"
  unfolding completed_ok_def
proof
  fix other
  show "completed_at next_state other"
  proof (cases "other = node")
    case True
    then show ?thesis using node by simp
  next
    case False
    then show ?thesis using completed_at_cong[OF others[OF False]] ok unfolding completed_ok_def by blast
  qed
qed

lemma completed_basic:
  assumes ok: "completed_ok state" and running: "java_running state node"
  shows "if node_role (java_memory state node) = Data_Only
         then completed_persisted_state (java_memory state node) \<noteq> None
         else completed_persisted_state (java_memory state node) = None"
  using ok running unfolding completed_ok_def completed_at_def by blast

lemma completed_old:
  assumes ok: "completed_ok state" and running: "java_running state node"
  shows "completed_persisted_state (java_memory state node)
         = (if node_role (java_memory state node) = Data_Only then Some (java_persisted_state state node) else None)"
proof (cases "node_role (java_memory state node) = Data_Only")
  case True
  then obtain completed where "completed_persisted_state (java_memory state node) = Some completed"
    using completed_basic[OF ok running] by auto
  obtain paths memory where node: "java_node state node = Started paths memory" using running by (auto simp: java_running_def)
  show ?thesis using True node \<open>completed_persisted_state (java_memory state node) = Some completed\<close>
    by (simp add: java_persisted_state_def java_memory_def)
next
  case False
  then show ?thesis using completed_basic[OF ok running] by simp
qed

lemma completed_ok_with_write[simp]:
  "completed_ok (java_with_write state node pending remaining failed) = completed_ok state"
  by (simp add: completed_ok_def completed_at_def)

lemma completed_ok_with_copies[simp]:
  "completed_ok (java_with_copies state node copies) = completed_ok state"
  by (simp add: completed_ok_def completed_at_def)

lemma completed_ok_with_recorded[simp]:
  "completed_ok (java_with_recorded state node recorded) = completed_ok state"
  by (simp add: completed_ok_def completed_at_def)

lemma completed_ok_decommission:
  assumes ok: "completed_ok state"
  shows "completed_ok (state\<lparr>java_node := (java_node state)(node := Decommissioned)\<rparr>)"
proof (rule completed_ok_update[OF ok, of node])
  fix other
  assume "other \<noteq> node"
  then show "java_node (state\<lparr>java_node := (java_node state)(node := Decommissioned)\<rparr>) other = java_node state other"
    by simp
next
  show "completed_at (state\<lparr>java_node := (java_node state)(node := Decommissioned)\<rparr>) node"
    by (simp add: completed_at_def java_running_def)
qed

lemma completed_ok_to_starting_keep:
  assumes ok: "completed_ok state" and started: "java_started state node"
  shows "completed_ok (java_to_starting_keep state node action remaining)"
proof (rule completed_ok_update[OF ok, of node])
  fix other
  assume "other \<noteq> node"
  then show "java_node (java_to_starting_keep state node action remaining) other = java_node state other"
    by (simp add: java_node_to_starting_keep)
next
  show "completed_at (java_to_starting_keep state node action remaining) node"
    using java_to_starting_keep_same[OF started] by (simp add: completed_at_def)
qed

lemma completed_ok_to_starting:
  assumes ok: "completed_ok state" and started: "java_started state node"
  shows "completed_ok (java_to_starting state node action remaining)"
  using completed_ok_to_starting_keep[OF ok started] by (simp add: java_to_starting_eq)

lemma completed_ok_put:
  assumes ok: "completed_ok state"
  assumes role: "node_role mem = node_role (java_memory state node)"
  assumes same: "completed_persisted_state mem = completed_persisted_state (java_memory state node)"
  shows "completed_ok (java_put state node cond mem msgs)"
proof (cases "java_running state node \<and> cond")
  case False
  then have "java_put state node cond mem msgs = state" by (simp only: java_put_def if_not_P[OF False] if_False)
  then show ?thesis using ok by simp
next
  case True
  then have running: "java_running state node" by simp
  have old: "completed_persisted_state (java_memory state node)
             = (if node_role (java_memory state node) = Data_Only then Some (java_persisted_state state node) else None)"
    by (rule completed_old[OF ok running])
  show ?thesis
  proof (rule completed_ok_update[OF ok, of node])
    fix other
    assume "other \<noteq> node"
    then show "java_node (java_put state node cond mem msgs) other = java_node state other"
      using True by (simp add: java_put_def)
  next
    have eq: "java_put state node cond mem msgs
              = (java_set
                     state
                     node
                     (if node_role mem = Master_Eligible then persisted_state_of mem else java_persisted_state state node)
                     mem)\<lparr>java_messages := java_messages state \<union> msgs\<rparr>"
      using True by (simp add: java_put_def)
    show "completed_at (java_put state node cond mem msgs) node"
      unfolding eq completed_at_def
      by (intro impI) (cases "node_role mem = Master_Eligible"; simp_all add: old role same)
  qed
qed

lemma completed_ok_persist:
  assumes ok: "completed_ok state"
  assumes not_master: "java_running state node \<Longrightarrow> cond \<Longrightarrow> node_role mem \<noteq> Master_Eligible"
  assumes data: "java_running state node \<Longrightarrow> cond \<Longrightarrow> node_role mem = Data_Only \<Longrightarrow> completed_persisted_state mem = Some persisted_state"
  assumes other: "java_running state node \<Longrightarrow> cond \<Longrightarrow> node_role mem \<noteq> Data_Only \<Longrightarrow> completed_persisted_state mem = None"
  shows "completed_ok (java_persist state node cond mem persisted_state)"
proof (cases "java_running state node \<and> cond")
  case False
  then have "java_persist state node cond mem persisted_state = state" by (simp only: java_persist_def if_not_P[OF False] if_False)
  then show ?thesis using ok by simp
next
  case True
  show ?thesis
  proof (rule completed_ok_update[OF ok, of node])
    fix other
    assume "other \<noteq> node"
    then show "java_node (java_persist state node cond mem persisted_state) other = java_node state other"
      using True by (simp add: java_persist_def)
  next
    have running: "java_running state node" and cond: cond using True by simp_all
    have eq: "java_persist state node cond mem persisted_state = (java_set
                                                                      state
                                                                      node
                                                                      persisted_state
                                                                      mem)\<lparr>java_messages := java_messages state\<rparr>"
      using True by (simp add: java_persist_def)
    show "completed_at (java_persist state node cond mem persisted_state) node"
      unfolding eq completed_at_def
      using not_master[OF running cond] data[OF running cond] other[OF running cond]
      by (intro impI) (cases "node_role mem = Data_Only"; simp_all)
  qed
qed

lemma completed_ok_java_start:
  assumes ok: "completed_ok state"
  assumes data: "node_role memory = Data_Only \<Longrightarrow> completed_persisted_state memory = Some persisted_state"
  assumes other: "node_role memory \<noteq> Data_Only \<Longrightarrow> completed_persisted_state memory = None"
  shows "completed_ok (java_start state node persisted_state memory paths recorded)"
proof (rule completed_ok_update[OF ok, of node])
  fix other
  assume "other \<noteq> node"
  then show "java_node (java_start state node persisted_state memory paths recorded) other = java_node state other" by simp
next
  show "completed_at (java_start state node persisted_state memory paths recorded) node"
    using data other by (cases "node_role memory = Data_Only")
       (simp_all add: completed_at_def java_running_def java_start_def java_memory_def java_persisted_state_def)
qed

lemma completed_ok_start_call:
  assumes ok: "completed_ok state"
  shows "completed_ok (java_start
                           state
                           node
                           (if new_role = Coordinating_Only then java_persisted_state state node else read_state)
                           ((memory_of_persisted_state new_role read_state)\<lparr>ephemeral_id := eph\<rparr>)
                           paths
                           recorded)"
  by (rule completed_ok_java_start[OF ok]) (simp_all add: memory_of_persisted_state_def)

text \<open>
  A call that is not a step of a write, a start or a decommission keeps \<open>completed_ok\<close>: it replaces the in-memory state of a node by an updated copy
  that keeps the field, or, if it is a write of the worker, it sets the field and the persisted state that the node persists to the same on-disk state.
  This holds of every call, whether or not it respects the caller contract.
\<close>

lemma completed_ok_plain_call:
  assumes ok: "completed_ok state"
  assumes nonstep: "\<not> write_step action" "\<not> is_start action" "\<And>node. action \<noteq> Java_Decommission node"
  shows "completed_ok (java_call state action)"
proof (cases action)
  case (Java_CoordinationState_setInitialState node initial_position new_value initial_accepted initial_committed)
  show ?thesis unfolding Java_CoordinationState_setInitialState java_call.simps Let_def by (rule completed_ok_put[OF ok]) simp_all
next
  case (Java_CoordinationState_handleStartJoin voter candidate new_term)
  show ?thesis unfolding Java_CoordinationState_handleStartJoin java_call.simps Let_def by (rule completed_ok_put[OF ok]) simp_all
next
  case (Java_CoordinationState_handleJoin voter voter_role candidate join_term voter_position)
  show ?thesis unfolding Java_CoordinationState_handleJoin java_call.simps Let_def by (rule completed_ok_put[OF ok]) simp_all
next
  case (Java_CoordinationState_handleClientValue leader new_term version new_value new_config previous_config)
  show ?thesis unfolding Java_CoordinationState_handleClientValue java_call.simps Let_def by (rule completed_ok_put[OF ok]) simp_all
next
  case (Java_CoordinationState_handlePublishRequest node request new_value)
  show ?thesis unfolding Java_CoordinationState_handlePublishRequest java_call.simps Let_def by (rule completed_ok_put[OF ok]) simp_all
next
  case (Java_CoordinationState_handlePublishResponse voter voter_role leader position)
  show ?thesis unfolding Java_CoordinationState_handlePublishResponse java_call.simps Let_def by (rule completed_ok_put[OF ok]) simp_all
next
  case (Java_CoordinationState_handleCommit node leader position)
  show ?thesis
  proof (cases "startup_persisted (java_memory state node)")
    case None
    show ?thesis
      unfolding Java_CoordinationState_handleCommit java_call.simps Let_def None option.case
      by (rule completed_ok_put[OF ok]) simp_all
  next
    case (Some startup)
    obtain startup_term startup_position where startup_def: "startup = (startup_term, startup_position)" by (cases startup) simp
    show ?thesis
    proof (cases "node_role (java_memory state node) = Coordinating_Only")
      case coordinating: True
      show ?thesis
        unfolding Java_CoordinationState_handleCommit java_call.simps Let_def Some startup_def option.case prod.case if_P[OF coordinating]
        by (rule completed_ok_persist[OF ok]) (use completed_old[OF ok] coordinating in simp_all)
    next
      case False
      show ?thesis
        unfolding Java_CoordinationState_handleCommit java_call.simps Let_def Some startup_def option.case prod.case if_not_P[OF False]
        by (rule completed_ok_put[OF ok]) simp_all
    qed
  qed
next
  case (Java_GatewayMetaState_start node new_role paths read_state)
  then show ?thesis using nonstep by simp
next
  case (Java_Writer_prepareCommit inner)
  then show ?thesis using nonstep by simp
next
  case (Java_Writer_completeCommit inner path)
  then show ?thesis using nonstep by simp
next
  case (Java_Writer_completeCommit_fails inner)
  then show ?thesis using nonstep by simp
next
  case (Java_Decommission node)
  then show ?thesis using nonstep by simp
next
  case (Java_AsyncPersistedState_doRun_claim node)
  show ?thesis unfolding Java_AsyncPersistedState_doRun_claim java_call.simps Let_def by (rule completed_ok_put[OF ok]) simp_all
next
  case (Java_AsyncPersistedState_doRun_setCurrentTerm node)
  show ?thesis unfolding Java_AsyncPersistedState_doRun_setCurrentTerm java_call.simps Let_def by (rule completed_ok_persist[OF ok]) simp_all
next
  case (Java_AsyncPersistedState_doRun_setLastAcceptedState node)
  show ?thesis unfolding Java_AsyncPersistedState_doRun_setLastAcceptedState java_call.simps Let_def by (rule completed_ok_persist[OF ok]) simp_all
qed

lemma completed_ok_complete:
  assumes ok: "completed_ok state" and wa: "write_action action"
  shows "completed_ok (java_complete state action)"
proof (cases "is_start action")
  case True
  then obtain node new_role paths read_state where action_def: "action = Java_GatewayMetaState_start
                                                                             node
                                                                             new_role
                                                                             paths
                                                                             read_state"
    by (cases action) simp_all
  show ?thesis unfolding action_def java_complete_start by (rule completed_ok_start_call[OF ok])
next
  case False
  have nonstep: "\<not> write_step action" using wa by (cases action) simp_all
  have not_decommission: "\<And>node. action \<noteq> Java_Decommission node" using wa by auto
  show ?thesis
    unfolding java_complete_nonstart[OF False] by (rule completed_ok_plain_call[OF ok nonstep False not_decommission])
qed

section \<open>Non-stale copies of equal rank and term agree\<close>

text \<open>
  \<^bold>\<open>One published state per term and position.\<close> A master publishes one state for each position (\<open>wire_unique\<close>), and a copy that is not stale is
  written from a published state: the state that accepting a publish request makes, that applying a commit to it makes (the committed
  configuration becomes the accepted one), or the state that bootstrapping makes. So two copies that are not stale and have the same
  term and the same position can differ only in whether the state has been committed, which is what \<open>on_disk_state_order\<close> reads, along
  with whether the accepted configuration is empty. The statement is therefore about copies with the same rank \<open>on_disk_state_order\<close>
  and the same term, not about the same position and term alone. A committed copy and a copy that is not yet committed at the same
  position can differ in \<open>on_disk_committed_configuration\<close> (a publish request carries the previous configuration, which the commit replaces with the accepted
  one), and a node that has not accepted anything can have an empty copy and a bootstrapped copy at the zero position and the same term.
  The rank also contains whether the copy is stale, so two copies of the same rank are both stale or both not. A stale copy's value and configurations
  are irrelevant, so the statement is of the copies that are not stale.

  \<open>copies_agree first second\<close> says that if \<open>first\<close> and \<open>second\<close> have the same rank and term and are not stale, then they have the same value, accepted
  configuration and committed configuration. \<open>nonstale_agree_ok\<close> says it of every two copies on the paths of one node (the paths of a node that is
  \<open>Starting\<close> included, which \<open>java_copies\<close> reads). It is preserved by every call (\<open>nonstale_agree_ok_call\<close>): the copies change only in the
  steps of a write, and the new copy is ahead of the persisted state (\<open>ahead_ok\<close>), where two copies of the same rank and term agree
  (\<open>ahead_any_agree\<close>) and a copy that is below the persisted state has a lower rank. The persisted state of the node agrees with every copy by the same argument, from
  \<open>copies_ok\<close> alone (\<open>persisted_state_copy_agree\<close>), so it needs no invariant of its own.
\<close>

definition copies_agree :: "on_disk_state \<Rightarrow> on_disk_state \<Rightarrow> bool" where
  "copies_agree first second \<longleftrightarrow>
    (on_disk_state_order first = on_disk_state_order second
     \<and> on_disk_term first = on_disk_term second
     \<and> on_disk_accepted_configuration first \<noteq> stale_config)
    \<longrightarrow> on_disk_value first = on_disk_value second
      \<and> on_disk_accepted_configuration first = on_disk_accepted_configuration second
      \<and> on_disk_committed_configuration first = on_disk_committed_configuration second"

definition nonstale_agree_ok :: "java_state \<Rightarrow> bool" where
  "nonstale_agree_ok state \<longleftrightarrow>
    (\<forall>node path_a path_b copy_a copy_b.
       java_copies state node path_a = Some copy_a \<longrightarrow> java_copies state node path_b = Some copy_b \<longrightarrow>
       copies_agree copy_a copy_b)"

lemma copies_agree_sym:
  assumes "copies_agree first second"
  shows "copies_agree second first"
  unfolding copies_agree_def
proof (intro impI)
  assume prem: "on_disk_state_order second = on_disk_state_order first
                \<and> on_disk_term second = on_disk_term first
                \<and> on_disk_accepted_configuration second \<noteq> stale_config"
  then have first_ok: "on_disk_accepted_configuration first \<noteq> stale_config"
    unfolding on_disk_state_order_def by blast
  from assms first_ok prem show "on_disk_value second = on_disk_value first
                                 \<and> on_disk_accepted_configuration second = on_disk_accepted_configuration first
                                 \<and> on_disk_committed_configuration second = on_disk_committed_configuration first"
    unfolding copies_agree_def by simp
qed

lemma nonstale_agree_ok_java_initial: "nonstale_agree_ok java_initial"
  by (simp add: nonstale_agree_ok_def java_initial_def java_copies_def)

lemma ahead_base_agree:
  assumes unique: "wire_unique messages" and boot: "initial_configuration \<noteq> {}"
  assumes first: "ahead_base initial_configuration messages persisted_state first_base"
  assumes second: "ahead_base initial_configuration messages persisted_state second_base"
  assumes rank: "on_disk_state_order first_base = on_disk_state_order second_base"
  assumes nonstale: "on_disk_accepted_configuration first_base \<noteq> stale_config"
  shows "on_disk_value first_base = on_disk_value second_base
         \<and> on_disk_accepted_configuration first_base = on_disk_accepted_configuration second_base
         \<and> on_disk_committed_configuration first_base = on_disk_committed_configuration second_base"
proof -
  have uniq: "\<And>sender destination request payload sender' destination' request' payload'.
      Publish_Msg sender destination request payload \<in> messages \<Longrightarrow>
      Publish_Msg sender' destination' request' payload' \<in> messages \<Longrightarrow>
      publication_position request = publication_position request' \<Longrightarrow>
      request = request' \<and> payload = payload'"
    using unique unfolding wire_unique_def by blast
  from first show ?thesis
  proof (cases rule: ahead_base_cases)
    case same
    note outer = same
    from second show ?thesis
    proof (cases rule: ahead_base_cases)
      case same
      then show ?thesis using outer by simp
    next
      case (publish s d r p)
      then show ?thesis using outer rank unfolding on_disk_state_order_def by simp
    next
      case (commit l d c)
      then show ?thesis using outer rank unfolding on_disk_state_order_def by (cases persisted_state) simp
    next
      case bootstrap
      then show ?thesis using outer rank boot unfolding on_disk_state_order_def by simp
    next
      case (stale_write q v)
      then show ?thesis using outer rank nonstale unfolding on_disk_state_order_def by simp
    qed
  next
    case (publish s d r p)
    note outer = publish
    from second show ?thesis
    proof (cases rule: ahead_base_cases)
      case same
      then show ?thesis using outer rank unfolding on_disk_state_order_def by simp
    next
      case (publish s1 d1 r1 p1)
      have "publication_position r = publication_position r1"
        using outer publish rank unfolding on_disk_state_order_def by simp
      from uniq[OF outer(1) publish(1) this] show ?thesis using outer publish by simp
    next
      case (commit l d c)
      then show ?thesis using outer rank unfolding on_disk_state_order_def by simp
    next
      case bootstrap
      then show ?thesis using outer rank unfolding on_disk_state_order_def by simp
    next
      case (stale_write q v)
      then show ?thesis using outer rank nonstale unfolding on_disk_state_order_def by simp
    qed
  next
    case (commit l d c)
    note outer = commit
    from second show ?thesis
    proof (cases rule: ahead_base_cases)
      case same
      then show ?thesis using outer rank unfolding on_disk_state_order_def by (cases persisted_state) simp
    next
      case (publish s d r p)
      then show ?thesis using outer rank unfolding on_disk_state_order_def by simp
    next
      case (commit l1 d1 c1)
      then show ?thesis using outer by simp
    next
      case bootstrap
      then show ?thesis using outer by simp
    next
      case (stale_write q v)
      then show ?thesis using outer rank nonstale unfolding on_disk_state_order_def by simp
    qed
  next
    case bootstrap
    note outer = bootstrap
    from second show ?thesis
    proof (cases rule: ahead_base_cases)
      case same
      then show ?thesis using outer rank boot unfolding on_disk_state_order_def by simp
    next
      case (publish s d r p)
      then show ?thesis using outer rank unfolding on_disk_state_order_def by simp
    next
      case (commit l d c)
      then show ?thesis using outer by simp
    next
      case bootstrap
      then show ?thesis using outer by simp
    next
      case (stale_write q v)
      then show ?thesis using outer rank nonstale unfolding on_disk_state_order_def by simp
    qed
  next
    case (stale_write q v)
    then show ?thesis using nonstale by simp
  qed
qed

lemma ahead_any_agree:
  assumes unique: "wire_unique messages" and boot: "initial_configuration \<noteq> {}"
  assumes first: "ahead_any initial_configuration messages persisted_state first_copy"
  assumes second: "ahead_any initial_configuration messages persisted_state second_copy"
  shows "copies_agree first_copy second_copy"
proof -
  from first obtain first_base first_term where fb: "ahead_base
                                                         initial_configuration
                                                         messages
                                                         persisted_state
                                                         first_base"
    and fc: "first_copy = first_base\<lparr>on_disk_term := first_term\<rparr>" unfolding ahead_any_def by blast
  from second obtain second_base second_term where sb: "ahead_base
                                                            initial_configuration
                                                            messages
                                                            persisted_state
                                                            second_base"
    and sc: "second_copy = second_base\<lparr>on_disk_term := second_term\<rparr>" unfolding ahead_any_def by blast
  show ?thesis unfolding copies_agree_def
  proof (intro impI)
    assume prem: "on_disk_state_order first_copy = on_disk_state_order second_copy
                  \<and> on_disk_term first_copy = on_disk_term second_copy
                  \<and> on_disk_accepted_configuration first_copy \<noteq> stale_config"
    then have "on_disk_state_order first_base = on_disk_state_order second_base"
      "on_disk_accepted_configuration first_base \<noteq> stale_config" using fc sc by simp_all
    from ahead_base_agree[OF unique boot fb sb this]
    show "on_disk_value first_copy = on_disk_value second_copy
          \<and> on_disk_accepted_configuration first_copy = on_disk_accepted_configuration second_copy
          \<and> on_disk_committed_configuration first_copy = on_disk_committed_configuration second_copy"
      using fc sc by simp
  qed
qed

text \<open>
  A copy that is a legitimate copy of \<open>persisted_state\<close> (below it, or ahead of it) agrees with a copy that is ahead of it: a copy below it ranks lower than
  any copy that is ahead of it. This is the step of a write, and it also gives that the persisted state agrees with every copy.
\<close>

lemma legit_copy_agree:
  assumes unique: "wire_unique messages" and boot: "initial_configuration \<noteq> {}"
  assumes legit: "on_disk_state_order copy < on_disk_state_order persisted_state
                  \<or> ahead_any initial_configuration messages persisted_state copy"
  assumes ahead: "ahead_any initial_configuration messages persisted_state other"
  shows "copies_agree copy other"
proof (cases "on_disk_state_order copy < on_disk_state_order persisted_state")
  case True
  have "on_disk_state_order persisted_state \<le> on_disk_state_order other" by (rule ahead_any_rank_le[OF ahead])
  with True have "on_disk_state_order copy < on_disk_state_order other" by (rule less_le_trans)
  then show ?thesis unfolding copies_agree_def by auto
next
  case False
  with legit have "ahead_any initial_configuration messages persisted_state copy" by simp
  then show ?thesis using ahead_any_agree[OF unique boot _ ahead] by blast
qed

lemma persisted_state_copy_agree:
  assumes unique: "wire_unique messages" and boot: "initial_configuration \<noteq> {}"
  assumes legit: "on_disk_state_order copy < on_disk_state_order persisted_state
                  \<or> ahead_any initial_configuration messages persisted_state copy"
  shows "copies_agree persisted_state copy"
  using copies_agree_sym[OF legit_copy_agree[OF unique boot legit
                            ahead_ok_ahead_any[OF ahead_ok_persisted_state]]] .

text \<open>
  \<^bold>\<open>What a master-eligible node has emitted is bounded by what it has persisted.\<close> A message that a node sends under a master role
  carries a term and a position that the node held, and persisted, when it sent the message: a vote (\<open>Join_Msg\<close>, made by
  \<open>handleStartJoin\<close>) carries the term that the node has just joined and the position of its last accepted state, and the response to
  a publish request (\<open>Response_Msg\<close>, made by \<open>handlePublishRequest\<close>) carries the position that the node has just accepted, in the
  term that it is in. \<open>master_bound_of message\<close> is, for a message of this kind that a node sends with the role \<open>Master_Eligible\<close>, the
  node that sent it, the term and the position that it carries. A message of any other kind, or sent with another role, has none.
  The two kinds are the only ones that carry a term and a position from the persisted state of the sender. A publish request
  carries the term that the leader is in, but the position of the state that it is publishing, which the leader has not
  accepted yet; a commit carries the position of a publication that a quorum has accepted, which the leader need not be a
  member of. Neither is bounded by the persisted state of the sender. A node that is not master-eligible is not bounded either: its
  persisted state is what its worker has written, which lags what it has sent.
\<close>

fun master_bound_of :: "message \<Rightarrow> (node \<times> nat \<times> position) option" where
  "master_bound_of (Join_Msg voter Master_Eligible candidate join_term voter_position) = Some (voter, join_term, voter_position)"
| "master_bound_of (Response_Msg node Master_Eligible sender response_position)
     = Some (node, position_term response_position, response_position)"
| "master_bound_of message = None"

text \<open>
  \<open>messages_bounded_ok state\<close> says that, for every message in the message soup that a node sent under a master role (\<open>master_bound_of\<close>),
  the node has started, or it is decommissioned (a decommissioned node is gone, and its persisted state means nothing), and, while it has
  started, \<open>java_persisted_state\<close> of the node (the accessor: the in-memory state of a running master-eligible node, the completed state of
  a running data node, and the stored state of a coordinating-only, a starting and a stopped node) has a term and a position that are at
  least the term and the position that the message carries. The term and the position are compared separately, each in its own order
  (the position by term and then version), which is stronger than comparing the pair by term first. A node that has never started has sent nothing.

  It is an invariant of every reachable state (\<open>messages_bounded_ok_call\<close>): the persisted state of a node that has started never goes
  down in either component (\<open>lifecycle_mono_call\<close>: a write is an \<open>ahead_ok\<close> step from the persisted state, a restart reads a state that is
  \<open>ahead_ok\<close> of it by the restart contract (\<open>start_target\<close>), and no other call changes it), and the persisted state of a master-eligible
  node is its in-memory state, which already has the term and the position that the message carries when the call that sends the
  message returns (\<open>emitted_bound_call\<close>). It is not a statement about the paths: it says what the node has promised, not what a restart reads.
\<close>

definition messages_bounded_ok :: "java_state \<Rightarrow> bool" where
  "messages_bounded_ok state \<longleftrightarrow>
    (\<forall>message\<in>java_messages state.
       \<forall>node message_term message_position.
         master_bound_of message = Some (node, message_term, message_position) \<longrightarrow>
           (java_started state node \<or> java_decommissioned state node)
           \<and> (java_started state node \<longrightarrow>
                 message_term \<le> on_disk_term (java_persisted_state state node)
                 \<and> message_position \<le> on_disk_position (java_persisted_state state node)))"

lemma messages_bounded_ok_java_initial: "messages_bounded_ok java_initial"
  by (simp add: messages_bounded_ok_def java_initial_def)

text \<open>
  The persisted state does not go down: neither its term nor its position.
\<close>

definition persisted_le :: "on_disk_state \<Rightarrow> on_disk_state \<Rightarrow> bool" where
  "persisted_le old_state new_state \<longleftrightarrow>
    on_disk_term old_state \<le> on_disk_term new_state
    \<and> on_disk_position old_state \<le> on_disk_position new_state"

lemma persisted_le_refl: "persisted_le on_disk_state on_disk_state"
  by (simp add: persisted_le_def)

lemma ahead_base_position_le:
  assumes "ahead_base initial_configuration messages persisted_state base"
  shows "on_disk_position persisted_state \<le> on_disk_position base"
  using assms by (cases rule: ahead_base_cases) auto

lemma persisted_le_ahead_ok:
  assumes "ahead_ok initial_configuration messages persisted_state next_persisted_state"
  shows "persisted_le persisted_state next_persisted_state"
proof -
  from assms obtain base later where hb: "ahead_base
                                              initial_configuration
                                              messages
                                              persisted_state
                                              base"
    and le: "on_disk_term persisted_state \<le> later" and next_eq: "next_persisted_state = base\<lparr>on_disk_term := later\<rparr>"
    unfolding ahead_ok_def by blast
  show ?thesis using ahead_base_position_le[OF hb] le next_eq unfolding persisted_le_def by simp
qed

text \<open>
  What one call does to one node, as far as the bound is concerned: a node that has started, or is decommissioned, still has; a
  decommissioned node still is; and the persisted state of a node that is started before and after the call has not gone down.
\<close>

definition lifecycle_mono :: "java_state \<Rightarrow> java_state \<Rightarrow> node \<Rightarrow> bool" where
  "lifecycle_mono state next_state node \<longleftrightarrow>
    ((java_started state node \<or> java_decommissioned state node) \<longrightarrow>
       java_started next_state node \<or> java_decommissioned next_state node)
    \<and> (java_decommissioned state node \<longrightarrow> java_decommissioned next_state node)
    \<and> (java_started state node \<longrightarrow> java_started next_state node \<longrightarrow>
         persisted_le (java_persisted_state state node) (java_persisted_state next_state node))"

lemma lifecycle_mono_refl: "lifecycle_mono state state node"
  by (simp add: lifecycle_mono_def persisted_le_refl)

lemma lifecycle_mono_same:
  assumes "java_started next_state node = java_started state node"
    "java_decommissioned next_state node = java_decommissioned state node"
    "java_persisted_state next_state node = java_persisted_state state node"
  shows "lifecycle_mono state next_state node"
  using assms by (simp add: lifecycle_mono_def persisted_le_refl)

lemma lifecycle_mono_transfer:
  assumes "lifecycle_mono state middle node"
    "java_started next_state node = java_started middle node"
    "java_decommissioned next_state node = java_decommissioned middle node"
    "java_persisted_state next_state node = java_persisted_state middle node"
  shows "lifecycle_mono state next_state node"
  using assms unfolding lifecycle_mono_def by simp

lemma lifecycle_mono_with_stored:
  assumes "java_started middle other = java_started state other"
    "java_decommissioned middle other = java_decommissioned state other"
    "java_persisted_state middle other = java_persisted_state state other"
    "persisted_le (java_persisted_state middle node) new_persisted_state"
  shows "lifecycle_mono state (java_with_stored middle node new_persisted_state) other"
proof (cases "other = node")
  case False
  then show ?thesis using assms by (intro lifecycle_mono_same) simp_all
next
  case True
  show ?thesis
  proof (cases "stored_node middle node")
    case stored: True
    show ?thesis
      unfolding lifecycle_mono_def
      using assms True stored java_with_stored_persisted_state[OF stored, of new_persisted_state]
      by (auto simp: persisted_le_def)
  next
    case not_stored: False
    show ?thesis using assms(1-3) True java_with_stored_noop[OF not_stored] by (intro lifecycle_mono_same) simp_all
  qed
qed

text \<open>
  \<^bold>\<open>What a pending write of a node looks like.\<close> \<open>pending_shape_ok\<close>: (1) a write is pending at a node that is not running exactly when it is a start (the first step of a start makes the node
  starting up, and no other write does); (2) a write that is pending at a node that is running as a coordinating-only node, and has not failed, is the first commit
  (\<open>handleCommit\<close>) of a node that still remembers the state that it started with and whose position is the one that it accepted, which is what makes the commit replace the
  persisted state. With this the persisted state that a write returns does not read the stored persisted state of the node, so raising that state
  while the write is pending (\<open>java_with_guarantee\<close>) does not change what the write is making (\<open>writer_target_ok\<close>). It is proved of every reachable state
  (\<open>pending_shape_ok_call\<close>), from the guard of the first step of a write: a coordinating-only node does not write unless the call has a target (its first commit, \<open>coord_write_commit\<close>). Since \<open>writer_target_ok\<close> is stated with the explicit target, the second clause
  is now a consequence of it (\<open>coord_call_cases\<close>) and nothing but the first clause (a write is pending at a node that is not running exactly when it is a start) is still used, in \<open>writer_target_ok_call\<close>.
  (3) a node that is starting up has a write pending, and the term and the position of its in-memory state (\<open>starting_memory\<close>, built once from the state that the start reads, and fixed while the start writes the paths) are those of the target of
  that write, which is the state that the start reads. This is what keeps the stored persisted state of the node, which rises with the writes to the guarantee of the copies, below the in-memory state (\<open>more_rise_bounds_holds\<close>).
\<close>

definition pending_shape_at :: "java_state \<Rightarrow> node \<Rightarrow> bool" where
  "pending_shape_at state node \<longleftrightarrow>
    (\<forall>action. java_pending state node = Some action \<longrightarrow> (is_start action \<longleftrightarrow> \<not> java_running state node))
    \<and> (\<forall>action. java_running state node \<longrightarrow> node_role (java_memory state node) = Coordinating_Only \<longrightarrow>
         java_pending state node = Some action \<longrightarrow> \<not> java_failed state node \<longrightarrow>
         (\<exists>leader position. action = Java_CoordinationState_handleCommit node leader position
                            \<and> startup_persisted (java_memory state node) \<noteq> None
                            \<and> position_term position = current_term (java_memory state node)
                            \<and> position = last_accepted_position (java_memory state node)))
    \<and> (java_starting state node \<longrightarrow>
         (\<exists>target. java_target state node = Some target
                   \<and> current_term (java_memory state node) = on_disk_term target
                   \<and> last_accepted_position (java_memory state node) = on_disk_position target))"

definition pending_shape_ok :: "java_state \<Rightarrow> bool" where
  "pending_shape_ok state \<longleftrightarrow> (\<forall>node. pending_shape_at state node)"

lemma pending_shape_ok_initial: "pending_shape_ok java_initial"
  by (simp add: pending_shape_ok_def pending_shape_at_def java_pending_def java_initial_def java_starting_def)

lemma coord_commit_persisted:
  assumes running: "java_running other_state node" and role: "node_role (java_memory other_state node) = Coordinating_Only"
    and startup: "startup_persisted (java_memory other_state node) = Some (startup_term, startup_position)"
    and accepted: "position_term position = current_term (java_memory other_state node)"
      "position = last_accepted_position (java_memory other_state node)"
  shows "java_persisted_state (java_call other_state (Java_CoordinationState_handleCommit
                                                          node
                                                          leader
                                                          position)) node
         =
          replaced_on_disk_state startup_term startup_position"
  using assms by (simp add: Let_def java_persist_persisted_state)

locale copies_state = simulation +
  assumes copies: "copies_ok initial_configuration state"
  assumes recorded: "recorded_ok state"
  assumes writer: "writer_target_ok state"
  assumes progress: "writer_progress_ok state"
  assumes finite_copies: "copies_finite state"
  assumes published: "values_published state"
  assumes derived: "derived_ok state"
  assumes stale: "stale_copies_ok state"
  assumes completed: "completed_ok state"
  assumes agree: "nonstale_agree_ok state"
  assumes pending_shape: "pending_shape_ok state"
  assumes nonstale: "initial_configuration \<noteq> stale_config"

context copies_state
begin

lemma unique: "wire_unique (java_messages state)"
  by (rule linkedD(4)[OF link])

lemma held:
  assumes "java_started state node"
  shows "claim_pair
             (java_messages state)
             (on_disk_position (java_persisted_state state node))
             (on_disk_value (java_persisted_state state node))"
  using published assms unfolding values_published_def by (blast intro: held_pair_claim)

text \<open>
  \<^bold>\<open>Positions at term zero are the zero position.\<close> Java guarantees that a node that has accepted nothing has the position
  \<open>(0, 0)\<close> (\<open>setInitialState\<close> asserts the version of the last accepted state, and a start builds the initial state with the
  version that it read), and the caller contract gives \<open>setInitialState\<close> the zero position. So in every reachable state a publish
  request is for a positive term (\<open>message_publication_positive\<close>), and a position that a node holds at term zero is the zero position.
  This is a consequence of \<open>values_published\<close> (the position that a node holds is the zero position or that of a publish request
  that was sent, \<open>held_pair\<close>), not a separate invariant: it holds of the persisted state of a started node
  (\<open>persisted_state_position_term_zero\<close>) and of the position that a worker has claimed (\<open>claimed_position_term_zero\<close>), and the
  link to the abstract node gives it for the memory (a node's last accepted position is the position of the tip of its history, which is
  the zero position for no history, and has a positive term otherwise). A master-eligible node with an empty accepted configuration has the
  zero position (\<open>empty_configuration_zero_position\<close>).
\<close>

lemma message_publication_positive:
  assumes "Publish_Msg sender destination request value \<in> java_messages state"
  shows "0 < position_term (publication_position request)"
proof -
  have "wire_link abstract_state (Publish_Msg sender destination request value)" by (rule linkedD(3)[OF link assms])
  then obtain parent where sent: "request # parent \<in> publications_sent abstract_state" by auto
  show ?thesis
    using publication_positive[OF single_state.empty_history_unpublished_invariant[OF reach]
                                  single_state.published_terms_positive_invariant[OF reach] sent]
    by simp
qed

lemma held_pair_term_zero:
  assumes "held_pair (java_messages state) position value accepted_config" "position_term position = 0"
  shows "position = position_zero"
proof -
  have "position = position_zero
        \<or> (\<exists>destination sender request value. Publish_Msg sender destination request value \<in> java_messages state
                                              \<and> publication_position request = position)"
    using assms(1) unfolding held_pair_def published_pair_def published_position_def by blast
  then show ?thesis
  proof (elim disjE exE conjE)
    assume "position = position_zero"
    then show ?thesis .
  next
    fix msg_destination msg_sender msg_request msg_value
    assume msg: "Publish_Msg msg_sender msg_destination msg_request msg_value \<in> java_messages state"
      and eq: "publication_position msg_request = position"
    from message_publication_positive[OF msg] eq assms(2)
    show ?thesis by simp
  qed
qed

lemma claim_pair_term_zero:
  assumes "claim_pair (java_messages state) position value" "position_term position = 0"
  shows "position = position_zero"
proof -
  have "position = position_zero
        \<or> (\<exists>destination sender request value. Publish_Msg sender destination request value \<in> java_messages state
                                              \<and> publication_position request = position)"
    using assms(1) unfolding claim_pair_def published_pair_def published_position_def by blast
  then show ?thesis
  proof (elim disjE exE conjE)
    assume "position = position_zero"
    then show ?thesis .
  next
    fix msg_destination msg_sender msg_request msg_value
    assume msg: "Publish_Msg msg_sender msg_destination msg_request msg_value \<in> java_messages state"
      and eq: "publication_position msg_request = position"
    from message_publication_positive[OF msg] eq assms(2)
    show ?thesis by simp
  qed
qed

lemma memory_position_term_zero:
  assumes "java_started state node" "position_term (last_accepted_position (java_memory state node)) = 0"
  shows "last_accepted_position (java_memory state node) = position_zero"
  using held_pair_term_zero published assms unfolding values_published_def by blast

lemma persisted_state_position_term_zero:
  assumes "java_started state node" "position_term (on_disk_position (java_persisted_state state node)) = 0"
  shows "on_disk_position (java_persisted_state state node) = position_zero"
  using held_pair_term_zero published assms unfolding values_published_def by blast

lemma claimed_position_term_zero:
  assumes "claimed_state (java_memory state node) = Some (claimed_position, claimed_value)" "java_started state node"
    "position_term claimed_position = 0"
  shows "claimed_position = position_zero"
  using claim_pair_term_zero published assms unfolding values_published_def by blast

lemma empty_configuration_zero_position:
  assumes master: "node_role (java_memory state node) = Master_Eligible"
    and empty: "last_accepted_configuration (java_memory state node) = {}"
  shows "last_accepted_position (java_memory state node) = position_zero"
proof -
  have started: "java_started state node" by (rule java_started_of_role) (simp add: master)
  then have alive: "\<not> java_decommissioned state node" by simp
  have node_linked: "node_link initial_configuration abstract_state node (java_memory state node)"
    by (rule linkedD(1)[OF link alive master])
  show ?thesis using node_linkD(4)[OF node_linked] node_linkD(5)[OF node_linked empty] by simp
qed

lemma copy_legit:
  assumes "java_copies state node path = Some copy"
  shows "on_disk_state_order copy < on_disk_state_order (java_persisted_state state node)
         \<or> ahead_any
               initial_configuration
               (java_messages state)
               (java_persisted_state state node)
               copy"
  using copies assms unfolding copies_ok_def by blast

text \<open>
  \<^bold>\<open>The guarantee state is a legitimate step ahead of the persisted state.\<close> For a node that has started, \<open>node_guarantee_state\<close> is \<open>ahead_ok\<close> of its persisted state, a lower bound of the recorded copies (\<open>recorded_holds\<close>)
  and not below the empty on-disk state. These are the facts that raising the stored persisted state of a node that reads it needs (\<open>java_with_guarantee\<close>), without any write: they are what
  \<open>mid_guarantee\<close> says of the state after a step of a write, for the state itself. The lemmas \<open>copies_ok_rise\<close> and \<open>recorded_ok_rise\<close> apply them to a state \<open>S\<close> that has the messages, the copies,
  the recorded paths and the persisted state of \<open>node\<close> that \<open>state\<close> has, as the state in the middle of the first step of a start has.
\<close>

lemma guarantee_rise:
  assumes started: "java_started state node"
  shows "ahead_ok
             initial_configuration
             (java_messages state)
             (java_persisted_state state node)
             (node_guarantee_state state node)"
    "recorded_holds
         (java_copies state node)
         (java_recorded state node)
         (node_guarantee_state state node)"
    "\<not> on_disk_state_order (node_guarantee_state state node) < on_disk_state_order no_on_disk_state"
proof -
  have old_holds: "recorded_holds
                       (java_copies state node)
                       (java_recorded state node)
                       (java_persisted_state state node)"
    using recorded started unfolding recorded_ok_def by blast
  have legit: "\<forall>path copy. java_copies state node path = Some copy \<longrightarrow>
      on_disk_state_order copy < on_disk_state_order (java_persisted_state state node)
      \<or> ahead_any initial_configuration (java_messages state) (java_persisted_state state node) copy"
    using copy_legit by blast
  have fin: "finite (ran (java_copies state node))" using finite_copies unfolding copies_finite_def by blast
  note props = guarantee_state_props[OF old_holds legit fin]
  have p1: "ahead_ok
                initial_configuration
                (java_messages state)
                (java_persisted_state state node)
                (guarantee_state (java_copies state node) (java_recorded state node))"
    and p2: "recorded_holds
                 (java_copies state node)
                 (java_recorded state node)
                 (guarantee_state (java_copies state node) (java_recorded state node))"
    using props by blast+
  show "ahead_ok
            initial_configuration
            (java_messages state)
            (java_persisted_state state node)
            (node_guarantee_state state node)"
    using p1 unfolding node_guarantee_state_def .
  show "recorded_holds
            (java_copies state node)
            (java_recorded state node)
            (node_guarantee_state state node)"
    using p2 unfolding node_guarantee_state_def .
  have "on_disk_state_order (java_persisted_state state node) \<le> on_disk_state_order (node_guarantee_state state node)"
    using ahead_ok_rank_term(1)[OF p1[unfolded node_guarantee_state_def[symmetric]]] .
  moreover have "\<not> on_disk_state_order (java_persisted_state state node) < on_disk_state_order no_on_disk_state"
    using recorded started unfolding recorded_ok_def by blast
  ultimately show "\<not> on_disk_state_order (node_guarantee_state state node) < on_disk_state_order no_on_disk_state" by auto
qed

lemma guarantee_ahead_holds: "guarantee_ahead_ok initial_configuration state"
  unfolding guarantee_ahead_ok_def
proof (intro allI impI)
  fix node
  assume started: "java_started state node"
  note rise = guarantee_rise[OF started]
  have first: "ahead_ok
                   initial_configuration
                   (java_messages state)
                   (java_persisted_state state node)
                   (node_guarantee_state state node)"
    by (rule rise(1))
  have second: "\<forall>paths read_state. restart_contract state node paths read_state \<longrightarrow>
          ahead_ok
              initial_configuration
              (java_messages state)
              (node_guarantee_state state node)
              read_state"
  proof (intro allI impI)
    fix paths read_state
    assume restart: "restart_contract state node paths read_state"
    have wf: "on_disk_state_wf (java_persisted_state state node)" using copies started unfolding copies_ok_def by blast
    have step: "persisted_state_step
                    initial_configuration
                    (java_messages state)
                    (java_persisted_state state node)
                    (node_guarantee_state state node)"
      using rise(1) unfolding persisted_state_step_def by blast
    have legit: "\<forall>path copy. java_copies state node path = Some copy \<longrightarrow>
          on_disk_state_order copy < on_disk_state_order (node_guarantee_state state node)
          \<or> ahead_any
                initial_configuration
                (java_messages state)
                (node_guarantee_state state node)
                copy"
    proof (intro allI impI)
      fix path copy
      assume "java_copies state node path = Some copy"
      from ahead_trans[OF unique boot nonstale held[OF started] wf step copy_legit[OF this]]
      show "on_disk_state_order copy < on_disk_state_order (node_guarantee_state state node)
            \<or> ahead_any
                  initial_configuration
                  (java_messages state)
                  (node_guarantee_state state node)
                  copy" .
    qed
    have above: "\<forall>path copy. java_copies state node path = Some copy \<longrightarrow>
                   \<not> on_disk_state_order copy < on_disk_state_order no_on_disk_state"
      using recorded started unfolding recorded_ok_def by blast
    from restart have paths_ok: "restart_paths_ok (java_recorded state node) paths"
      and read: "load_best_on_disk_state (java_copies state node) paths read_state"
      unfolding restart_contract_def by blast+
    show "ahead_ok
              initial_configuration
              (java_messages state)
              (node_guarantee_state state node)
              read_state"
      by (rule restart_paths_ok_read[OF paths_ok rise(2) above legit read])
  qed
  show "ahead_ok
            initial_configuration
            (java_messages state)
            (java_persisted_state state node)
            (node_guarantee_state state node)
        \<and> (\<forall>paths read_state. restart_contract state node paths read_state \<longrightarrow>
             ahead_ok
                 initial_configuration
                 (java_messages state)
                 (node_guarantee_state state node)
                 read_state)"
    using first second by blast
qed

lemma copies_ok_rise:
  assumes ok: "copies_ok initial_configuration S"
  assumes started: "java_started state node" and stored: "stored_node S node"
  assumes messages: "java_messages S = java_messages state"
  assumes persisted: "java_persisted_state S node = java_persisted_state state node"
  assumes copies_eq: "java_copies S node = java_copies state node"
  assumes recorded_eq: "java_recorded S node = java_recorded state node"
  shows "copies_ok initial_configuration (java_with_guarantee S node)"
proof -
  have started_S: "java_started S node" using stored unfolding stored_node_def java_running_def java_starting_def java_started_def
    by (cases "java_node S node") simp_all
  have guarantee: "node_guarantee_state S node = node_guarantee_state state node"
    by (simp add: node_guarantee_state_def copies_eq recorded_eq)
  have held_S: "claim_pair
                    (java_messages S)
                    (on_disk_position (java_persisted_state S node))
                    (on_disk_value (java_persisted_state S node))"
    using held[OF started] messages persisted by simp
  have ahead_S: "ahead_ok
                     initial_configuration
                     (java_messages S)
                     (java_persisted_state S node)
                     (node_guarantee_state S node)"
    using guarantee_rise(1)[OF started] messages persisted guarantee by simp
  show ?thesis unfolding java_with_guarantee_def
    by (rule copies_ok_with_stored[OF ok _ boot nonstale started_S stored held_S ahead_S]) (use messages unique in simp)
qed

lemma recorded_ok_rise:
  assumes ok: "recorded_ok S"
  assumes started: "java_started state node" and stored: "stored_node S node"
  assumes copies_eq: "java_copies S node = java_copies state node"
  assumes recorded_eq: "java_recorded S node = java_recorded state node"
  shows "recorded_ok (java_with_guarantee S node)"
proof -
  have guarantee: "node_guarantee_state S node = node_guarantee_state state node"
    by (simp add: node_guarantee_state_def copies_eq recorded_eq)
  show ?thesis unfolding java_with_guarantee_def
    by (rule recorded_ok_with_stored[OF ok stored])
       (use guarantee_rise(2,3)[OF started] guarantee copies_eq recorded_eq in simp_all)
qed

lemma recorded_ok_to_starting:
  assumes started: "java_started state node"
  shows "recorded_ok (java_to_starting state node action remaining)"
proof -
  note ks = java_to_starting_keep_same[OF started, of action remaining]
  have stored: "stored_node (java_to_starting_keep state node action remaining) node"
    using ks unfolding stored_node_def by blast
  show ?thesis unfolding java_to_starting_eq
    by (rule recorded_ok_rise[OF recorded_ok_to_starting_keep[OF recorded started] started stored]) (use ks in simp_all)
qed

text \<open>
  The state after a call in which one node persists a new on-disk state, which writes no path. Everything else is as it was,
  except that there may be more messages.
\<close>

lemma copies_ok_next:
  assumes messages: "java_messages state \<subseteq> java_messages next_state"
  assumes others: "\<And>other. other \<noteq> node \<Longrightarrow>
      java_copies next_state other = java_copies state other
      \<and> java_persisted_state next_state other = java_persisted_state state other
      \<and> java_memory next_state other = java_memory state other
      \<and> java_started next_state other = java_started state other"
  assumes started_next: "java_started next_state node"
  assumes startup: "\<And>startup_term startup_position.
      startup_persisted (java_memory next_state node) = Some (startup_term, startup_position) \<Longrightarrow>
      published_position (java_messages next_state) startup_position"
  assumes persisted_state_next: "java_persisted_state next_state node = next_persisted_state"
  assumes copies_next: "java_copies next_state node = java_copies state node"
  assumes step: "java_started state node \<Longrightarrow>
      next_persisted_state = java_persisted_state state node
      \<or> persisted_state_step
            initial_configuration
            (java_messages state)
            (java_persisted_state state node)
            next_persisted_state"
  assumes wf: "on_disk_state_wf next_persisted_state"
  shows "copies_ok initial_configuration next_state"
  unfolding copies_ok_def
proof (intro conjI allI impI)
  fix other assume started: "java_started next_state other"
  show "on_disk_state_wf (java_persisted_state next_state other)"
  proof (cases "other = node")
    case True
    then show ?thesis using persisted_state_next wf by simp
  next
    case False
    with others[OF False] started have "java_started state other" "java_persisted_state next_state other = java_persisted_state state other"
      by simp_all
    then show ?thesis using copies unfolding copies_ok_def by simp
  qed
next
  fix other startup_term startup_position
  assume started: "java_started next_state other"
    and some: "startup_persisted (java_memory next_state other) = Some (startup_term, startup_position)"
  show "published_position (java_messages next_state) startup_position"
  proof (cases "other = node")
    case True
    then show ?thesis using startup some by simp
  next
    case False
    with others[OF False] started some have "java_started state other"
      "startup_persisted (java_memory state other) = Some (startup_term, startup_position)"
      by simp_all
    then have "published_position (java_messages state) startup_position"
      using copies unfolding copies_ok_def by blast
    then show ?thesis using published_position_mono[OF _ messages] by blast
  qed
next
  fix other path copy
  assume copy: "java_copies next_state other path = Some copy"
  show "on_disk_state_order copy < on_disk_state_order (java_persisted_state next_state other)
        \<or> ahead_any
              initial_configuration
              (java_messages next_state)
              (java_persisted_state next_state other)
              copy"
  proof (cases "other = node")
    case False
    with others[OF False] copy have old: "java_copies state other path = Some copy"
      and same_persisted_state: "java_persisted_state next_state other = java_persisted_state state other" by simp_all
    from copy_legit[OF old] show ?thesis unfolding same_persisted_state using ahead_any_mono[OF _ messages] by blast
  next
    case True
    then have node_eq: "other = node" .
    have old: "java_copies state node path = Some copy"
      using copy copies_next node_eq by simp
    then have started: "java_started state node" using unstarted_copies by fastforce
    from copy_legit[OF old] have legit:
      "on_disk_state_order copy < on_disk_state_order (java_persisted_state state node)
       \<or> ahead_any
             initial_configuration
             (java_messages state)
             (java_persisted_state state node)
             copy" .
    from step[OF started] show ?thesis
    proof
      assume "next_persisted_state = java_persisted_state state node"
      with legit show ?thesis using persisted_state_next node_eq ahead_any_mono[OF _ messages] by auto
    next
      assume "persisted_state_step
                  initial_configuration
                  (java_messages state)
                  (java_persisted_state state node)
                  next_persisted_state"
      note stepped = this
      from copies started have wf_old: "on_disk_state_wf (java_persisted_state state node)" unfolding copies_ok_def by blast
      from ahead_trans[OF unique boot nonstale held[OF started] wf_old stepped legit]
      show ?thesis using persisted_state_next node_eq ahead_any_mono[OF _ messages] by auto
    qed
  qed
qed

text \<open>
  Calls that change the state of one node, and so possibly the persisted state, leave the paths of the node as
  \<open>copies_ok_next\<close> says.
\<close>

lemma on_disk_state_wf_state: "on_disk_state_wf (java_persisted_state state node)"
proof (cases "java_started state node")
  case True
  then show ?thesis using copies unfolding copies_ok_def by blast
next
  case False
  then have "java_persisted_state state node = unstarted_persisted_state"
    by (cases "java_node state node") (simp_all add: java_persisted_state_def java_started_def)
  then show ?thesis by (simp add: on_disk_state_wf_def unstarted_persisted_state_def)
qed

lemma persisted_state_step_refl: "persisted_state_step
                                      initial_configuration
                                      messages
                                      on_disk_state
                                      on_disk_state"
  unfolding persisted_state_step_def by (blast intro: ahead_ok_persisted_state)

lemma persisted_state_step_ahead_ok: "ahead_ok
                                          initial_configuration
                                          messages
                                          persisted_state
                                          next_persisted_state \<Longrightarrow>
    persisted_state_step initial_configuration messages persisted_state next_persisted_state"
  unfolding persisted_state_step_def by blast

lemma java_set_ignored:
  assumes "node_role mem = Master_Eligible \<or> node_role mem = Data_Only \<or> first = second"
  shows "java_set state node first mem = java_set state node second mem"
  using assms by (auto simp: java_set_def)

lemma java_put_target:
  assumes "java_started state node \<Longrightarrow> cond \<Longrightarrow> node_role mem = Master_Eligible \<Longrightarrow> predicate (persisted_state_of mem)"
  assumes "predicate (java_persisted_state state node)"
  assumes "java_started state node \<Longrightarrow> cond \<Longrightarrow> node_role mem \<noteq> Master_Eligible \<Longrightarrow>
             node_role mem = node_role (java_memory state node)
             \<and> completed_persisted_state mem = completed_persisted_state (java_memory state node)"
  shows "predicate (java_persisted_state (java_put state node cond mem msgs) node)"
proof (cases "java_running state node \<and> cond")
  case False
  then have "java_put state node cond mem msgs = state" by (simp only: java_put_def if_not_P[OF False] if_False)
  then show ?thesis using assms(2) by simp
next
  case run_cond: True
  then have run: "java_running state node" and cond: cond and st: "java_started state node" by simp_all
  show ?thesis
  proof (cases "node_role mem = Master_Eligible")
    case True
    then show ?thesis using assms(1)[OF st cond True] run cond by (simp add: java_put_def)
  next
    case False
    from assms(3)[OF st cond False] have "node_role mem = node_role (java_memory state node)"
      "completed_persisted_state mem = completed_persisted_state (java_memory state node)" by simp_all
    then have "java_persisted_state (java_put state node cond mem msgs) node = java_persisted_state state node"
      by (rule java_put_nonmaster_same[OF run cond False])
    then show ?thesis using assms(2) by simp
  qed
qed

lemma java_persist_target:
  assumes "java_started state node \<Longrightarrow> cond \<Longrightarrow> predicate next_persisted_state"
  assumes "predicate (java_persisted_state state node)"
  assumes "java_started state node \<Longrightarrow> cond \<Longrightarrow> node_role mem \<noteq> Master_Eligible"
  assumes "java_started state node \<Longrightarrow> cond \<Longrightarrow> node_role mem = Data_Only \<Longrightarrow> completed_persisted_state mem = Some next_persisted_state"
  shows "predicate (java_persisted_state (java_persist state node cond mem next_persisted_state) node)"
proof (cases "java_running state node \<and> cond")
  case False
  then have "java_persist state node cond mem next_persisted_state = state" by (simp only: java_persist_def if_not_P[OF False] if_False)
  then show ?thesis using assms(2) by simp
next
  case True
  then have st: "java_started state node" and cond: cond by simp_all
  have "java_persisted_state (java_persist state node cond mem next_persisted_state) node = next_persisted_state"
    using True assms(3)[OF st cond] assms(4)[OF st cond]
    by (cases "node_role mem") (simp_all add: java_persist_def)
  then show ?thesis using assms(1)[OF st cond] by simp
qed

lemma copies_ok_put:
  assumes eq: "new_state = java_put state node cond mem msgs"
  assumes step: "java_started state node \<Longrightarrow>
    (java_persisted_state new_state node = java_persisted_state state node
     \<or> persisted_state_step
           initial_configuration
           (java_messages state)
           (java_persisted_state state node)
           (java_persisted_state new_state node))
    \<and> on_disk_state_wf (java_persisted_state new_state node)"
  assumes startup: "startup_persisted mem = None
                    \<or> startup_persisted mem = startup_persisted (java_memory state node)"
  shows "copies_ok initial_configuration new_state"
proof (cases "java_running state node \<and> cond")
  case False
  have "java_put state node cond mem msgs = state" using False by (auto simp: java_put_def)
  with eq have "new_state = state" by simp
  then show ?thesis using copies by simp
next
  case True
  then have started: "java_started state node" by simp
  define next_persisted_state where "next_persisted_state = java_persisted_state new_state node"
  have ps: "java_persisted_state new_state node
            = (if node_role mem = Master_Eligible then persisted_state_of mem
               else if node_role mem = Data_Only
               then (case completed_persisted_state mem of Some completed \<Rightarrow> completed | None \<Rightarrow> java_stored_persisted_state state node)
               else java_persisted_state state node)"
    using True eq by (simp add: java_put_def running_persisted_state_def)
  have put0: "new_state = (java_set
                               state
                               node
                               (if node_role mem = Master_Eligible then persisted_state_of mem else java_persisted_state state node)
                               mem)
                           \<lparr>java_messages := java_messages state \<union> msgs\<rparr>"
    using True eq by (simp add: java_put_def)
  have same_set: "java_set
                      state
                      node
                      (if node_role mem = Master_Eligible then persisted_state_of mem else java_persisted_state state node)
                      mem
                  =
                   java_set state node next_persisted_state mem"
    by (rule java_set_ignored)
       (cases "node_role mem = Master_Eligible"; cases "node_role mem = Data_Only"; simp_all add: next_persisted_state_def ps)
  have put: "new_state = (java_set state node next_persisted_state mem)\<lparr>java_messages := java_messages state \<union> msgs\<rparr>"
    using put0 same_set by simp
  have startup_ok: "\<And>startup_term startup_position. startup_persisted mem = Some (startup_term, startup_position) \<Longrightarrow>
      published_position (java_messages state \<union> msgs) startup_position"
  proof -
    fix startup_term startup_position
    assume some: "startup_persisted mem = Some (startup_term, startup_position)"
    with startup have "startup_persisted (java_memory state node) = Some (startup_term, startup_position)" by auto
    then have "published_position (java_messages state) startup_position"
      using copies started unfolding copies_ok_def by blast
    then show "published_position (java_messages state \<union> msgs) startup_position"
      by (rule published_position_mono) blast
  qed
  show ?thesis using step[OF started]
    by (intro copies_ok_next[where node = node and next_persisted_state = "java_persisted_state new_state node"])
       (auto simp: put split: if_splits intro: startup_ok)
qed

lemma copies_ok_persist:
  assumes eq: "new_state = java_persist state node cond mem next_persisted_state"
  assumes step: "java_started state node \<Longrightarrow> cond \<Longrightarrow>
    (next_persisted_state = java_persisted_state state node
     \<or> persisted_state_step
           initial_configuration
           (java_messages state)
           (java_persisted_state state node)
           next_persisted_state)
    \<and> on_disk_state_wf next_persisted_state"
  assumes startup: "startup_persisted mem = None
                    \<or> startup_persisted mem = startup_persisted (java_memory state node)"
  assumes nonmaster: "java_started state node \<Longrightarrow> cond \<Longrightarrow> node_role mem \<noteq> Master_Eligible"
  assumes data: "java_started state node \<Longrightarrow> cond \<Longrightarrow> node_role mem = Data_Only \<Longrightarrow> completed_persisted_state mem = Some next_persisted_state"
  shows "copies_ok initial_configuration new_state"
proof (cases "java_running state node \<and> cond")
  case False
  have "java_persist state node cond mem next_persisted_state = state" using False by (auto simp: java_persist_def)
  with eq have "new_state = state" by simp
  then show ?thesis using copies by simp
next
  case True
  then have started: "java_started state node" and cond: cond by simp_all
  have persist: "new_state = java_set state node next_persisted_state mem"
    using True eq by (simp add: java_persist_def)
  have startup_ok: "\<And>startup_term startup_position. startup_persisted mem = Some (startup_term, startup_position) \<Longrightarrow>
      published_position (java_messages state) startup_position"
  proof -
    fix startup_term startup_position
    assume some: "startup_persisted mem = Some (startup_term, startup_position)"
    with startup have "startup_persisted (java_memory state node) = Some (startup_term, startup_position)" by auto
    then show "published_position (java_messages state) startup_position"
      using copies started unfolding copies_ok_def by blast
  qed
  have data_ok: "node_role mem = Data_Only \<Longrightarrow> completed_persisted_state mem = Some next_persisted_state"
    using data[OF started cond] .
  show ?thesis using step[OF started cond] nonmaster[OF started cond] unfolding persist
    by (intro copies_ok_next[where node = node and next_persisted_state = next_persisted_state])
       (auto simp: running_persisted_state_def data_ok split: if_splits intro: startup_ok)
qed

lemma master_persisted_state_eq:
  assumes "java_started state node" "node_role (java_memory state node) = Master_Eligible"
  shows "java_persisted_state state node = persisted_state_of (java_memory state node)"
  by (rule linkedD(5)[OF link started_alive[OF assms(1)] assms(2)])

lemma master_node_link:
  assumes "java_started state node" "node_role (java_memory state node) = Master_Eligible"
  shows "node_link initial_configuration abstract_state node (java_memory state node)"
  by (rule linkedD(1)[OF link started_alive[OF assms(1)] assms(2)])

lemma master_tip_term_le:
  assumes "java_started state node" "node_role (java_memory state node) = Master_Eligible"
  shows "position_term (last_accepted_position (java_memory state node)) \<le> current_term (java_memory state node)"
proof -
  have nl: "node_link initial_configuration abstract_state node (java_memory state node)"
    by (rule master_node_link[OF assms])
  have tip: "last_accepted_position (java_memory state node)
             = position_of_tip_of (publications_accepted abstract_state node)"
    by (rule node_linkD(4)[OF nl])
  have "position_term (last_accepted_position (java_memory state node))
        = term_of_tip_of (publications_accepted abstract_state node)"
    using arg_cong[where f = position_term, OF tip] by simp
  then show ?thesis
    using single_state.accepted_term_current[OF single_state.accepted_term_current_invariant[OF reach], of node]
          node_linkD(1)[OF nl]
    by simp
qed

text \<open>
  The writes that bootstrap a node, vote, accept a publication and apply a commit are legitimate steps of the
  persisted state, whatever the role of the node.
\<close>

lemma target_set_initial:
  assumes contract: "action_contract
                         initial_configuration
                         state
                         (Java_CoordinationState_setInitialState
                              node
                              initial_position
                              new_value
                              initial_accepted
                              initial_committed)"
  shows "ahead_ok
             initial_configuration
             (java_messages state)
             (java_persisted_state state node)
             (java_persisted_state (java_call state (Java_CoordinationState_setInitialState
                                                         node
                                                         initial_position
                                                         new_value
                                                         initial_accepted
                                                         initial_committed)) node)
         \<and> on_disk_state_wf (java_persisted_state (java_call state (Java_CoordinationState_setInitialState
                                                                        node
                                                                        initial_position
                                                                        new_value
                                                                        initial_accepted
                                                                        initial_committed)) node)"
proof -
  let ?memory = "java_memory state node"
  let ?new_memory = "?memory\<lparr>
    last_accepted_position       := initial_position,
    last_accepted_value          := new_value,
    last_accepted_configuration  := initial_accepted,
    last_committed_configuration := initial_committed
  \<rparr>"
  from contract have facts: "node_role ?memory = Master_Eligible" "initial_position = position_zero"
    "initial_accepted = initial_configuration"
    "initial_committed = initial_configuration" "new_value = initial_value"
    unfolding action_contract.simps Let_def by blast+
  have call: "java_call state (Java_CoordinationState_setInitialState
                                   node
                                   initial_position
                                   new_value
                                   initial_accepted
                                   initial_committed)
              =
               java_put state node (last_accepted_configuration ?memory = {}) ?new_memory {}"
    by simp
  show ?thesis unfolding call
  proof (rule java_put_target[where predicate = "\<lambda>persisted_state. ahead_ok
                                                                       initial_configuration
                                                                       (java_messages state)
                                                                       (java_persisted_state state node)
                                                                       persisted_state
                                                                   \<and> on_disk_state_wf persisted_state"])
    assume started: "java_started state node" and cond: "last_accepted_configuration ?memory = {}"
    have persisted_state_eq: "java_persisted_state state node = persisted_state_of ?memory" by (rule master_persisted_state_eq[OF started facts(1)])
    have memory_zero: "last_accepted_position ?memory = position_zero" by (rule empty_configuration_zero_position[OF facts(1) cond])
    let ?base = "(java_persisted_state state node)\<lparr>
      on_disk_value                   := initial_value,
      on_disk_accepted_configuration  := initial_configuration,
      on_disk_committed_configuration := initial_configuration
    \<rparr>"
    have base: "ahead_base
                    initial_configuration
                    (java_messages state)
                    (java_persisted_state state node) ?base"
      unfolding ahead_base_def
      by (rule disjI2, rule disjI2, rule disjI2, rule disjI1) (use persisted_state_eq cond facts memory_zero in \<open>simp add: persisted_state_of_def\<close>)
    have eq: "persisted_state_of ?new_memory = ?base\<lparr>on_disk_term := on_disk_term (java_persisted_state state node)\<rparr>"
      using persisted_state_eq facts memory_zero by (simp add: persisted_state_of_def)
    have "ahead_ok
              initial_configuration
              (java_messages state)
              (java_persisted_state state node)
              (persisted_state_of ?new_memory)"
      unfolding ahead_ok_def eq by (rule exI[of _ ?base], rule exI[of _ "on_disk_term (java_persisted_state state node)"]) (use base in simp)
    moreover have "on_disk_state_wf (persisted_state_of ?new_memory)" using facts by (simp add: on_disk_state_wf_def persisted_state_of_def)
    ultimately show "ahead_ok
                         initial_configuration
                         (java_messages state)
                         (java_persisted_state state node)
                         (persisted_state_of ?new_memory)
                     \<and> on_disk_state_wf (persisted_state_of ?new_memory)" by blast
  next
    show "ahead_ok
              initial_configuration
              (java_messages state)
              (java_persisted_state state node)
              (java_persisted_state state node)
          \<and> on_disk_state_wf (java_persisted_state state node)"
      using ahead_ok_persisted_state on_disk_state_wf_state by blast
  qed simp
qed

lemma target_start_join:
  shows "ahead_ok
             initial_configuration
             (java_messages state)
             (java_persisted_state state voter)
             (java_persisted_state (java_call state (Java_CoordinationState_handleStartJoin
                                                         voter
                                                         candidate
                                                         new_term)) voter)
         \<and> on_disk_state_wf (java_persisted_state (java_call state (Java_CoordinationState_handleStartJoin
                                                                        voter
                                                                        candidate
                                                                        new_term)) voter)"
proof -
  let ?voter_state = "java_memory state voter"
  let ?new_memory = "queue_term (?voter_state\<lparr>
    current_term                   := new_term,
    join_votes                     := {},
    election_won                   := False,
    last_published_version         := 0,
    last_published_configuration   := last_accepted_configuration ?voter_state,
    publish_votes                  := {},
    started_join_since_last_reboot := True
  \<rparr>)"
  have "\<exists>messages. java_call state (Java_CoordinationState_handleStartJoin voter candidate new_term)
                   = java_put state voter (current_term ?voter_state < new_term) ?new_memory messages"
    by (auto simp: Let_def)
  then obtain messages where call: "java_call state (Java_CoordinationState_handleStartJoin
                                                         voter
                                                         candidate
                                                         new_term)
                                    =
                                     java_put state voter (current_term ?voter_state < new_term) ?new_memory messages" by blast
  show ?thesis unfolding call
  proof (rule java_put_target[where predicate = "\<lambda>persisted_state. ahead_ok
                                                                       initial_configuration
                                                                       (java_messages state)
                                                                       (java_persisted_state state voter)
                                                                       persisted_state
                                                                   \<and> on_disk_state_wf persisted_state"])
    assume started: "java_started state voter" and cond: "current_term ?voter_state < new_term"
      and master: "node_role ?new_memory = Master_Eligible"
    have persisted_state_eq: "java_persisted_state state voter = persisted_state_of ?voter_state"
      by (rule master_persisted_state_eq[OF started]) (use master in simp)
    have eq: "persisted_state_of ?new_memory = (java_persisted_state state voter)\<lparr>on_disk_term := new_term\<rparr>"
      using persisted_state_eq by (simp add: persisted_state_of_def)
    have "ahead_ok
              initial_configuration
              (java_messages state)
              (java_persisted_state state voter)
              (persisted_state_of ?new_memory)"
      unfolding ahead_ok_def eq
      by (rule exI[of _ "java_persisted_state state voter"], rule exI[of _ new_term])
         (use cond persisted_state_eq in \<open>simp add: ahead_base_def persisted_state_of_def\<close>)
    moreover have "on_disk_state_wf (persisted_state_of ?new_memory)"
      unfolding eq by (rule on_disk_state_wf_term_up[OF on_disk_state_wf_state]) (use cond persisted_state_eq in \<open>simp add: persisted_state_of_def\<close>)
    ultimately show "ahead_ok
                         initial_configuration
                         (java_messages state)
                         (java_persisted_state state voter)
                         (persisted_state_of ?new_memory)
                     \<and> on_disk_state_wf (persisted_state_of ?new_memory)" by blast
  next
    show "ahead_ok
              initial_configuration
              (java_messages state)
              (java_persisted_state state voter)
              (java_persisted_state state voter)
          \<and> on_disk_state_wf (java_persisted_state state voter)"
      using ahead_ok_persisted_state on_disk_state_wf_state by blast
  qed simp
qed

lemma target_publish_request:
  assumes contract: "action_contract
                         initial_configuration
                         state
                         (Java_CoordinationState_handlePublishRequest node request new_value)"
  shows "ahead_ok
             initial_configuration
             (java_messages state)
             (java_persisted_state state node)
             (java_persisted_state (java_call state (Java_CoordinationState_handlePublishRequest
                                                         node
                                                         request
                                                         new_value)) node)
         \<and> on_disk_state_wf (java_persisted_state (java_call state (Java_CoordinationState_handlePublishRequest
                                                                        node
                                                                        request
                                                                        new_value)) node)"
proof -
  let ?memory = "java_memory state node"
  let ?new_memory = "queue_state (?memory\<lparr>
    last_accepted_position       := publication_position request,
    last_accepted_value          := new_value,
    last_accepted_configuration  := publication_config request,
    last_committed_configuration := publication_previous_config request
  \<rparr>)"
  let ?guard = "position_term (publication_position request) = current_term ?memory
                \<and> \<not> (position_term (publication_position request) = position_term (last_accepted_position ?memory)
                     \<and> position_version (publication_position request)
                       \<le> position_version (last_accepted_position ?memory))"
  from contract obtain sender where msg: "Publish_Msg
                                              sender
                                              (address_of state node)
                                              request
                                              new_value \<in> java_messages state"
    and config: "publication_config request \<subseteq> range ConfigNode"
    unfolding action_contract.simps by blast
  have nonstale: "publication_config request \<noteq> stale_config" using config by (auto simp: stale_config_def)
  have "\<exists>messages. java_call state (Java_CoordinationState_handlePublishRequest
                                        node
                                        request
                                        new_value)
                   =
                    java_put state node ?guard ?new_memory messages"
    by (auto simp: Let_def)
  then obtain messages where call: "java_call state (Java_CoordinationState_handlePublishRequest
                                                         node
                                                         request
                                                         new_value)
                                    =
                                     java_put state node ?guard ?new_memory messages" by blast
  have wire: "wire_link abstract_state (Publish_Msg sender (address_of state node) request new_value)"
    by (rule linkedD(3)[OF link msg])
  then obtain parent where sent: "request # parent \<in> publications_sent abstract_state" by auto
  have positive: "0 < position_term (publication_position request)"
    using publication_positive[OF single_state.empty_history_unpublished_invariant[OF reach]
                                  single_state.published_terms_positive_invariant[OF reach] sent]
    by simp
  show ?thesis unfolding call
  proof (rule java_put_target[where predicate = "\<lambda>persisted_state. ahead_ok
                                                                       initial_configuration
                                                                       (java_messages state)
                                                                       (java_persisted_state state node)
                                                                       persisted_state
                                                                   \<and> on_disk_state_wf persisted_state"])
    assume started: "java_started state node" and cond: ?guard
      and master: "node_role ?new_memory = Master_Eligible"
    have master_old: "node_role ?memory = Master_Eligible" using master by simp
    have persisted_state_eq: "java_persisted_state state node = persisted_state_of ?memory" by (rule master_persisted_state_eq[OF started master_old])
    have tip: "position_term (last_accepted_position ?memory) \<le> current_term ?memory"
      by (rule master_tip_term_le[OF started master_old])
    have less: "on_disk_position (java_persisted_state state node) < publication_position request"
      using cond tip persisted_state_eq unfolding position_less_iff by (simp add: persisted_state_of_def) arith
    let ?base = "\<lparr>
      on_disk_term                    = on_disk_term (java_persisted_state state node),
      on_disk_position                = publication_position request,
      on_disk_value                   = new_value,
      on_disk_accepted_configuration  = publication_config request,
      on_disk_committed_configuration = publication_previous_config request
    \<rparr>"
    have base: "ahead_base
                    initial_configuration
                    (java_messages state)
                    (java_persisted_state state node) ?base"
      unfolding ahead_base_def
      by (rule disjI2, rule disjI1, rule exI[of _ sender], rule exI[of _ "address_of state node"], rule exI[of _ request],
          rule exI[of _ new_value])
         (use msg cond persisted_state_eq less positive nonstale in \<open>simp add: persisted_state_of_def\<close>)
    have eq: "persisted_state_of ?new_memory = ?base" using persisted_state_eq by (simp add: persisted_state_of_def)
    have tq: "position_term (publication_position request) = current_term ?memory" by (rule conjunct1[OF cond])
    have "ahead_ok
              initial_configuration
              (java_messages state)
              (java_persisted_state state node)
              (persisted_state_of ?new_memory)"
      unfolding ahead_ok_def eq
      by (rule exI[of _ ?base], rule exI[of _ "on_disk_term (java_persisted_state state node)"]) (use base in simp)
    moreover have "on_disk_state_wf (persisted_state_of ?new_memory)" using nonstale tq by (simp add: on_disk_state_wf_def persisted_state_of_def)
    ultimately show "ahead_ok
                         initial_configuration
                         (java_messages state)
                         (java_persisted_state state node)
                         (persisted_state_of ?new_memory)
                     \<and> on_disk_state_wf (persisted_state_of ?new_memory)" by blast
  next
    show "ahead_ok
              initial_configuration
              (java_messages state)
              (java_persisted_state state node)
              (java_persisted_state state node)
          \<and> on_disk_state_wf (java_persisted_state state node)"
      using ahead_ok_persisted_state on_disk_state_wf_state by blast
  qed simp
qed

lemma target_commit:
  assumes contract: "action_contract
                         initial_configuration
                         state
                         (Java_CoordinationState_handleCommit node leader position)"
  assumes master: "node_role (java_memory state node) = Master_Eligible"
  shows "ahead_ok
             initial_configuration
             (java_messages state)
             (java_persisted_state state node)
             (java_persisted_state (java_call state (Java_CoordinationState_handleCommit
                                                         node
                                                         leader
                                                         position)) node)
         \<and> on_disk_state_wf (java_persisted_state (java_call state (Java_CoordinationState_handleCommit
                                                                        node
                                                                        leader
                                                                        position)) node)"
proof -
  let ?memory = "java_memory state node"
  let ?new_memory = "queue_state (?memory\<lparr>last_committed_configuration := last_accepted_configuration ?memory\<rparr>)"
  let ?accepted = "position_term position = current_term ?memory
                   \<and> position = last_accepted_position ?memory"
  from contract have msg: "Commit_Msg leader (address_of state node) position \<in> java_messages state"
    unfolding action_contract.simps Let_def by blast
  have call: "java_call state (Java_CoordinationState_handleCommit node leader position) = java_put state node ?accepted ?new_memory {}"
    using master by (cases "startup_persisted ?memory") (auto simp: Let_def split: prod.splits)
  show ?thesis unfolding call
  proof (rule java_put_target[where predicate = "\<lambda>persisted_state. ahead_ok
                                                                       initial_configuration
                                                                       (java_messages state)
                                                                       (java_persisted_state state node)
                                                                       persisted_state
                                                                   \<and> on_disk_state_wf persisted_state"])
    assume started: "java_started state node" and cond: ?accepted
      and master': "node_role ?new_memory = Master_Eligible"
    have persisted_state_eq: "java_persisted_state state node = persisted_state_of ?memory" by (rule master_persisted_state_eq[OF started master])
    have eq: "persisted_state_of ?new_memory = (java_persisted_state state node)\<lparr>on_disk_committed_configuration := on_disk_accepted_configuration (java_persisted_state state node)\<rparr>"
      using persisted_state_eq by (simp add: persisted_state_of_def)
    show "ahead_ok
              initial_configuration
              (java_messages state)
              (java_persisted_state state node)
              (persisted_state_of ?new_memory)
          \<and> on_disk_state_wf (persisted_state_of ?new_memory)"
    proof (cases "on_disk_committed_configuration (java_persisted_state state node) = on_disk_accepted_configuration (java_persisted_state state node)")
      case same: True
      have "persisted_state_of ?new_memory = java_persisted_state state node" using eq same by (cases "java_persisted_state state node") simp
      then show ?thesis using ahead_ok_persisted_state on_disk_state_wf_state by metis
    next
      case different: False
      have acc_nonempty: "on_disk_accepted_configuration (java_persisted_state state node) \<noteq> {}"
      proof
        assume empty: "on_disk_accepted_configuration (java_persisted_state state node) = {}"
        then have "last_accepted_configuration ?memory = {}" using persisted_state_eq by (simp add: persisted_state_of_def)
        from node_linkD(5)[OF master_node_link[OF started master] this]
        have "last_committed_configuration ?memory = {}" by blast
        then show False using different empty persisted_state_eq by (simp add: persisted_state_of_def)
      qed
      have acc_nonstale: "on_disk_accepted_configuration (java_persisted_state state node) \<noteq> stale_config"
      proof
        assume stale: "on_disk_accepted_configuration (java_persisted_state state node) = stale_config"
        have "on_disk_state_wf (java_persisted_state state node)" by (rule on_disk_state_wf_state)
        then have "on_disk_committed_configuration (java_persisted_state state node) = stale_config"
          using stale unfolding on_disk_state_wf_def by blast
        then show False using different stale by simp
      qed
      have c1: "position_term position = current_term ?memory" by (rule conjunct1[OF cond])
      have c2: "position = last_accepted_position ?memory" by (rule conjunct2[OF cond])
      let ?base = "(java_persisted_state state node)\<lparr>on_disk_committed_configuration := on_disk_accepted_configuration (java_persisted_state state node)\<rparr>"
      have base: "ahead_base
                      initial_configuration
                      (java_messages state)
                      (java_persisted_state state node) ?base"
        unfolding ahead_base_def
        by (rule disjI2, rule disjI2, rule disjI1, rule exI[of _ leader], rule exI[of _ "address_of state node"],
            rule exI[of _ position])
           (use msg c1 c2 persisted_state_eq acc_nonempty acc_nonstale in \<open>simp add: persisted_state_of_def\<close>)
      have "ahead_ok
                initial_configuration
                (java_messages state)
                (java_persisted_state state node)
                (persisted_state_of ?new_memory)"
        unfolding ahead_ok_def eq
        by (rule exI[of _ ?base], rule exI[of _ "on_disk_term (java_persisted_state state node)"]) (use base in simp)
      moreover have "on_disk_state_wf (persisted_state_of ?new_memory)" unfolding eq using on_disk_state_wf_state[of node] by (simp add: on_disk_state_wf_def)
      ultimately show ?thesis by blast
    qed
  next
    show "ahead_ok
              initial_configuration
              (java_messages state)
              (java_persisted_state state node)
              (java_persisted_state state node)
          \<and> on_disk_state_wf (java_persisted_state state node)"
      using ahead_ok_persisted_state on_disk_state_wf_state by blast
  qed simp
qed

lemma persisted_state_link_of:
  assumes "java_started state node" "node_role (java_memory state node) \<noteq> Master_Eligible"
  shows "persisted_state_link
             initial_configuration
             abstract_state
             node
             (java_memory state node)
             (java_persisted_state state node)"
  by (rule linkedD(8)[OF link started_alive[OF assms(1)] assms(2)])

lemma copies_ok_put_unchanged:
  assumes eq: "new_state = java_put state node cond mem msgs"
  assumes role: "node_role mem = node_role (java_memory state node)"
  assumes persisted_state: "node_role (java_memory state node) = Master_Eligible \<Longrightarrow> persisted_state_of mem = persisted_state_of (java_memory state node)"
  assumes startup: "startup_persisted mem = startup_persisted (java_memory state node)"
  assumes completed: "completed_persisted_state mem = completed_persisted_state (java_memory state node)"
  shows "copies_ok initial_configuration new_state"
proof (rule copies_ok_put[OF eq])
  assume started: "java_started state node"
  have "java_persisted_state new_state node = java_persisted_state state node"
    unfolding eq
  proof (rule java_put_target[where predicate = "\<lambda>persisted_state. persisted_state = java_persisted_state state node"])
    assume "java_started state node" "cond" "node_role mem = Master_Eligible"
    then show "persisted_state_of mem = java_persisted_state state node"
      using master_persisted_state_eq role persisted_state by simp
  qed (simp_all add: role completed)
  then show "(java_persisted_state new_state node = java_persisted_state state node
              \<or> persisted_state_step
                    initial_configuration
                    (java_messages state)
                    (java_persisted_state state node)
                    (java_persisted_state new_state node))
             \<and> on_disk_state_wf (java_persisted_state new_state node)"
    using on_disk_state_wf_state by simp
next
  show "startup_persisted mem = None
        \<or> startup_persisted mem = startup_persisted (java_memory state node)"
    using startup by simp
qed

lemma copies_ok_set_initial:
  assumes contract: "action_contract
                         initial_configuration
                         state
                         (Java_CoordinationState_setInitialState
                              node
                              initial_position
                              new_value
                              initial_accepted
                              initial_committed)"
  shows "copies_ok initial_configuration
           (java_call state (Java_CoordinationState_setInitialState
                                 node
                                 initial_position
                                 new_value
                                 initial_accepted
                                 initial_committed))"
proof (rule copies_ok_put[where node = node and cond = "last_accepted_configuration (java_memory state node) = {}"
                            and mem = "(java_memory state node)\<lparr>
                              last_accepted_position       := initial_position,
                              last_accepted_value          := new_value,
                              last_accepted_configuration  := initial_accepted,
                              last_committed_configuration := initial_committed
                            \<rparr>"
                            and msgs = "{}"])
  show "java_call state (Java_CoordinationState_setInitialState
                             node
                             initial_position
                             new_value
                             initial_accepted
                             initial_committed)
        =
         java_put
             state
             node
             (last_accepted_configuration (java_memory state node) = {})
             ((java_memory state node)\<lparr>
               last_accepted_position       := initial_position,
               last_accepted_value          := new_value,
               last_accepted_configuration  := initial_accepted,
               last_committed_configuration := initial_committed
             \<rparr>)
             {}"
    by simp
next
  assume "java_started state node"
  show "(java_persisted_state (java_call state (Java_CoordinationState_setInitialState
                                                    node
                                                    initial_position
                                                    new_value
                                                    initial_accepted
                                                    initial_committed)) node
         =
          java_persisted_state state node
         \<or> persisted_state_step
               initial_configuration
               (java_messages state)
               (java_persisted_state state node)
               (java_persisted_state (java_call state (Java_CoordinationState_setInitialState
                                                           node
                                                           initial_position
                                                           new_value
                                                           initial_accepted
                                                           initial_committed)) node))
        \<and> on_disk_state_wf (java_persisted_state (java_call state (Java_CoordinationState_setInitialState
                                                                       node
                                                                       initial_position
                                                                       new_value
                                                                       initial_accepted
                                                                       initial_committed)) node)"
    using target_set_initial[OF contract] persisted_state_step_ahead_ok by blast
next
  show "startup_persisted ((java_memory state node)\<lparr>
    last_accepted_position       := initial_position,
    last_accepted_value          := new_value,
    last_accepted_configuration  := initial_accepted,
    last_committed_configuration := initial_committed
  \<rparr>) = None
        \<or> startup_persisted ((java_memory state node)\<lparr>
          last_accepted_position       := initial_position,
          last_accepted_value          := new_value,
          last_accepted_configuration  := initial_accepted,
          last_committed_configuration := initial_committed
        \<rparr>) = startup_persisted (java_memory state node)"
    by simp
qed

lemma copies_ok_start_join:
  shows "copies_ok initial_configuration (java_call state (Java_CoordinationState_handleStartJoin
                                                               voter
                                                               candidate
                                                               new_term))"
proof (rule copies_ok_put[where node = voter])
  show "java_call state (Java_CoordinationState_handleStartJoin voter candidate new_term)
        = java_put
              state
              voter
              (current_term (java_memory state voter) < new_term)
              (queue_term ((java_memory state voter)\<lparr>
                current_term                   := new_term,
                join_votes                     := {},
                election_won                   := False,
                last_published_version         := 0,
                last_published_configuration   := last_accepted_configuration (java_memory state voter),
                publish_votes                  := {},
                started_join_since_last_reboot := True
              \<rparr>))
              {Join_Msg
                   voter
                   (node_role (java_memory state voter))
                   candidate
                   new_term
                   (last_accepted_position (java_memory state voter))}"
    by (simp add: Let_def)
next
  assume "java_started state voter"
  show "(java_persisted_state (java_call state (Java_CoordinationState_handleStartJoin
                                                    voter
                                                    candidate
                                                    new_term)) voter
         =
          java_persisted_state state voter
         \<or> persisted_state_step
               initial_configuration
               (java_messages state)
               (java_persisted_state state voter)
               (java_persisted_state (java_call state (Java_CoordinationState_handleStartJoin
                                                           voter
                                                           candidate
                                                           new_term)) voter))
        \<and> on_disk_state_wf (java_persisted_state (java_call state (Java_CoordinationState_handleStartJoin
                                                                       voter
                                                                       candidate
                                                                       new_term)) voter)"
    using target_start_join persisted_state_step_ahead_ok by blast
next
  show "startup_persisted (queue_term ((java_memory state voter)\<lparr>
    current_term                   := new_term,
    join_votes                     := {},
    election_won                   := False,
    last_published_version         := 0,
    last_published_configuration   := last_accepted_configuration (java_memory state voter),
    publish_votes                  := {},
    started_join_since_last_reboot := True
  \<rparr>)) = None
        \<or> startup_persisted (queue_term ((java_memory state voter)\<lparr>
          current_term                   := new_term,
          join_votes                     := {},
          election_won                   := False,
          last_published_version         := 0,
          last_published_configuration   := last_accepted_configuration (java_memory state voter),
          publish_votes                  := {},
          started_join_since_last_reboot := True
        \<rparr>)) = startup_persisted (java_memory state voter)"
    by simp
qed

lemma copies_ok_publish_request:
  assumes contract: "action_contract
                         initial_configuration
                         state
                         (Java_CoordinationState_handlePublishRequest node request new_value)"
  shows "copies_ok initial_configuration (java_call state (Java_CoordinationState_handlePublishRequest
                                                               node
                                                               request
                                                               new_value))"
proof -
  let ?memory = "queue_state ((java_memory state node)\<lparr>
    last_accepted_position       := publication_position request,
    last_accepted_value          := new_value,
    last_accepted_configuration  := publication_config request,
    last_committed_configuration := publication_previous_config request
  \<rparr>)"
  have call: "java_call state (Java_CoordinationState_handlePublishRequest node request new_value)
              = java_put
                    state
                    node
                    (position_term (publication_position request) = current_term (java_memory state node)
                     \<and> \<not> (position_term (publication_position request)
                           = position_term (last_accepted_position (java_memory state node))
                          \<and> position_version (publication_position request)
                            \<le> position_version (last_accepted_position (java_memory state node))))
                  ?memory
                  {Response_Msg
                       node
                       (node_role (java_memory state node))
                       sender
                       (publication_position request)
                   | sender. Publish_Msg sender (address_of state node) request new_value \<in> java_messages state
                     \<and> address_node sender = publication_owner request}"
    by (simp add: Let_def)
  have startup_memory: "startup_persisted ?memory = startup_persisted (java_memory state node)" by simp
  show ?thesis
  proof (rule copies_ok_put[OF call])
    assume "java_started state node"
    show "(java_persisted_state (java_call state (Java_CoordinationState_handlePublishRequest
                                                      node
                                                      request
                                                      new_value)) node
           =
            java_persisted_state state node
           \<or> persisted_state_step
                 initial_configuration
                 (java_messages state)
                 (java_persisted_state state node)
                 (java_persisted_state (java_call state (Java_CoordinationState_handlePublishRequest
                                                             node
                                                             request
                                                             new_value)) node))
          \<and> on_disk_state_wf (java_persisted_state (java_call state (Java_CoordinationState_handlePublishRequest
                                                                         node
                                                                         request
                                                                         new_value)) node)"
      using target_publish_request[OF contract] persisted_state_step_ahead_ok by blast
  next
    show "startup_persisted ?memory = None
          \<or> startup_persisted ?memory = startup_persisted (java_memory state node)"
      using startup_memory by simp
  qed
qed

lemma copies_ok_commit:
  assumes contract: "action_contract
                         initial_configuration
                         state
                         (Java_CoordinationState_handleCommit node leader position)"
  shows "copies_ok initial_configuration (java_call state (Java_CoordinationState_handleCommit
                                                               node
                                                               leader
                                                               position))"
proof -
  let ?memory = "java_memory state node"
  let ?new_memory = "queue_state (?memory\<lparr>last_committed_configuration := last_accepted_configuration ?memory\<rparr>)"
  let ?accepted = "position_term position = current_term ?memory
                   \<and> position = last_accepted_position ?memory"
  have put_unchanged_persisted_state:
    "node_role ?memory \<noteq> Master_Eligible \<Longrightarrow>
     copies_ok initial_configuration (java_put state node ?accepted ?new_memory {})"
    by (rule copies_ok_put_unchanged[OF refl]) (simp_all add: persisted_state_of_def)
  show ?thesis
  proof (cases "node_role ?memory = Master_Eligible")
    case master: True
    have call: "java_call state (Java_CoordinationState_handleCommit node leader position) = java_put state node ?accepted ?new_memory {}"
      using master by (cases "startup_persisted ?memory") (auto simp: Let_def split: prod.splits)
    show ?thesis
    proof (rule copies_ok_put[OF call])
      assume "java_started state node"
      show "(java_persisted_state (java_call state (Java_CoordinationState_handleCommit
                                                        node
                                                        leader
                                                        position)) node
             =
              java_persisted_state state node
             \<or> persisted_state_step
                   initial_configuration
                   (java_messages state)
                   (java_persisted_state state node)
                   (java_persisted_state (java_call state (Java_CoordinationState_handleCommit
                                                               node
                                                               leader
                                                               position)) node))
            \<and> on_disk_state_wf (java_persisted_state (java_call state (Java_CoordinationState_handleCommit
                                                                           node
                                                                           leader
                                                                           position)) node)"
        using target_commit[OF contract master] persisted_state_step_ahead_ok by blast
    next
      show "startup_persisted ?new_memory = None
            \<or> startup_persisted ?new_memory = startup_persisted ?memory"
        by simp
    qed
  next
    case nonmaster: False
    show ?thesis
    proof (cases "startup_persisted ?memory")
      case None
      then have "java_call state (Java_CoordinationState_handleCommit node leader position) = java_put state node ?accepted ?new_memory {}"
        by (simp add: Let_def)
      then show ?thesis using put_unchanged_persisted_state[OF nonmaster] by simp
    next
      case (Some startup)
      then obtain startup_term startup_position where startup: "startup_persisted ?memory = Some (startup_term, startup_position)"
        by (cases startup) simp
      show ?thesis
      proof (cases "node_role ?memory = Coordinating_Only")
        case coordinating: False
        have "java_call state (Java_CoordinationState_handleCommit node leader position) = java_put state node ?accepted ?new_memory {}"
          using startup coordinating by (simp add: Let_def)
        then show ?thesis using put_unchanged_persisted_state[OF nonmaster] by simp
      next
        case coordinating: True
        have call: "java_call state (Java_CoordinationState_handleCommit node leader position)
                    = java_persist state node ?accepted (?new_memory\<lparr>startup_persisted := None\<rparr>)
                        (replaced_on_disk_state startup_term startup_position)"
          using startup coordinating by (simp add: Let_def)
        show ?thesis
        proof (rule copies_ok_persist[OF call])
          assume started: "java_started state node" and "?accepted"
          have link_persisted_state: "persisted_state_link initial_configuration abstract_state node ?memory (java_persisted_state state node)"
            by (rule persisted_state_link_of[OF started nonmaster])
          then have bounds: "on_disk_term (java_persisted_state state node) \<le> startup_term"
            "on_disk_position (java_persisted_state state node) \<le> startup_position"
            "position_term startup_position \<le> on_disk_term (java_persisted_state state node)"
            using coordinating startup unfolding persisted_state_link_def by simp_all
          have wf_term: "position_term startup_position \<le> startup_term"
            using bounds(3,1) by (rule order_trans)
          have "stale_step (java_persisted_state state node) (replaced_on_disk_state startup_term startup_position)"
            unfolding stale_step_def replaced_on_disk_state_def using bounds wf_term by simp
          then show "(replaced_on_disk_state startup_term startup_position = java_persisted_state state node
                      \<or> persisted_state_step
                            initial_configuration
                            (java_messages state)
                            (java_persisted_state state node)
                            (replaced_on_disk_state startup_term startup_position))
                     \<and> on_disk_state_wf (replaced_on_disk_state startup_term startup_position)"
            using wf_term unfolding persisted_state_step_def on_disk_state_wf_def replaced_on_disk_state_def by simp
        next
          show "startup_persisted (?new_memory\<lparr>startup_persisted := None\<rparr>) = None
                \<or> startup_persisted (?new_memory\<lparr>startup_persisted := None\<rparr>) = startup_persisted ?memory"
            by simp
        next
          show "java_started state node \<Longrightarrow> ?accepted \<Longrightarrow> node_role (?new_memory\<lparr>startup_persisted := None\<rparr>) \<noteq> Master_Eligible"
            using coordinating by (simp add: queue_state_def)
        qed (use coordinating in \<open>simp add: queue_state_def\<close>)
      qed
    qed
  qed
qed

lemma copies_ok_join:
  "copies_ok initial_configuration (java_call state (Java_CoordinationState_handleJoin
                                                         voter
                                                         voter_role
                                                         candidate
                                                         join_term
                                                         voter_position))"
  unfolding java_call.simps Let_def
  by (rule copies_ok_put_unchanged[OF refl]) (simp_all add: persisted_state_of_def)

lemma copies_ok_client_value:
  "copies_ok initial_configuration
     (java_call state (Java_CoordinationState_handleClientValue
                           leader
                           new_term
                           version
                           new_value
                           new_config
                           previous_config))"
  unfolding java_call.simps Let_def
  by (rule copies_ok_put_unchanged[OF refl]) (simp_all add: persisted_state_of_def)

lemma copies_ok_publish_response:
  "copies_ok initial_configuration (java_call state (Java_CoordinationState_handlePublishResponse
                                                         voter
                                                         voter_role
                                                         leader
                                                         position))"
  unfolding java_call.simps Let_def
  by (rule copies_ok_put_unchanged[OF refl]) (simp_all add: persisted_state_of_def)

lemma copies_ok_claim: "copies_ok initial_configuration (java_call state (Java_AsyncPersistedState_doRun_claim node))"
  unfolding java_call.simps Let_def
  by (rule copies_ok_put_unchanged[OF refl]) (simp_all add: persisted_state_of_def)

lemma copies_ok_persist_term: "copies_ok initial_configuration (java_call state (Java_AsyncPersistedState_doRun_setCurrentTerm node))"
proof -
  let ?memory = "java_memory state node"
  let ?new_memory = "?memory\<lparr>
    claimed_term              := None,
    completed_persisted_state := Some ((java_persisted_state state node)\<lparr>on_disk_term := the (claimed_term ?memory)\<rparr>)
  \<rparr>"
  have call: "java_call state (Java_AsyncPersistedState_doRun_setCurrentTerm node)
              = java_persist
                    state
                    node
                    (node_role ?memory = Data_Only \<and> claimed_term ?memory \<noteq> None)
                    (?new_memory)
                    ((java_persisted_state state node)\<lparr>on_disk_term := the (claimed_term ?memory)\<rparr>)"
    by (simp add: Let_def)
  show ?thesis
  proof (rule copies_ok_persist[OF call])
    assume started: "java_started state node" and cond: "node_role ?memory = Data_Only
                                                         \<and> claimed_term ?memory \<noteq> None"
    then obtain claimed where claimed: "claimed_term ?memory = Some claimed" by auto
    have "persisted_state_link initial_configuration abstract_state node ?memory (java_persisted_state state node)"
      by (rule persisted_state_link_of[OF started]) (use cond in simp)
    then have claimed_le: "on_disk_term (java_persisted_state state node) \<le> claimed"
      using cond claimed unfolding persisted_state_link_def claimed_term_link_def by simp
    have wf_claimed: "on_disk_state_wf ((java_persisted_state state node)\<lparr>on_disk_term := claimed\<rparr>)"
      using on_disk_state_wf_state[of node] claimed_le unfolding on_disk_state_wf_def by (auto intro: order_trans)
    from claimed_le have "ahead_ok
                              initial_configuration
                              (java_messages state)
                              (java_persisted_state state node)
                              ((java_persisted_state state node)\<lparr>on_disk_term := claimed\<rparr>)"
      unfolding ahead_ok_def
      by (intro exI[of _ "java_persisted_state state node"] exI[of _ claimed] conjI) (simp_all add: ahead_base_def)
    then show "((java_persisted_state state node)\<lparr>on_disk_term := the (claimed_term ?memory)\<rparr> = java_persisted_state state node
                \<or> persisted_state_step
                      initial_configuration
                      (java_messages state)
                      (java_persisted_state state node)
                      ((java_persisted_state state node)\<lparr>on_disk_term := the (claimed_term ?memory)\<rparr>))
               \<and> on_disk_state_wf ((java_persisted_state state node)\<lparr>on_disk_term := the (claimed_term ?memory)\<rparr>)"
      using claimed persisted_state_step_ahead_ok wf_claimed by simp
  next
    show "startup_persisted (?new_memory) = None
          \<or> startup_persisted (?new_memory) = startup_persisted ?memory"
      by simp
  next
    show "java_started state node \<Longrightarrow>
          node_role ?memory = Data_Only \<and> claimed_term ?memory \<noteq> None \<Longrightarrow>
          node_role (?new_memory) \<noteq> Master_Eligible"
      by simp
  qed simp
qed

lemma copies_ok_persist_state: "copies_ok initial_configuration (java_call state (Java_AsyncPersistedState_doRun_setLastAcceptedState node))"
proof -
  let ?memory = "java_memory state node"
  let ?new_memory = "?memory\<lparr>
    claimed_state             := None,
    completed_persisted_state := Some ((java_persisted_state state node)\<lparr>
      on_disk_position                := fst (the (claimed_state ?memory)),
      on_disk_value                   := snd (the (claimed_state ?memory)),
      on_disk_accepted_configuration  := stale_config,
      on_disk_committed_configuration := stale_config
    \<rparr>)
  \<rparr>"
  have call: "java_call state (Java_AsyncPersistedState_doRun_setLastAcceptedState node)
              = java_persist
                    state
                    node
                    (node_role ?memory = Data_Only
                     \<and> claimed_term ?memory = None
                     \<and> claimed_state ?memory \<noteq> None)
                    (?new_memory)
                    ((java_persisted_state state node)\<lparr>
                      on_disk_position                := fst (the (claimed_state ?memory)),
                      on_disk_value                   := snd (the (claimed_state ?memory)),
                      on_disk_accepted_configuration  := stale_config,
                      on_disk_committed_configuration := stale_config
                    \<rparr>)"
    by (simp add: Let_def)
  show ?thesis
  proof (rule copies_ok_persist[OF call])
    assume started: "java_started state node"
      and cond: "node_role ?memory = Data_Only
                 \<and> claimed_term ?memory = None
                 \<and> claimed_state ?memory \<noteq> None"
    then obtain claimed_position claimed_value where claimed: "claimed_state ?memory = Some (claimed_position, claimed_value)"
      by auto
    have "persisted_state_link initial_configuration abstract_state node ?memory (java_persisted_state state node)"
      by (rule persisted_state_link_of[OF started]) (use cond in simp)
    then have claim_facts: "on_disk_position (java_persisted_state state node) \<le> claimed_position"
      "position_term claimed_position \<le> on_disk_term (java_persisted_state state node)"
      using cond claimed unfolding persisted_state_link_def claimed_state_link_def by simp_all
    then have "stale_step (java_persisted_state state node)
                 ((java_persisted_state state node)\<lparr>
                   on_disk_position                := claimed_position,
                   on_disk_value                   := claimed_value,
                   on_disk_accepted_configuration  := stale_config,
                   on_disk_committed_configuration := stale_config
                 \<rparr>)"
      using claim_facts unfolding stale_step_def by simp
    then show "(((java_persisted_state state node)\<lparr>
      on_disk_position                := fst (the (claimed_state ?memory)),
      on_disk_value                   := snd (the (claimed_state ?memory)),
      on_disk_accepted_configuration  := stale_config,
      on_disk_committed_configuration := stale_config
    \<rparr>) = java_persisted_state state node
                \<or> persisted_state_step
                      initial_configuration
                      (java_messages state)
                      (java_persisted_state state node)
                      ((java_persisted_state state node)\<lparr>
                        on_disk_position                := fst (the (claimed_state ?memory)),
                        on_disk_value                   := snd (the (claimed_state ?memory)),
                        on_disk_accepted_configuration  := stale_config,
                        on_disk_committed_configuration := stale_config
                      \<rparr>))
               \<and> on_disk_state_wf ((java_persisted_state state node)\<lparr>
                 on_disk_position                := fst (the (claimed_state ?memory)),
                 on_disk_value                   := snd (the (claimed_state ?memory)),
                 on_disk_accepted_configuration  := stale_config,
                 on_disk_committed_configuration := stale_config
               \<rparr>)"
      using claimed claim_facts unfolding persisted_state_step_def on_disk_state_wf_def by simp
  next
    show "startup_persisted (?new_memory) = None
          \<or> startup_persisted (?new_memory) = startup_persisted ?memory"
      by simp
  next
    show "java_started state node \<Longrightarrow>
          node_role ?memory = Data_Only \<and> claimed_term ?memory = None \<and> claimed_state ?memory \<noteq> None \<Longrightarrow>
          node_role (?new_memory) \<noteq> Master_Eligible"
      by simp
  qed simp
qed

lemma decommission_simps:
  "java_started (state\<lparr>java_node := (java_node state)(node := Decommissioned)\<rparr>) other
   = (other \<noteq> node \<and> java_started state other)"
  "other \<noteq> node \<Longrightarrow> java_persisted_state (state\<lparr>java_node := (java_node state)(node := Decommissioned)\<rparr>) other = java_persisted_state state other"
  "java_copies (state\<lparr>java_node := (java_node state)(node := Decommissioned)\<rparr>) other
   = (if other = node then (\<lambda>_. None) else java_copies state other)"
  "java_messages (state\<lparr>java_node := (java_node state)(node := Decommissioned)\<rparr>) = java_messages state"
  "other \<noteq> node \<Longrightarrow>
    java_memory (state\<lparr>java_node := (java_node state)(node := Decommissioned)\<rparr>) other = java_memory state other"
  by (simp_all add: java_started_def java_persisted_state_def java_copies_def java_memory_def)

lemma copies_ok_decommission: "copies_ok initial_configuration (java_call state (Java_Decommission node))"
  using copies unfolding copies_ok_def java_call.simps
  by (auto simp: decommission_simps split: if_splits)

lemma start_wf_published:
  assumes contract: "start_target initial_configuration state node read_state"
  shows "on_disk_state_wf read_state" "published_position (java_messages state) (on_disk_position read_state)"
proof -
  show "on_disk_state_wf read_state"
  proof (cases "java_started state node")
    case True
    from contract True have "ahead_ok
                                 initial_configuration
                                 (java_messages state)
                                 (java_persisted_state state node)
                                 read_state"
      unfolding start_target_def by blast
    then show ?thesis using on_disk_state_wf_persisted_state_step[OF on_disk_state_wf_state persisted_state_step_ahead_ok] by blast
  next
    case False
    with contract have "read_state = no_on_disk_state" unfolding start_target_def by blast
    then show ?thesis by (simp add: on_disk_state_wf_def no_on_disk_state_def)
  qed
  show "published_position (java_messages state) (on_disk_position read_state)"
  proof (cases "java_started state node")
    case True
    from contract True have "ahead_ok
                                 initial_configuration
                                 (java_messages state)
                                 (java_persisted_state state node)
                                 read_state"
      unfolding start_target_def by blast
    moreover have "published_position (java_messages state) (on_disk_position (java_persisted_state state node))"
      using published True unfolding values_published_def held_pair_def
      by (auto dest: published_pair_position)
    ultimately show ?thesis by (rule ahead_ok_published_position)
  next
    case False
    with contract have "read_state = no_on_disk_state" unfolding start_target_def by blast
    then show ?thesis by (simp add: no_on_disk_state_def published_position_def)
  qed
qed

text \<open>
  The state that a start returns in: the node has the on-disk state that it read, and its paths hold what they held, because the
  start itself writes nothing: a start that writes does so in the steps that come before it returns.
\<close>

lemma copies_ok_start:
  assumes contract: "action_contract
                         initial_configuration
                         state
                         (Java_GatewayMetaState_start node new_role paths read_state)"
  assumes alive: "\<not> java_decommissioned state node"
  shows "copies_ok initial_configuration (java_start
                                              state
                                              node
                                              (if new_role = Coordinating_Only then java_persisted_state state node else read_state)
                                              ((memory_of_persisted_state new_role read_state)\<lparr>ephemeral_id := ephemeral\<rparr>)
                                              paths
                                              recorded)"
proof -
  let ?new_memory = "(memory_of_persisted_state new_role read_state)\<lparr>ephemeral_id := ephemeral\<rparr>"
  have target: "start_target initial_configuration state node read_state" using contract by simp
  have reads: "java_started state node \<Longrightarrow>
      ahead_ok
          initial_configuration
          (java_messages state)
          (java_persisted_state state node)
          read_state"
    using target unfolding start_target_def by blast
  have wf: "on_disk_state_wf read_state" and published_old: "published_position (java_messages state) (on_disk_position read_state)"
    using start_wf_published[OF target] by simp_all
  have startup_ok: "\<And>startup_term startup_position.
      startup_persisted ?new_memory = Some (startup_term, startup_position) \<Longrightarrow>
      published_position (java_messages state) startup_position"
    using published_old by (auto simp: memory_of_persisted_state_def split: if_splits)
  show ?thesis
  proof (cases "new_role = Coordinating_Only")
    case True
    show ?thesis
      by (rule copies_ok_next[where node = node and next_persisted_state = "java_persisted_state state node"])
         (use on_disk_state_wf_state[of node] startup_ok True in \<open>simp_all\<close>)
  next
    case False
    show ?thesis
      by (rule copies_ok_next[where node = node and next_persisted_state = read_state])
         (use reads wf persisted_state_step_ahead_ok published_old startup_ok False in \<open>simp_all\<close>)
  qed
qed

lemma copies_ok_restart:
  assumes contract: "action_contract
                         initial_configuration
                         state
                         (Java_GatewayMetaState_start node new_role paths read_state)"
  shows "copies_ok initial_configuration (java_call state (Java_GatewayMetaState_start
                                                               node
                                                               new_role
                                                               paths
                                                               read_state))"
proof (cases "java_decommissioned state node")
  case True
  then show ?thesis using copies by simp
next
  case alive: False
  have base: "copies_ok initial_configuration
                  (java_start
                       state
                       node
                       (if new_role = Coordinating_Only then java_persisted_state state node else read_state)
                       ((memory_of_persisted_state new_role read_state)\<lparr>ephemeral_id := Suc (java_ephemeral_id state node)\<rparr>)
                       paths
                       (if new_role = Coordinating_Only then java_recorded state node else paths))"
    by (rule copies_ok_start[OF contract alive])
  have call: "java_call state (Java_GatewayMetaState_start node new_role paths read_state)
              = java_with_guarantee
                  (java_start
                       state
                       node
                       (if new_role = Coordinating_Only then java_persisted_state state node else read_state)
                       ((memory_of_persisted_state new_role read_state)\<lparr>ephemeral_id := Suc (java_ephemeral_id state node)\<rparr>)
                       paths
                       (if new_role = Coordinating_Only then java_recorded state node else paths))
                  node"
    using alive by simp
  show ?thesis
  proof (cases rule: java_with_guarantee_start_cases[of state node new_role read_state "Suc (java_ephemeral_id state node)" paths])
    case same
    then show ?thesis unfolding call using base by simp
  next
    case rise
    show ?thesis unfolding call by (rule copies_ok_rise[OF base]) (use rise in simp_all)
  qed
qed

lemma copies_ok_complete:
  assumes contract: "action_contract
                         initial_configuration
                         state
                         (Java_GatewayMetaState_start node new_role paths read_state)"
  assumes alive: "\<not> java_decommissioned state node"
  shows "copies_ok initial_configuration (java_complete state (Java_GatewayMetaState_start
                                                                   node
                                                                   new_role
                                                                   paths
                                                                   read_state))"
  using copies_ok_start[OF contract alive] by (simp add: java_complete_start)

lemma target_commit_any:
  assumes contract: "action_contract
                         initial_configuration
                         state
                         (Java_CoordinationState_handleCommit node leader position)"
  shows "ahead_ok
             initial_configuration
             (java_messages state)
             (java_persisted_state state node)
             (java_persisted_state (java_call state (Java_CoordinationState_handleCommit
                                                         node
                                                         leader
                                                         position)) node)
         \<and> on_disk_state_wf (java_persisted_state (java_call state (Java_CoordinationState_handleCommit
                                                                        node
                                                                        leader
                                                                        position)) node)"
proof (cases "node_role (java_memory state node) = Master_Eligible")
  case True
  then show ?thesis by (rule target_commit[OF contract])
next
  case nonmaster: False
  let ?memory = "java_memory state node"
  let ?new_memory = "queue_state (?memory\<lparr>last_committed_configuration := last_accepted_configuration ?memory\<rparr>)"
  let ?accepted = "position_term position = current_term ?memory
                   \<and> position = last_accepted_position ?memory"
  have unchanged: "\<And>call. call = java_put state node ?accepted ?new_memory {} \<Longrightarrow>
      ahead_ok
          initial_configuration
          (java_messages state)
          (java_persisted_state state node)
          (java_persisted_state call node)
      \<and> on_disk_state_wf (java_persisted_state call node)"
  proof -
    fix call assume eq_call: "call = java_put state node ?accepted ?new_memory {}"
    have "java_persisted_state call node = java_persisted_state state node"
      unfolding eq_call
      by (rule java_put_target[where predicate = "\<lambda>persisted_state. persisted_state = java_persisted_state state node"]) (use nonmaster in simp_all)
    then show "ahead_ok
                   initial_configuration
                   (java_messages state)
                   (java_persisted_state state node)
                   (java_persisted_state call node)
               \<and> on_disk_state_wf (java_persisted_state call node)"
      using ahead_ok_persisted_state on_disk_state_wf_state by simp
  qed
  show ?thesis
  proof (cases "startup_persisted ?memory")
    case None
    then have "java_call state (Java_CoordinationState_handleCommit node leader position) = java_put state node ?accepted ?new_memory {}"
      by (simp add: Let_def)
    then show ?thesis by (rule unchanged)
  next
    case (Some startup)
    then obtain startup_term startup_position where startup: "startup_persisted ?memory = Some (startup_term, startup_position)"
      by (cases startup) simp
    show ?thesis
    proof (cases "node_role ?memory = Coordinating_Only")
      case coordinating: False
      have "java_call state (Java_CoordinationState_handleCommit node leader position) = java_put state node ?accepted ?new_memory {}"
        using startup coordinating by (simp add: Let_def)
      then show ?thesis by (rule unchanged)
    next
      case coordinating: True
      have call: "java_call state (Java_CoordinationState_handleCommit node leader position)
                  = java_persist state node ?accepted (?new_memory\<lparr>startup_persisted := None\<rparr>)
                      (replaced_on_disk_state startup_term startup_position)"
        using startup coordinating by (simp add: Let_def)
      show ?thesis unfolding call
      proof (rule java_persist_target[where predicate = "\<lambda>persisted_state. ahead_ok
                                                                               initial_configuration
                                                                               (java_messages state)
                                                                               (java_persisted_state state node)
                                                                               persisted_state
                                                                           \<and> on_disk_state_wf persisted_state"])
        assume started: "java_started state node"
        have link_persisted_state: "persisted_state_link initial_configuration abstract_state node ?memory (java_persisted_state state node)"
          by (rule persisted_state_link_of[OF started nonmaster])
        then have bounds: "on_disk_term (java_persisted_state state node) \<le> startup_term"
          "on_disk_position (java_persisted_state state node) \<le> startup_position"
          "position_term startup_position \<le> on_disk_term (java_persisted_state state node)"
          using coordinating startup unfolding persisted_state_link_def by simp_all
        have wf_term: "position_term startup_position \<le> startup_term"
          using bounds(3,1) by (rule order_trans)
        have published_startup: "published_position (java_messages state) startup_position"
          using copies started startup unfolding copies_ok_def by blast
        have claim: "claim_pair (java_messages state) startup_position initial_value"
          using published_startup unfolding claim_pair_def by blast
        let ?base = "(java_persisted_state state node)\<lparr>
          on_disk_position                := startup_position,
          on_disk_value                   := initial_value,
          on_disk_accepted_configuration  := stale_config,
          on_disk_committed_configuration := stale_config
        \<rparr>"
        have base: "ahead_base
                        initial_configuration
                        (java_messages state)
                        (java_persisted_state state node) ?base"
          unfolding ahead_base_def
          using bounds claim
          by (intro disjI2 exI[of _ startup_position] exI[of _ initial_value]) simp
        have "replaced_on_disk_state startup_term startup_position = ?base\<lparr>on_disk_term := startup_term\<rparr>"
          unfolding replaced_on_disk_state_def by (cases "java_persisted_state state node") simp
        then have "ahead_ok
                       initial_configuration
                       (java_messages state)
                       (java_persisted_state state node)
                       (replaced_on_disk_state startup_term startup_position)"
          unfolding ahead_ok_def using base bounds(1) by (intro exI[of _ ?base] exI[of _ startup_term]) simp
        moreover have "on_disk_state_wf (replaced_on_disk_state startup_term startup_position)"
          using wf_term unfolding on_disk_state_wf_def replaced_on_disk_state_def by simp
        ultimately show "ahead_ok
                             initial_configuration
                             (java_messages state)
                             (java_persisted_state state node)
                             (replaced_on_disk_state startup_term startup_position)
                         \<and> on_disk_state_wf (replaced_on_disk_state startup_term startup_position)" by blast
      next
        show "ahead_ok
                  initial_configuration
                  (java_messages state)
                  (java_persisted_state state node)
                  (java_persisted_state state node)
              \<and> on_disk_state_wf (java_persisted_state state node)"
          using ahead_ok_persisted_state on_disk_state_wf_state by blast
      next
        show "java_started state node \<Longrightarrow> ?accepted \<Longrightarrow> node_role (?new_memory\<lparr>startup_persisted := None\<rparr>) \<noteq> Master_Eligible"
          using coordinating by (simp add: queue_state_def)
      qed (use coordinating in \<open>simp add: queue_state_def\<close>)
    qed
  qed
qed

lemma target_persist_term:
  shows "ahead_ok
             initial_configuration
             (java_messages state)
             (java_persisted_state state node)
             (java_persisted_state (java_call state (Java_AsyncPersistedState_doRun_setCurrentTerm node)) node)
         \<and> on_disk_state_wf (java_persisted_state (java_call state (Java_AsyncPersistedState_doRun_setCurrentTerm node)) node)"
proof -
  let ?memory = "java_memory state node"
  let ?new_memory = "?memory\<lparr>
    claimed_term              := None,
    completed_persisted_state := Some ((java_persisted_state state node)\<lparr>on_disk_term := the (claimed_term ?memory)\<rparr>)
  \<rparr>"
  have call: "java_call state (Java_AsyncPersistedState_doRun_setCurrentTerm node)
              = java_persist
                    state
                    node
                    (node_role ?memory = Data_Only \<and> claimed_term ?memory \<noteq> None)
                    (?new_memory)
                    ((java_persisted_state state node)\<lparr>on_disk_term := the (claimed_term ?memory)\<rparr>)"
    by (simp add: Let_def)
  show ?thesis unfolding call
  proof (rule java_persist_target[where predicate = "\<lambda>persisted_state. ahead_ok
                                                                           initial_configuration
                                                                           (java_messages state)
                                                                           (java_persisted_state state node)
                                                                           persisted_state
                                                                       \<and> on_disk_state_wf persisted_state"])
    assume started: "java_started state node" and cond: "node_role ?memory = Data_Only
                                                         \<and> claimed_term ?memory \<noteq> None"
    then obtain claimed where claimed: "claimed_term ?memory = Some claimed" by auto
    have "persisted_state_link initial_configuration abstract_state node ?memory (java_persisted_state state node)"
      by (rule persisted_state_link_of[OF started]) (use cond in simp)
    then have claimed_le: "on_disk_term (java_persisted_state state node) \<le> claimed"
      using cond claimed unfolding persisted_state_link_def claimed_term_link_def by simp
    have wf_claimed: "on_disk_state_wf ((java_persisted_state state node)\<lparr>on_disk_term := claimed\<rparr>)"
      using on_disk_state_wf_state[of node] claimed_le unfolding on_disk_state_wf_def by (auto intro: order_trans)
    from claimed_le have "ahead_ok
                              initial_configuration
                              (java_messages state)
                              (java_persisted_state state node)
                              ((java_persisted_state state node)\<lparr>on_disk_term := claimed\<rparr>)"
      unfolding ahead_ok_def
      by (intro exI[of _ "java_persisted_state state node"] exI[of _ claimed] conjI) (simp_all add: ahead_base_def)
    then show "ahead_ok
                   initial_configuration
                   (java_messages state)
                   (java_persisted_state state node)
                   ((java_persisted_state state node)\<lparr>on_disk_term := the (claimed_term ?memory)\<rparr>)
               \<and> on_disk_state_wf ((java_persisted_state state node)\<lparr>on_disk_term := the (claimed_term ?memory)\<rparr>)"
      using claimed wf_claimed by simp
  next
    show "ahead_ok
              initial_configuration
              (java_messages state)
              (java_persisted_state state node)
              (java_persisted_state state node)
          \<and> on_disk_state_wf (java_persisted_state state node)"
      using ahead_ok_persisted_state on_disk_state_wf_state by blast
  next
    show "java_started state node \<Longrightarrow>
          node_role ?memory = Data_Only \<and> claimed_term ?memory \<noteq> None \<Longrightarrow>
          node_role (?new_memory) \<noteq> Master_Eligible"
      by simp
  qed simp
qed

lemma target_persist_state:
  shows "ahead_ok
             initial_configuration
             (java_messages state)
             (java_persisted_state state node)
             (java_persisted_state (java_call state (Java_AsyncPersistedState_doRun_setLastAcceptedState node)) node)
         \<and> on_disk_state_wf (java_persisted_state (java_call state (Java_AsyncPersistedState_doRun_setLastAcceptedState node)) node)"
proof -
  let ?memory = "java_memory state node"
  let ?new_memory = "?memory\<lparr>
    claimed_state             := None,
    completed_persisted_state := Some ((java_persisted_state state node)\<lparr>
      on_disk_position                := fst (the (claimed_state ?memory)),
      on_disk_value                   := snd (the (claimed_state ?memory)),
      on_disk_accepted_configuration  := stale_config,
      on_disk_committed_configuration := stale_config
    \<rparr>)
  \<rparr>"
  have call: "java_call state (Java_AsyncPersistedState_doRun_setLastAcceptedState node)
              = java_persist
                    state
                    node
                    (node_role ?memory = Data_Only
                     \<and> claimed_term ?memory = None
                     \<and> claimed_state ?memory \<noteq> None)
                    (?new_memory)
                    ((java_persisted_state state node)\<lparr>
                      on_disk_position                := fst (the (claimed_state ?memory)),
                      on_disk_value                   := snd (the (claimed_state ?memory)),
                      on_disk_accepted_configuration  := stale_config,
                      on_disk_committed_configuration := stale_config
                    \<rparr>)"
    by (simp add: Let_def)
  show ?thesis unfolding call
  proof (rule java_persist_target[where predicate = "\<lambda>persisted_state. ahead_ok
                                                                           initial_configuration
                                                                           (java_messages state)
                                                                           (java_persisted_state state node)
                                                                           persisted_state
                                                                       \<and> on_disk_state_wf persisted_state"])
    assume started: "java_started state node"
      and cond: "node_role ?memory = Data_Only
                 \<and> claimed_term ?memory = None
                 \<and> claimed_state ?memory \<noteq> None"
    then obtain claimed_position claimed_value where claimed: "claimed_state ?memory = Some (claimed_position, claimed_value)"
      by auto
    have "persisted_state_link initial_configuration abstract_state node ?memory (java_persisted_state state node)"
      by (rule persisted_state_link_of[OF started]) (use cond in simp)
    then have claim_facts: "on_disk_position (java_persisted_state state node) \<le> claimed_position"
      "position_term claimed_position \<le> on_disk_term (java_persisted_state state node)"
      using cond claimed unfolding persisted_state_link_def claimed_state_link_def by simp_all
    have claim: "claim_pair (java_messages state) claimed_position claimed_value"
      using published started claimed unfolding values_published_def by blast
    let ?base = "(java_persisted_state state node)\<lparr>
      on_disk_position                := claimed_position,
      on_disk_value                   := claimed_value,
      on_disk_accepted_configuration  := stale_config,
      on_disk_committed_configuration := stale_config
    \<rparr>"
    have base: "ahead_base
                    initial_configuration
                    (java_messages state)
                    (java_persisted_state state node) ?base"
      unfolding ahead_base_def
      using claim_facts claim by (intro disjI2 exI[of _ claimed_position] exI[of _ claimed_value]) simp
    have "ahead_ok initial_configuration (java_messages state) (java_persisted_state state node) ?base"
      unfolding ahead_ok_def using base by (intro exI[of _ ?base] exI[of _ "on_disk_term (java_persisted_state state node)"]) simp
    moreover have "on_disk_state_wf ?base" using claim_facts unfolding on_disk_state_wf_def by simp
    ultimately show "ahead_ok
                         initial_configuration
                         (java_messages state)
                         (java_persisted_state state node)
                         ((java_persisted_state state node)\<lparr>
                           on_disk_position                := fst (the (claimed_state ?memory)),
                           on_disk_value                   := snd (the (claimed_state ?memory)),
                           on_disk_accepted_configuration  := stale_config,
                           on_disk_committed_configuration := stale_config
                         \<rparr>)
                     \<and> on_disk_state_wf ((java_persisted_state state node)\<lparr>
                       on_disk_position                := fst (the (claimed_state ?memory)),
                       on_disk_value                   := snd (the (claimed_state ?memory)),
                       on_disk_accepted_configuration  := stale_config,
                       on_disk_committed_configuration := stale_config
                     \<rparr>)"
      using claimed by simp
  next
    show "ahead_ok
              initial_configuration
              (java_messages state)
              (java_persisted_state state node)
              (java_persisted_state state node)
          \<and> on_disk_state_wf (java_persisted_state state node)"
      using ahead_ok_persisted_state on_disk_state_wf_state by blast
  next
    show "java_started state node \<Longrightarrow>
          node_role ?memory = Data_Only \<and> claimed_term ?memory = None \<and> claimed_state ?memory \<noteq> None \<Longrightarrow>
          node_role (?new_memory) \<noteq> Master_Eligible"
      by simp
  qed simp
qed

lemma write_target:
  assumes "write_action a" "action_contract initial_configuration state a" "java_started state (action_node a)"
  shows "ahead_ok
             initial_configuration
             (java_messages state)
             (java_persisted_state state (action_node a))
             (java_persisted_state (java_call state a) (action_node a))
         \<and> on_disk_state_wf (java_persisted_state (java_call state a) (action_node a))"
  using assms(1)
proof (cases a)
  case (Java_CoordinationState_setInitialState node initial_position new_value initial_accepted initial_committed)
  then show ?thesis using target_set_initial assms(2) by simp
next
  case (Java_CoordinationState_handleStartJoin voter candidate new_term)
  then show ?thesis using target_start_join by simp
next
  case (Java_CoordinationState_handlePublishRequest node request new_value)
  then show ?thesis using target_publish_request assms(2) by simp
next
  case (Java_CoordinationState_handleCommit node leader position)
  then show ?thesis using target_commit_any assms(2) by simp
next
  case (Java_AsyncPersistedState_doRun_setCurrentTerm node)
  then show ?thesis using target_persist_term by simp
next
  case (Java_AsyncPersistedState_doRun_setLastAcceptedState node)
  then show ?thesis using target_persist_state by simp
next
  case (Java_GatewayMetaState_start node new_role paths read_state)
  then have target: "start_target initial_configuration state node read_state" using assms(2) by simp
  have started_node: "java_started state node" using assms(3) Java_GatewayMetaState_start by simp
  then have alive: "\<not> java_decommissioned state node" by simp
  have not_coordinating: "new_role \<noteq> Coordinating_Only" using assms(1) Java_GatewayMetaState_start by simp
  have written: "java_persisted_state (java_call state a) node = read_state"
    using Java_GatewayMetaState_start alive not_coordinating by simp
  from target started_node have "ahead_ok
                                     initial_configuration
                                     (java_messages state)
                                     (java_persisted_state state node)
                                     read_state"
    unfolding start_target_def by blast
  then show ?thesis
    using Java_GatewayMetaState_start written start_wf_published(1)[OF target] by simp
qed (use assms(1) in simp_all)

lemma copies_ok_write_action:
  assumes "write_action a" "action_contract initial_configuration state a"
  shows "copies_ok initial_configuration (java_call state a)"
  using assms(1)
proof (cases a)
  case (Java_CoordinationState_setInitialState node initial_position new_value initial_accepted initial_committed)
  then show ?thesis using copies_ok_set_initial assms(2) by simp
next
  case (Java_CoordinationState_handleStartJoin voter candidate new_term)
  then show ?thesis using copies_ok_start_join by simp
next
  case (Java_CoordinationState_handlePublishRequest node request new_value)
  then show ?thesis using copies_ok_publish_request assms(2) by simp
next
  case (Java_CoordinationState_handleCommit node leader position)
  then show ?thesis using copies_ok_commit assms(2) by simp
next
  case (Java_AsyncPersistedState_doRun_setCurrentTerm node)
  then show ?thesis using copies_ok_persist_term by simp
next
  case (Java_AsyncPersistedState_doRun_setLastAcceptedState node)
  then show ?thesis using copies_ok_persist_state by simp
next
  case (Java_GatewayMetaState_start node new_role paths read_state)
  then show ?thesis using copies_ok_restart assms(2) by simp
qed (use assms(1) in simp_all)

text \<open>
  The first step of the start of a node makes it start up again: the process restarts, and the node has no in-memory state. Its
  placeholder memory (\<open>starting_memory\<close>) is that of a coordinating-only node that has read the state that the start reads, and remembers no startup state.
\<close>

lemma copies_ok_to_starting_keep:
  assumes started: "java_started state node"
  shows "copies_ok initial_configuration (java_to_starting_keep state node action remaining)"
proof -
  have memory: "java_memory (java_to_starting_keep state node action remaining) node
                = starting_memory (start_on_disk_state action) (Suc (ephemeral_id (java_memory state node)))"
    using java_to_starting_keep_same[OF started, of action remaining] by simp
  show ?thesis unfolding copies_ok_def
  proof (rule conjI)
    show "\<forall>other. java_started (java_to_starting_keep state node action remaining) other \<longrightarrow>
            on_disk_state_wf (java_persisted_state (java_to_starting_keep
                                                        state
                                                        node
                                                        action
                                                        remaining) other)
            \<and> (\<forall>startup_term startup_position.
                  startup_persisted (java_memory (java_to_starting_keep state node action remaining) other)
                  = Some (startup_term, startup_position) \<longrightarrow>
                  published_position (java_messages (java_to_starting_keep
                                                         state
                                                         node
                                                         action
                                                         remaining)) startup_position)"
    proof (intro allI impI)
      fix other
      assume other_started: "java_started (java_to_starting_keep state node action remaining) other"
      show "on_disk_state_wf (java_persisted_state (java_to_starting_keep
                                                        state
                                                        node
                                                        action
                                                        remaining) other)
            \<and> (\<forall>startup_term startup_position.
                  startup_persisted (java_memory (java_to_starting_keep state node action remaining) other)
                  = Some (startup_term, startup_position) \<longrightarrow>
                  published_position (java_messages (java_to_starting_keep
                                                         state
                                                         node
                                                         action
                                                         remaining)) startup_position)"
      proof (cases "other = node")
        case True
        then show ?thesis
          using memory on_disk_state_wf_state by simp
      next
        case False
        with other_started have "java_started state other" by simp
        then show ?thesis using copies False unfolding copies_ok_def by simp
      qed
    qed
  next
    show "\<forall>other path copy.
            java_copies (java_to_starting_keep state node action remaining) other path = Some copy \<longrightarrow>
            on_disk_state_order copy < on_disk_state_order (java_persisted_state (java_to_starting_keep
                                                                                      state
                                                                                      node
                                                                                      action
                                                                                      remaining) other)
            \<or> ahead_any
                  initial_configuration
                  (java_messages (java_to_starting_keep state node action remaining))
                  (java_persisted_state (java_to_starting_keep state node action remaining) other)
                  copy"
      using copies unfolding copies_ok_def by simp
  qed
qed

lemma copies_ok_to_starting:
  assumes started: "java_started state node"
  shows "copies_ok initial_configuration (java_to_starting state node action remaining)"
proof -
  note ks = java_to_starting_keep_same[OF started, of action remaining]
  have stored: "stored_node (java_to_starting_keep state node action remaining) node"
    using ks unfolding stored_node_def by blast
  show ?thesis unfolding java_to_starting_eq
    by (rule copies_ok_rise[OF copies_ok_to_starting_keep[OF started] started stored]) (use ks in simp_all)
qed

lemma java_set_started_iff[simp]:
  "java_started (java_set state node persisted_state memory) other = (other = node
                                                                      \<or> java_started state other)"
  by (cases "other = node") simp_all

lemma java_call_write_started:
  assumes "write_action a" "java_started state node"
  shows "java_started (java_call state a) node"
  using assms
proof (cases a)
  case (Java_GatewayMetaState_start start_node new_role paths read_state)
  show ?thesis
  proof (cases "node = start_node")
    case True
    then show ?thesis using Java_GatewayMetaState_start assms by simp
  next
    case False
    then show ?thesis using Java_GatewayMetaState_start assms by simp
  qed
qed (auto simp: java_put_def java_persist_def Let_def split: if_splits option.splits prod.splits)

text \<open>
  The last step of a write returns the call (\<open>java_complete\<close>), except that a start only finishes starting. The facts about
  the call that the steps of a write need hold of the last step in the same way.
\<close>

lemma java_complete_write_started:
  assumes "write_action a" "java_started state node" "java_started state (action_node a)"
  shows "java_started (java_complete state a) node"
proof (cases "is_start a")
  case False
  then show ?thesis using java_complete_nonstart java_call_write_started assms
    by (cases "node = action_node a") (simp_all add: java_complete_nonstart)
next
  case True
  then obtain start_node new_role paths read_state where a_def: "a = Java_GatewayMetaState_start
                                                                         start_node
                                                                         new_role
                                                                         paths
                                                                         read_state"
    by (cases a) simp_all
  show ?thesis using assms a_def by (cases "node = start_node") (simp_all add: java_complete_start)
qed

lemma write_target_complete:
  assumes "write_action a" "action_contract initial_configuration state a" "java_started state (action_node a)"
  shows "ahead_ok
             initial_configuration
             (java_messages state)
             (java_persisted_state state (action_node a))
             (java_persisted_state (java_complete state a) (action_node a))
         \<and> on_disk_state_wf (java_persisted_state (java_complete state a) (action_node a))"
proof (cases "is_start a")
  case False
  then show ?thesis using write_target[OF assms] by (simp add: java_complete_nonstart)
next
  case True
  then obtain node new_role paths read_state where a_def: "a = Java_GatewayMetaState_start
                                                                   node
                                                                   new_role
                                                                   paths
                                                                   read_state"
    by (cases a) simp_all
  then have target: "start_target initial_configuration state node read_state" using assms(2) by simp
  have started_node: "java_started state node" using assms(3) a_def by simp
  have not_coordinating: "new_role \<noteq> Coordinating_Only" using assms(1) a_def by simp
  from target started_node have "ahead_ok
                                     initial_configuration
                                     (java_messages state)
                                     (java_persisted_state state node)
                                     read_state"
    unfolding start_target_def by blast
  then show ?thesis using a_def start_wf_published(1)[OF target] not_coordinating by (simp add: java_complete_start)
qed

lemma copies_ok_write_complete:
  assumes "write_action a" "action_contract initial_configuration state a" "java_started state (action_node a)"
  shows "copies_ok initial_configuration (java_complete state a)"
proof (cases "is_start a")
  case False
  then show ?thesis using copies_ok_write_action[OF assms(1,2)] by (simp add: java_complete_nonstart)
next
  case True
  then obtain node new_role paths read_state where a_def: "a = Java_GatewayMetaState_start
                                                                   node
                                                                   new_role
                                                                   paths
                                                                   read_state"
    by (cases a) simp_all
  have alive: "\<not> java_decommissioned state node" using assms(3) a_def by simp
  show ?thesis using copies_ok_complete[OF assms(2)[unfolded a_def] alive] a_def by simp
qed

text \<open>
  \<^bold>\<open>What the recorded paths guarantee after a step of a write that is not the last.\<close> The step writes the target to one path (\<open>path\<close>), which is ahead of the persisted
  state (\<open>ahead_ok\<close>, \<open>write_target_complete\<close>). The copies that the recorded paths then hold are still legitimate for the persisted state and none is below it, so
  \<open>guarantee_state\<close> of the recorded paths after the step is ahead of the persisted state (\<open>ahead_ok\<close>), a lower bound of the recorded copies (\<open>recorded_holds\<close>), and has the term and
  position of the guarantee (\<open>guarantee_state_props\<close>). The step then stores it as the persisted state of a node that reads the stored one (\<open>java_with_guarantee\<close>); the lemmas below show that
  each invariant survives, given that it holds for the state before that update (the state \<open>mid\<close>, the old step of the write).
\<close>

lemma mid_guarantee:
  assumes started: "java_started state node"
  assumes target: "ahead_ok
                       initial_configuration
                       (java_messages state)
                       (java_persisted_state state node)
                       target"
  shows "ahead_ok
             initial_configuration
             (java_messages state)
             (java_persisted_state state node)
             (guarantee_state ((java_copies state node)(path \<mapsto> target)) (java_recorded state node))"
    "recorded_holds
         ((java_copies state node)(path \<mapsto> target))
         (java_recorded state node)
         (guarantee_state ((java_copies state node)(path \<mapsto> target)) (java_recorded state node))"
    "on_disk_term (guarantee_state ((java_copies state node)(path \<mapsto> target)) (java_recorded state node))
       = guarantee_term ((java_copies state node)(path \<mapsto> target)) (java_recorded state node)"
    "on_disk_position (guarantee_state ((java_copies state node)(path \<mapsto> target)) (java_recorded state node))
       = guarantee_position ((java_copies state node)(path \<mapsto> target)) (java_recorded state node)"
proof -
  note rank_target = ahead_ok_rank_term(1)[OF target]
  note term_target = ahead_ok_rank_term(2)[OF target]
  have old_holds: "recorded_holds
                       (java_copies state node)
                       (java_recorded state node)
                       (java_persisted_state state node)"
    using recorded started unfolding recorded_ok_def by blast
  have holds: "recorded_holds
                   ((java_copies state node)(path \<mapsto> target))
                   (java_recorded state node)
                   (java_persisted_state state node)"
    using old_holds rank_target term_target unfolding recorded_holds_def by (auto simp: not_less)
  have legit: "\<forall>other_path copy. ((java_copies state node)(path \<mapsto> target)) other_path = Some copy \<longrightarrow>
      on_disk_state_order copy < on_disk_state_order (java_persisted_state state node)
      \<or> ahead_any initial_configuration (java_messages state) (java_persisted_state state node) copy"
  proof (intro allI impI)
    fix other_path copy
    assume "((java_copies state node)(path \<mapsto> target)) other_path = Some copy"
    then show "on_disk_state_order copy < on_disk_state_order (java_persisted_state state node)
               \<or> ahead_any
                     initial_configuration
                     (java_messages state)
                     (java_persisted_state state node)
                     copy"
      using ahead_ok_ahead_any[OF target] copy_legit by (cases "other_path = path") auto
  qed
  have fin0: "finite (ran (java_copies state node))" using finite_copies unfolding copies_finite_def by blast
  have fin: "finite (ran ((java_copies state node)(path \<mapsto> target)))" by (rule finite_ran_update_some[OF fin0])
  note props = guarantee_state_props[OF holds legit fin]
  show "ahead_ok
            initial_configuration
            (java_messages state)
            (java_persisted_state state node)
            (guarantee_state ((java_copies state node)(path \<mapsto> target)) (java_recorded state node))"
    "recorded_holds
         ((java_copies state node)(path \<mapsto> target))
         (java_recorded state node)
         (guarantee_state ((java_copies state node)(path \<mapsto> target)) (java_recorded state node))"
    "on_disk_term (guarantee_state ((java_copies state node)(path \<mapsto> target)) (java_recorded state node))
       = guarantee_term ((java_copies state node)(path \<mapsto> target)) (java_recorded state node)"
    "on_disk_position (guarantee_state ((java_copies state node)(path \<mapsto> target)) (java_recorded state node))
       = guarantee_position ((java_copies state node)(path \<mapsto> target)) (java_recorded state node)"
    using props by blast+
qed

lemma more_rise_holds:
  assumes wa: "write_action inner" "action_contract initial_configuration state inner"
  assumes started: "java_started state (action_node inner)"
  shows "more_rise initial_configuration state inner path"
  unfolding more_rise_def
  using mid_guarantee(1)[OF started write_target_complete[OF wa started, THEN conjunct1], of path] .

lemma more_ahead:
  assumes started: "java_started state node"
  assumes target: "ahead_ok
                       initial_configuration
                       (java_messages state)
                       (java_persisted_state state node)
                       target"
  assumes mid: "mid = java_with_write
                          (java_with_copies state node ((java_copies state node)(path \<mapsto> target)))
                          node
                          pending
                          remaining
                          failed"
  shows "ahead_ok
             initial_configuration
             (java_messages mid)
             (java_persisted_state mid node)
             (node_guarantee_state mid node)"
    "node_guarantee_state mid node = guarantee_state ((java_copies state node)(path \<mapsto> target)) (java_recorded state node)"
    "recorded_holds (java_copies mid node) (java_recorded mid node) (node_guarantee_state mid node)"
    "\<not> on_disk_state_order (node_guarantee_state mid node) < on_disk_state_order no_on_disk_state"
    "node_guarantee mid node = (on_disk_term (node_guarantee_state mid node), on_disk_position (node_guarantee_state mid node))"
proof -
  have mm: "java_messages mid = java_messages state" "java_persisted_state mid node = java_persisted_state state node"
    "java_recorded mid node = java_recorded state node" using mid by simp_all
  have cc: "java_copies mid node = (java_copies state node)(path \<mapsto> target)" using mid started by simp
  have eq: "node_guarantee_state mid node = guarantee_state ((java_copies state node)(path \<mapsto> target)) (java_recorded state node)"
    by (simp add: node_guarantee_state_def cc mm)
  note g = mid_guarantee[OF started target, of path]
  show "ahead_ok
            initial_configuration
            (java_messages mid)
            (java_persisted_state mid node)
            (node_guarantee_state mid node)"
    using g(1) unfolding eq mm .
  show "node_guarantee_state mid node = guarantee_state ((java_copies state node)(path \<mapsto> target)) (java_recorded state node)" by (rule eq)
  show "recorded_holds
            (java_copies mid node)
            (java_recorded mid node)
            (node_guarantee_state mid node)"
    using g(2) unfolding eq cc mm .

  have "on_disk_state_order (java_persisted_state state node) \<le> on_disk_state_order (guarantee_state ((java_copies state node)(path \<mapsto> target)) (java_recorded state node))"
    using ahead_ok_rank_term(1)[OF g(1)] .
  moreover have "\<not> on_disk_state_order (java_persisted_state state node) < on_disk_state_order no_on_disk_state"
    using recorded started unfolding recorded_ok_def by blast
  ultimately show "\<not> on_disk_state_order (node_guarantee_state mid node) < on_disk_state_order no_on_disk_state"
    unfolding eq by auto
  show "node_guarantee mid node = (on_disk_term (node_guarantee_state mid node), on_disk_position (node_guarantee_state mid node))"
    using g(3,4) unfolding eq node_guarantee_def guarantee_of_paths_def cc mm by simp
qed

lemma copies_ok_more_guarantee:
  assumes started: "java_started state node"
  assumes target: "ahead_ok
                       initial_configuration
                       (java_messages state)
                       (java_persisted_state state node)
                       target"
  assumes mid: "mid = java_with_write
                          (java_with_copies state node ((java_copies state node)(path \<mapsto> target)))
                          node
                          pending
                          remaining
                          failed"
  assumes ok: "copies_ok initial_configuration mid"
  shows "copies_ok initial_configuration (java_with_guarantee mid node)"
proof (cases "stored_node state node")
  case False
  then show ?thesis using ok mid by (simp add: java_with_guarantee_noop)
next
  case stored: True
  have held_mid: "claim_pair
                      (java_messages mid)
                      (on_disk_position (java_persisted_state mid node))
                      (on_disk_value (java_persisted_state mid node))"
    using held[OF started] unfolding mid by simp
  show ?thesis unfolding java_with_guarantee_def
    by (rule copies_ok_with_stored[OF ok _ boot nonstale _ _ held_mid more_ahead(1)[OF started target mid]])
       (use unique started stored mid in simp_all)
qed

lemma recorded_ok_more_guarantee:
  assumes started: "java_started state node"
  assumes target: "ahead_ok
                       initial_configuration
                       (java_messages state)
                       (java_persisted_state state node)
                       target"
  assumes mid: "mid = java_with_write
                          (java_with_copies state node ((java_copies state node)(path \<mapsto> target)))
                          node
                          pending
                          remaining
                          failed"
  assumes ok: "recorded_ok mid"
  shows "recorded_ok (java_with_guarantee mid node)"
proof (cases "stored_node state node")
  case False
  then show ?thesis using ok mid by (simp add: java_with_guarantee_noop)
next
  case stored: True
  show ?thesis unfolding java_with_guarantee_def
    by (rule recorded_ok_with_stored[OF ok _ more_ahead(3)[OF started target mid] more_ahead(4)[OF started target mid]])
       (use stored mid in simp)
qed

lemma lifecycle_mono_more_guarantee:
  assumes started: "java_started state node"
  assumes target: "ahead_ok
                       initial_configuration
                       (java_messages state)
                       (java_persisted_state state node)
                       target"
  assumes mid: "mid = java_with_write
                          (java_with_copies state node ((java_copies state node)(path \<mapsto> target)))
                          node
                          pending
                          remaining
                          failed"
  shows "lifecycle_mono state (java_with_guarantee mid node) other"
  unfolding java_with_guarantee_def
proof (rule lifecycle_mono_with_stored)
  show "java_started mid other = java_started state other" "java_decommissioned mid other = java_decommissioned state other"
    "java_persisted_state mid other = java_persisted_state state other" using mid by simp_all
  show "persisted_le (java_persisted_state mid node) (node_guarantee_state mid node)"
    by (rule persisted_le_ahead_ok[OF more_ahead(1)[OF started target mid]])
qed

lemma copies_ok_write_path:
  assumes "write_action action" "action_contract initial_configuration state action"
  shows "copies_ok initial_configuration (java_call state (Java_Writer_completeCommit action path))"
proof -
  let ?node = "action_node action"
  let ?target = "java_persisted_state (java_complete state action) ?node"
  show ?thesis
  proof (cases "java_pending state ?node = Some action
                \<and> \<not> java_failed state ?node
                \<and> path \<in> java_remaining state ?node")
    case False
    then have "java_call state (Java_Writer_completeCommit action path) = state" by (auto simp: Let_def)
    then show ?thesis using copies by simp
  next
    case True
    then have pending: "java_pending state ?node = Some action" by simp
    have nf: "\<not> java_failed state ?node" and pa: "path \<in> java_remaining state ?node" using True by simp_all
    have started: "java_started state ?node" by (rule java_pending_started) (simp add: pending)
    show ?thesis
    proof (cases "java_remaining state ?node = {path}")
      case last: True
      let ?returned = "java_with_write (java_complete state action) ?node None {} False"
      obtain recorded where call: "java_call state (Java_Writer_completeCommit action path)
                  = java_with_recorded
                        (java_with_copies ?returned ?node ((java_copies ?returned ?node)(path := Some (java_persisted_state ?returned ?node))))
                        ?node
                        recorded"
        using complete_commit_last[OF writer pending nf pa last] by simp
      have "copies_ok initial_configuration ?returned"
        using copies_ok_write_complete[OF assms(1,2) started] by simp
      moreover have "java_started ?returned ?node"
        using java_complete_write_started[OF assms(1) started started] by simp
      ultimately show ?thesis unfolding call copies_ok_with_recorded by (rule copies_ok_patch_persisted_state)
    next
      case more: False
      have target: "ahead_ok
                        initial_configuration
                        (java_messages state)
                        (java_persisted_state state ?node) ?target"
        using write_target_complete[OF assms(1,2) started] by blast
      have call: "java_call state (Java_Writer_completeCommit action path)
                  = java_with_guarantee
                      (java_with_write
                           (java_with_copies state ?node ((java_copies state ?node)(path := Some ?target)))
                           ?node (Some (action, ?target)) (java_remaining state ?node - {path}) False)
                      ?node"
        using complete_commit_more[OF writer pending nf pa more] by simp
      show ?thesis unfolding call
        by (rule copies_ok_more_guarantee[OF started target refl]) (use copies_ok_write_one[OF copies started target] in simp)
    qed
  qed
qed

theorem copies_ok_call:
  assumes contract: "java_call state action \<noteq> state \<longrightarrow> caller_contract
                                                          initial_configuration
                                                          state
                                                          action"
  shows "copies_ok initial_configuration (java_call state action)"
proof (cases "java_call state action = state")
  case True
  then show ?thesis using copies by simp
next
  case changed: False
  with contract have cc: "caller_contract initial_configuration state action" by simp
  show ?thesis
  proof (cases "write_step action")
    case False
    have ac: "action_contract initial_configuration state action" by (rule caller_contract_action[OF False cc copies recorded])
    show ?thesis
    proof (cases action)
      case (Java_CoordinationState_setInitialState node initial_position new_value initial_accepted initial_committed)
      then show ?thesis using copies_ok_set_initial ac by simp
    next
      case (Java_CoordinationState_handleStartJoin voter candidate new_term)
      then show ?thesis using copies_ok_start_join by simp
    next
      case (Java_CoordinationState_handleJoin voter voter_role candidate join_term voter_position)
      then show ?thesis using copies_ok_join by simp
    next
      case (Java_CoordinationState_handleClientValue leader new_term version new_value new_config previous_config)
      then show ?thesis using copies_ok_client_value by simp
    next
      case (Java_CoordinationState_handlePublishRequest node request new_value)
      then show ?thesis using copies_ok_publish_request ac by simp
    next
      case (Java_CoordinationState_handlePublishResponse voter voter_role leader position)
      then show ?thesis using copies_ok_publish_response by simp
    next
      case (Java_CoordinationState_handleCommit node leader position)
      then show ?thesis using copies_ok_commit ac by simp
    next
      case (Java_GatewayMetaState_start node new_role paths read_state)
      then show ?thesis using copies_ok_restart ac by simp
    next
      case (Java_Writer_prepareCommit inner)
      then show ?thesis using False by simp
    next
      case (Java_Writer_completeCommit inner path)
      then show ?thesis using False by simp
    next
      case (Java_Writer_completeCommit_fails inner)
      then show ?thesis using False by simp
    next
      case (Java_Decommission node)
      then show ?thesis using copies_ok_decommission by simp
    next
      case (Java_AsyncPersistedState_doRun_claim node)
      then show ?thesis using copies_ok_claim by simp
    next
      case (Java_AsyncPersistedState_doRun_setCurrentTerm node)
      then show ?thesis using copies_ok_persist_term by simp
    next
      case (Java_AsyncPersistedState_doRun_setLastAcceptedState node)
      then show ?thesis using copies_ok_persist_state by simp
    qed
  next
    case True
    then show ?thesis
    proof (cases rule: write_step_cases)
      case (Java_Writer_prepareCommit inner)
      then have prepare_contract: "caller_contract
                                       initial_configuration
                                       state
                                       (Java_Writer_prepareCommit inner)"
        using cc by simp
      from caller_contract_prepare[OF prepare_contract copies recorded]
      have wa: "write_action inner" and ac: "action_contract initial_configuration state inner" by simp_all
      have "java_call state action = state
            \<or> (\<exists>target. java_call state action
                = java_with_write
                      state
                      (action_node inner)
                      (Some (inner, target))
                      (writer_paths state inner)
                      False)
            \<or> (is_start inner
               \<and> java_started state (action_node inner)
               \<and> java_call state action
                 = java_to_starting state (action_node inner) inner (writer_paths state inner))"
        using Java_Writer_prepareCommit by (auto simp: Let_def split: if_splits)
      then show ?thesis using copies copies_ok_to_starting by auto
    next
      case (Java_Writer_completeCommit inner path)
      then have wa: "write_action inner" and ac: "action_contract initial_configuration state inner"
        using cc by simp_all
      show ?thesis unfolding Java_Writer_completeCommit by (rule copies_ok_write_path[OF wa ac])
    next
      case (Java_Writer_completeCommit_fails inner)
      then show ?thesis using copies by (simp add: Let_def split: if_splits)
    qed
  qed
qed

text \<open>
  \<^bold>\<open>The recorded paths are preserved by every call.\<close> A call that is not a step of a write or a start leaves the persisted state that
  the node persisted as it was: the calls that write are made in the steps of a write, so a direct call of one is a call that
  does not change the persisted state (the caller contract says so), and the other calls do not change what \<open>persisted_state_of\<close> says.
\<close>

lemma put_persisted_state_unchanged:
  assumes role: "node_role mem = node_role (java_memory state node)"
  assumes persisted_state: "node_role (java_memory state node) = Master_Eligible \<Longrightarrow> persisted_state_of mem = persisted_state_of (java_memory state node)"
  assumes completed: "completed_persisted_state mem = completed_persisted_state (java_memory state node)"
  shows "java_persisted_state (java_put state node cond mem msgs) node = java_persisted_state state node"
proof (rule java_put_target[where predicate = "\<lambda>persisted_state. persisted_state = java_persisted_state state node"])
  assume "java_started state node" "cond" "node_role mem = Master_Eligible"
  then show "persisted_state_of mem = java_persisted_state state node" using master_persisted_state_eq role persisted_state by simp
qed (simp_all add: role completed)

lemma recorded_ok_plain_call:
  assumes nonstep: "\<not> write_step action" "\<not> is_start action" "\<And>node. action \<noteq> Java_Decommission node"
  assumes persisted_state_same: "java_persisted_state (java_call state action) (action_node action) = java_persisted_state state (action_node action)"
  shows "recorded_ok (java_call state action)"
  by (rule recorded_ok_plain[OF recorded plain_shape_call[OF nonstep] persisted_state_same])

lemma recorded_ok_direct_write:
  assumes wa: "write_action action"
  assumes contract: "caller_contract initial_configuration state action"
  assumes nonstep: "\<not> write_step action" "\<not> is_start action"
  shows "recorded_ok (java_call state action)"
proof -
  have not_decommission: "\<And>node. action \<noteq> Java_Decommission node" using wa by auto
  have "\<not> (write_action action \<and> java_call_target state action \<noteq> None)"
    using contract nonstep by (cases action) (simp_all del: java_call.simps)
  then have "java_call_target state action = None" using wa by blast
  then have "java_persisted_state (java_call state action) (action_node action) = java_persisted_state state (action_node action)"
    using java_call_target_none_persisted[OF wa nonstep(2)] by blast
  then show ?thesis by (rule recorded_ok_plain_call[OF nonstep(1,2) not_decommission])
qed

lemma java_complete_other:
  assumes wa: "write_action a" and other: "other \<noteq> action_node a"
  shows "java_node (java_complete state a) other = java_node state other"
proof (cases "is_start a")
  case True
  then obtain node new_role paths read_state where a_def: "a = Java_GatewayMetaState_start
                                                                   node
                                                                   new_role
                                                                   paths
                                                                   read_state"
    by (cases a) simp_all
  then show ?thesis using other by (simp add: java_complete_start)
next
  case False
  have nonstep: "\<not> write_step a" using wa by (cases a) simp_all
  have not_decommission: "\<And>node. a \<noteq> Java_Decommission node" using wa by auto
  have shape: "plain_shape state (java_call state a) (action_node a)"
    by (rule plain_shape_call[OF nonstep False not_decommission])
  show ?thesis using shape other False unfolding plain_shape_def by (auto simp: java_complete_nonstart)
qed

lemma java_complete_node:
  assumes wa: "write_action a" and ac: "action_contract initial_configuration state a"
  assumes started: "java_started state (action_node a)"
  shows "java_active (java_complete state a) (action_node a) \<noteq> {}
         \<and> java_copies (java_complete state a) (action_node a) = java_copies state (action_node a)"
proof (cases "is_start a")
  case True
  then obtain node new_role paths read_state where a_def: "a = Java_GatewayMetaState_start
                                                                   node
                                                                   new_role
                                                                   paths
                                                                   read_state"
    by (cases a) simp_all
  then have "paths \<noteq> {}" using ac by simp
  then show ?thesis using a_def by (simp add: java_complete_start)
next
  case False
  have nonstep: "\<not> write_step a" using wa by (cases a) simp_all
  have not_decommission: "\<And>node. a \<noteq> Java_Decommission node" using wa by auto
  have shape: "plain_shape state (java_call state a) (action_node a)"
    by (rule plain_shape_call[OF nonstep False not_decommission])
  have active: "java_active state (action_node a) \<noteq> {}"
    using recorded started unfolding recorded_ok_def by blast
  show ?thesis
    using shape active unfolding plain_shape_def by (auto simp: java_complete_nonstart False)
qed

lemma recorded_ok_write_path:
  assumes wa: "write_action action" "action_contract initial_configuration state action"
  shows "recorded_ok (java_call state (Java_Writer_completeCommit action path))"
proof -
  let ?node = "action_node action"
  let ?target = "java_persisted_state (java_complete state action) ?node"
  show ?thesis
  proof (cases "java_pending state ?node = Some action
                \<and> \<not> java_failed state ?node
                \<and> path \<in> java_remaining state ?node")
    case False
    then have "java_call state (Java_Writer_completeCommit action path) = state" by (auto simp: Let_def)
    then show ?thesis using recorded by simp
  next
    case True
    then have pending: "java_pending state ?node = Some action" by simp
    have nf: "\<not> java_failed state ?node" and pa: "path \<in> java_remaining state ?node" using True by simp_all
    have started: "java_started state ?node" by (rule java_pending_started) (simp add: pending)
    have target: "ahead_ok
                      initial_configuration
                      (java_messages state)
                      (java_persisted_state state ?node) ?target"
      using write_target_complete[OF wa(1,2) started] by blast
    note rank_target = ahead_ok_rank_term(1)[OF target]
    note term_target = ahead_ok_rank_term(2)[OF target]
    have old_active: "java_active state ?node \<noteq> {}"
      and old_holds: "recorded_holds
                          (java_copies state ?node)
                          (java_recorded state ?node)
                          (java_persisted_state state ?node)"
      and old_persisted_state_above: "\<not> on_disk_state_order (java_persisted_state state ?node) < on_disk_state_order no_on_disk_state"
      and old_copies_above: "\<And>other_path copy. java_copies state ?node other_path = Some copy \<Longrightarrow>
                               \<not> on_disk_state_order copy < on_disk_state_order no_on_disk_state"
      using recorded started unfolding recorded_ok_def by blast+
    have target_above: "\<not> on_disk_state_order ?target < on_disk_state_order no_on_disk_state"
      using old_persisted_state_above rank_target by auto
    show ?thesis
    proof (cases "java_remaining state ?node = {path}")
      case last: True
      let ?completed = "java_complete state action"
      define new_copies where "new_copies = (java_copies ?completed ?node)(path := Some ?target)"
      define written where "written = writer_paths state action"
      have call: "java_call state (Java_Writer_completeCommit action path)
                  = java_with_recorded
                        (java_with_copies (java_with_write ?completed ?node None {} False) ?node new_copies)
                        ?node
                        written"
        using complete_commit_last[OF writer pending nf pa last] by (simp add: new_copies_def written_def)
      obtain stored where stored: "java_target state ?node = Some stored"
        using java_pending_target[OF pending] by blast
      have stored_eq: "stored = ?target"
        by (rule writer_target_persisted[OF writer pending stored nf])
      have prog_sub: "java_remaining state ?node \<subseteq> writer_paths state action"
        and prog_hold: "\<And>other_path. other_path \<in> writer_paths state action \<Longrightarrow>
                          other_path \<notin> java_remaining state ?node \<Longrightarrow>
                          java_copies state ?node other_path = Some ?target"
        using progress pending stored stored_eq unfolding writer_progress_ok_def writer_progress_at_def by blast+
      have completed_started: "java_started ?completed ?node"
        by (rule java_complete_write_started[OF wa(1) started started])
      have completed_active: "java_active ?completed ?node \<noteq> {}"
        and completed_copies: "java_copies ?completed ?node = java_copies state ?node"
        using java_complete_node[OF wa(1,2) started] by simp_all
      show ?thesis unfolding call recorded_ok_def
      proof (intro allI impI)
        fix other
        assume other_started: "java_started (java_with_recorded
                                                 (java_with_copies (java_with_write ?completed ?node None {} False) ?node new_copies)
                                                 ?node
                                                 written) other"
        show "java_active (java_with_recorded
                               (java_with_copies (java_with_write ?completed ?node None {} False) ?node new_copies)
                               ?node
                               written) other \<noteq> {}
              \<and> recorded_holds
                    (java_copies (java_with_recorded
                                      (java_with_copies (java_with_write ?completed ?node None {} False) ?node new_copies)
                                      ?node
                                      written) other)
                    (java_recorded (java_with_recorded
                                        (java_with_copies (java_with_write ?completed ?node None {} False) ?node new_copies)
                                        ?node
                                        written) other)
                    (java_persisted_state (java_with_recorded
                                    (java_with_copies (java_with_write ?completed ?node None {} False) ?node new_copies)
                                    ?node
                                    written) other)
              \<and> \<not> on_disk_state_order (java_persisted_state (java_with_recorded
                                   (java_with_copies (java_with_write ?completed ?node None {} False) ?node new_copies)
                                   ?node
                                   written) other) < on_disk_state_order no_on_disk_state
              \<and> (\<forall>other_path copy. java_copies
                                       (java_with_recorded
                           (java_with_copies (java_with_write ?completed ?node None {} False) ?node new_copies)
                           ?node
                           written)
                                       other
                                       other_path
                                   =
                                    Some copy \<longrightarrow>
                   \<not> on_disk_state_order copy < on_disk_state_order no_on_disk_state)"
        proof (cases "other = ?node")
          case True
          have "recorded_holds new_copies written ?target"
            unfolding recorded_holds_def
          proof (intro conjI impI ballI)
            assume "written = {}"
            moreover have "path \<in> written" using prog_sub last unfolding written_def by blast
            ultimately show "?target = no_on_disk_state" by simp
          next
            fix other_path
            assume in_written: "other_path \<in> written"
            have "new_copies other_path = Some ?target"
            proof (cases "other_path = path")
              case True
              then show ?thesis unfolding new_copies_def by simp
            next
              case False
              then have "other_path \<notin> java_remaining state ?node" using last by simp
              from prog_hold[OF in_written[unfolded written_def] this] False
              show ?thesis
                unfolding new_copies_def using completed_copies by simp
            qed
            then show "(\<exists>copy. new_copies other_path = Some copy
                               \<and> \<not> on_disk_state_order copy < on_disk_state_order ?target
                               \<and> on_disk_term ?target \<le> on_disk_term copy)
                       \<or> (new_copies other_path = None \<and> ?target = no_on_disk_state)"
              by auto
          qed
          moreover have "\<And>other_path copy. new_copies other_path = Some copy \<Longrightarrow>
                           \<not> on_disk_state_order copy < on_disk_state_order no_on_disk_state"
          proof -
            fix other_path copy
            assume "new_copies other_path = Some copy"
            then show "\<not> on_disk_state_order copy < on_disk_state_order no_on_disk_state"
              unfolding new_copies_def
              using target_above old_copies_above completed_copies by (cases "other_path = path") auto
          qed
          ultimately show ?thesis
            using True completed_started completed_active target_above by simp
        next
          case False
          have same_node: "java_node ?completed other = java_node state other"
            by (rule java_complete_other[OF wa(1) False])
          note fields = java_node_fields[OF same_node]
          from other_started have "java_started ?completed other" using False by simp
          then have "java_started state other" using fields(5) by simp
          then show ?thesis
            using recorded False fields unfolding recorded_ok_def by simp
        qed
      qed
    next
      case more: False
      let ?new_copies = "(java_copies state ?node)(path := Some ?target)"
      have call: "java_call state (Java_Writer_completeCommit action path)
                  = java_with_guarantee
                      (java_with_write
                           (java_with_copies state ?node ?new_copies)
                           ?node (Some (action, ?target)) (java_remaining state ?node - {path}) False)
                      ?node"
        using complete_commit_more[OF writer pending nf pa more] by simp
      have mid: "recorded_ok (java_with_write
                           (java_with_copies state ?node ?new_copies)
                           ?node (Some (action, ?target)) (java_remaining state ?node - {path}) False)"
        unfolding recorded_ok_def
      proof (intro allI impI)
        fix other
        assume other_started: "java_started (java_with_write (java_with_copies state ?node ?new_copies)
                                               ?node (Some (action, ?target)) (java_remaining state ?node - {path}) False) other"
        then have other_started_before: "java_started state other" by simp
        show "java_active (java_with_write (java_with_copies state ?node ?new_copies)
                               ?node (Some (action, ?target)) (java_remaining state ?node - {path}) False) other \<noteq> {}
              \<and> recorded_holds
                    (java_copies (java_with_write (java_with_copies state ?node ?new_copies)
                                      ?node (Some (action, ?target)) (java_remaining state ?node - {path}) False) other)
                    (java_recorded (java_with_write (java_with_copies state ?node ?new_copies)
                                        ?node (Some (action, ?target)) (java_remaining state ?node - {path}) False) other)
                    (java_persisted_state (java_with_write (java_with_copies state ?node ?new_copies)
                                    ?node (Some (action, ?target)) (java_remaining state ?node - {path}) False) other)
              \<and> \<not> on_disk_state_order (java_persisted_state (java_with_write (java_with_copies state ?node ?new_copies)
                                   ?node (Some (action, ?target)) (java_remaining state ?node - {path}) False) other)
                  < on_disk_state_order no_on_disk_state
              \<and> (\<forall>other_path copy. java_copies
                                       (java_with_write (java_with_copies state ?node ?new_copies)
                           ?node (Some (action, ?target)) (java_remaining state ?node - {path}) False)
                                       other
                                       other_path
                                   =
                                    Some copy \<longrightarrow>
                   \<not> on_disk_state_order copy < on_disk_state_order no_on_disk_state)"
        proof (cases "other = ?node")
          case True
          have "recorded_holds ?new_copies (java_recorded state ?node) (java_persisted_state state ?node)"
            using old_holds rank_target term_target unfolding recorded_holds_def
            by (auto simp: not_less)
          moreover have "\<And>other_path copy. ?new_copies other_path = Some copy \<Longrightarrow>
                           \<not> on_disk_state_order copy < on_disk_state_order no_on_disk_state"
          proof -
            fix other_path copy
            assume "?new_copies other_path = Some copy"
            then show "\<not> on_disk_state_order copy < on_disk_state_order no_on_disk_state"
              using target_above old_copies_above by (cases "other_path = path") auto
          qed
          ultimately show ?thesis using True started old_active old_persisted_state_above by simp
        next
          case False
          then show ?thesis using recorded other_started_before unfolding recorded_ok_def by simp
        qed
      qed
      show ?thesis unfolding call by (rule recorded_ok_more_guarantee[OF started target refl mid])
    qed
  qed
qed

lemma put_unchanged_ok:
  assumes eq: "new_state = java_put state node cond mem msgs"
  assumes role: "node_role mem = node_role (java_memory state node)"
  assumes persisted_state_same: "node_role (java_memory state node) = Master_Eligible \<Longrightarrow> persisted_state_of mem = persisted_state_of (java_memory state node)"
  assumes completed: "completed_persisted_state mem = completed_persisted_state (java_memory state node)"
  shows "recorded_ok new_state"
proof (rule recorded_ok_plain[OF recorded _ _, of _ node])
  show "plain_shape state new_state node" unfolding eq by (rule plain_shape_put)
  show "java_persisted_state new_state node = java_persisted_state state node"
    unfolding eq by (rule put_persisted_state_unchanged[OF role persisted_state_same completed])
qed

lemma recorded_ok_join:
  "recorded_ok (java_call state (Java_CoordinationState_handleJoin
                                     voter
                                     voter_role
                                     candidate
                                     join_term
                                     voter_position))"
  unfolding java_call.simps Let_def
  by (rule put_unchanged_ok[OF refl]) (simp_all add: persisted_state_of_def)

lemma recorded_ok_client_value:
  "recorded_ok (java_call state (Java_CoordinationState_handleClientValue
                                     leader
                                     new_term
                                     version
                                     new_value
                                     new_config
                                     previous_config))"
  unfolding java_call.simps Let_def
  by (rule put_unchanged_ok[OF refl]) (simp_all add: persisted_state_of_def)

lemma recorded_ok_publish_response:
  "recorded_ok (java_call state (Java_CoordinationState_handlePublishResponse
                                     voter
                                     voter_role
                                     leader
                                     position))"
  unfolding java_call.simps Let_def
  by (rule put_unchanged_ok[OF refl]) (simp_all add: persisted_state_of_def)

lemma recorded_ok_claim: "recorded_ok (java_call state (Java_AsyncPersistedState_doRun_claim node))"
  unfolding java_call.simps Let_def
  by (rule put_unchanged_ok[OF refl]) (simp_all add: persisted_state_of_def)

theorem recorded_ok_call:
  assumes contract: "java_call state action \<noteq> state \<longrightarrow> caller_contract
                                                          initial_configuration
                                                          state
                                                          action"
  shows "recorded_ok (java_call state action)"
proof (cases "java_call state action = state")
  case True
  then show ?thesis using recorded by simp
next
  case changed: False
  with contract have cc: "caller_contract initial_configuration state action" by simp
  show ?thesis
  proof (cases "write_step action")
    case False
    have ac: "action_contract initial_configuration state action"
      by (rule caller_contract_action[OF False cc copies recorded])
    show ?thesis
    proof (cases action)
      case (Java_CoordinationState_setInitialState node initial_position new_value initial_accepted initial_committed)
      then show ?thesis using recorded_ok_direct_write[OF _ cc False] by simp
    next
      case (Java_CoordinationState_handleStartJoin voter candidate new_term)
      then show ?thesis using recorded_ok_direct_write[OF _ cc False] by simp
    next
      case (Java_CoordinationState_handleJoin voter voter_role candidate join_term voter_position)
      then show ?thesis using recorded_ok_join by simp
    next
      case (Java_CoordinationState_handleClientValue leader new_term version new_value new_config previous_config)
      then show ?thesis using recorded_ok_client_value by simp
    next
      case (Java_CoordinationState_handlePublishRequest node request new_value)
      then show ?thesis using recorded_ok_direct_write[OF _ cc False] by simp
    next
      case (Java_CoordinationState_handlePublishResponse voter voter_role leader position)
      then show ?thesis using recorded_ok_publish_response by simp
    next
      case (Java_CoordinationState_handleCommit node leader position)
      then show ?thesis using recorded_ok_direct_write[OF _ cc False] by simp
    next
      case (Java_GatewayMetaState_start node new_role paths read_state)
      show ?thesis
      proof (cases "java_decommissioned state node")
        case True
        then show ?thesis using Java_GatewayMetaState_start recorded by simp
      next
        case alive: False
        from cc Java_GatewayMetaState_start have role: "new_role = Coordinating_Only
                                                        \<or> \<not> java_started state node"
          by (simp del: java_call.simps)
        from ac Java_GatewayMetaState_start have target: "start_target
                                                              initial_configuration
                                                              state
                                                              node
                                                              read_state"
          and paths: "paths \<noteq> {}" by simp_all
        have unstarted_read: "\<not> java_started state node \<Longrightarrow> read_state = no_on_disk_state"
          using target unfolding start_target_def by blast
        have persisted: "node_role ((memory_of_persisted_state new_role read_state)\<lparr>ephemeral_id := Suc (java_ephemeral_id state node)\<rparr>) \<noteq> Coordinating_Only \<Longrightarrow>
                         running_persisted_state ((memory_of_persisted_state new_role read_state)\<lparr>ephemeral_id := Suc (java_ephemeral_id state node)\<rparr>)
                          unstarted_persisted_state
                         = (if new_role = Coordinating_Only then java_persisted_state state node else read_state)"
          by simp
        have base: "recorded_ok
                        (java_start
                             state
                             node
                             (if new_role = Coordinating_Only then java_persisted_state state node else read_state)
                             ((memory_of_persisted_state new_role read_state)\<lparr>ephemeral_id := Suc (java_ephemeral_id state node)\<rparr>)
                             paths
                             (if new_role = Coordinating_Only then java_recorded state node else paths))"
          by (rule recorded_ok_start[OF recorded paths unstarted_read role persisted])
        have call: "java_call state action
                    = java_with_guarantee
                        (java_start
                             state
                             node
                             (if new_role = Coordinating_Only then java_persisted_state state node else read_state)
                             ((memory_of_persisted_state new_role read_state)\<lparr>ephemeral_id := Suc (java_ephemeral_id state node)\<rparr>)
                             paths
                             (if new_role = Coordinating_Only then java_recorded state node else paths))
                        node"
          using alive Java_GatewayMetaState_start by simp
        show ?thesis
        proof (cases rule: java_with_guarantee_start_cases[of state node new_role read_state "Suc (java_ephemeral_id state node)" paths])
          case same
          then show ?thesis unfolding call using base by simp
        next
          case rise
          show ?thesis unfolding call by (rule recorded_ok_rise[OF base rise(1)]) (use rise in simp_all)
        qed
      qed
    next
      case (Java_Writer_prepareCommit inner)
      then show ?thesis using False by simp
    next
      case (Java_Writer_completeCommit inner path)
      then show ?thesis using False by simp
    next
      case (Java_Writer_completeCommit_fails inner)
      then show ?thesis using False by simp
    next
      case (Java_Decommission node)
      then show ?thesis using recorded_ok_decommission[OF recorded] by simp
    next
      case (Java_AsyncPersistedState_doRun_claim node)
      then show ?thesis using recorded_ok_claim by simp
    next
      case (Java_AsyncPersistedState_doRun_setCurrentTerm node)
      then show ?thesis using recorded_ok_direct_write[OF _ cc False] by simp
    next
      case (Java_AsyncPersistedState_doRun_setLastAcceptedState node)
      then show ?thesis using recorded_ok_direct_write[OF _ cc False] by simp
    qed
  next
    case True
    then show ?thesis
    proof (cases rule: write_step_cases)
      case (Java_Writer_prepareCommit inner)
      then have prepare_contract: "caller_contract
                                       initial_configuration
                                       state
                                       (Java_Writer_prepareCommit inner)"
        using cc by simp
      from caller_contract_prepare[OF prepare_contract copies recorded]
      have wa: "write_action inner" and ac: "action_contract initial_configuration state inner" by simp_all
      have "java_call state action = state
            \<or> (\<exists>target. java_call state action
                = java_with_write
                      state
                      (action_node inner)
                      (Some (inner, target))
                      (writer_paths state inner)
                      False)
            \<or> (is_start inner
               \<and> java_started state (action_node inner)
               \<and> java_call state action
                 = java_to_starting state (action_node inner) inner (writer_paths state inner))"
        using Java_Writer_prepareCommit by (auto simp: Let_def split: if_splits)
      then show ?thesis
      proof (elim disjE)
        assume "java_call state action = state"
        then show ?thesis using recorded by simp
      next
        assume "\<exists>target. java_call state action
                = java_with_write
                      state
                      (action_node inner)
                      (Some (inner, target))
                      (writer_paths state inner)
                      False"
        then show ?thesis using recorded by auto
      next
        assume "is_start inner
                \<and> java_started state (action_node inner)
                \<and> java_call state action
                  = java_to_starting state (action_node inner) inner (writer_paths state inner)"
        then have started_node: "java_started state (action_node inner)"
          and call: "java_call state action
                     = java_to_starting state (action_node inner) inner (writer_paths state inner)"
          by simp_all
        show ?thesis unfolding call by (rule recorded_ok_to_starting[OF started_node])
      qed
    next
      case (Java_Writer_completeCommit inner path)
      then have wa: "write_action inner" and ac: "action_contract initial_configuration state inner"
        using cc by simp_all
      show ?thesis unfolding Java_Writer_completeCommit by (rule recorded_ok_write_path[OF wa ac])
    next
      case (Java_Writer_completeCommit_fails inner)
      then show ?thesis using recorded by (simp add: Let_def split: if_splits)
    qed
  qed
qed

text \<open>
  \<^bold>\<open>The target of a write is the persisted state that the call returns, in every reachable state.\<close> A call that does not write, which the
  contract allows only on a node that is not making a write, or on a worker that is writing, does not change the persisted state that the
  node persisted (\<open>plain_call_persisted_state\<close>). A write of a master-eligible node is made in the steps, and the node does nothing else,
  so what the call computes does not change until it returns. A worker writes what it has claimed, which no other call
  of the node changes (\<open>worker_plain_conflict\<close>, \<open>plain_call_fields\<close>). The steps store the target in the
  first step and keep it.
\<close>

lemma plain_call_persisted_state:
  assumes contract: "java_call state action \<noteq> state \<longrightarrow> caller_contract
                                                          initial_configuration
                                                          state
                                                          action"
  assumes nonstep: "\<not> write_step action" "\<not> is_start action" "\<And>node. action \<noteq> Java_Decommission node"
  shows "java_persisted_state (java_call state action) (action_node action) = java_persisted_state state (action_node action)"
proof (cases "java_call state action = state")
  case True
  then show ?thesis by simp
next
  case False
  with contract have cc: "caller_contract initial_configuration state action" by simp
  show ?thesis
  proof (cases "write_action action")
    case True
    have "\<not> (write_action action \<and> java_call_target state action \<noteq> None)"
      using cc nonstep by (cases action) (simp_all del: java_call.simps)
    then have "java_call_target state action = None" using True by blast
    then show ?thesis using java_call_target_none_persisted[OF True nonstep(2)] by blast
  next
    case nonwrite: False
    show ?thesis
    proof (cases action)
      case (Java_CoordinationState_handleJoin voter voter_role candidate join_term voter_position)
      show ?thesis
        unfolding Java_CoordinationState_handleJoin java_call.simps action_node.simps Let_def
        by (rule put_persisted_state_unchanged) (simp_all add: persisted_state_of_def)
    next
      case (Java_CoordinationState_handleClientValue leader new_term version new_value new_config previous_config)
      show ?thesis
        unfolding Java_CoordinationState_handleClientValue java_call.simps action_node.simps Let_def
        by (rule put_persisted_state_unchanged) (simp_all add: persisted_state_of_def)
    next
      case (Java_CoordinationState_handlePublishResponse voter voter_role leader position)
      show ?thesis
        unfolding Java_CoordinationState_handlePublishResponse java_call.simps action_node.simps Let_def
        by (rule put_persisted_state_unchanged) (simp_all add: persisted_state_of_def)
    next
      case (Java_AsyncPersistedState_doRun_claim node)
      show ?thesis
        unfolding Java_AsyncPersistedState_doRun_claim java_call.simps action_node.simps Let_def
        by (rule put_persisted_state_unchanged) (simp_all add: persisted_state_of_def)
    qed (use nonwrite nonstep in simp_all)
  qed
qed

theorem writer_target_ok_call:
  assumes contract: "java_call state action \<noteq> state \<longrightarrow> caller_contract
                                                          initial_configuration
                                                          state
                                                          action"
  shows "writer_target_ok (java_call state action)"
  unfolding writer_target_ok_def
proof
  fix node
  have old: "writer_target_at state node" using writer unfolding writer_target_ok_def by blast
  show "writer_target_at (java_call state action) node"
  proof (cases "java_call state action = state")
    case True
    then show ?thesis using old by simp
  next
    case changed: False
    then have cc: "caller_contract initial_configuration state action" using contract by simp
    show ?thesis
    proof (cases "node = action_node action")
      case other: False
      have "java_node (java_call state action) node = java_node state node"
        by (rule java_call_other_node) (use other in simp)
      then show ?thesis by (rule writer_target_at_frame[OF _ old])
    next
      case same: True
      show ?thesis unfolding writer_target_at_def
      proof (intro allI)
        fix pending_action target
        show "java_pending (java_call state action) node = Some pending_action
              \<and> java_target (java_call state action) node = Some target \<longrightarrow>
              write_action pending_action
              \<and> action_node pending_action = node
              \<and> (\<not> java_failed (java_call state action) node \<longrightarrow>
                   (is_start pending_action \<longrightarrow> target = java_persisted_state (java_complete (java_call state action) pending_action) node)
                   \<and> (\<not> is_start pending_action \<longrightarrow> java_call_target (java_call state action) pending_action = Some target)
                   \<and> (worker_action pending_action \<longrightarrow> target \<noteq> java_persisted_state (java_call state action) node))"
        proof (intro impI)
          assume pend: "java_pending (java_call state action) node = Some pending_action
                        \<and> java_target (java_call state action) node = Some target"
          show "write_action pending_action
                \<and> action_node pending_action = node
                \<and> (\<not> java_failed (java_call state action) node \<longrightarrow>
                     (is_start pending_action \<longrightarrow> target = java_persisted_state (java_complete (java_call state action) pending_action) node)
                     \<and> (\<not> is_start pending_action \<longrightarrow> java_call_target (java_call state action) pending_action = Some target)
                     \<and> (worker_action pending_action \<longrightarrow> target \<noteq> java_persisted_state (java_call state action) node))"
          proof (cases "write_step action")
            case nonstep: False
            show ?thesis
            proof (cases "is_start action")
              case True
              then obtain start_node new_role paths read_state where act: "action = Java_GatewayMetaState_start
                                                                                        start_node
                                                                                        new_role
                                                                                        paths
                                                                                        read_state"
                by (cases action) simp_all
              have alive: "\<not> java_decommissioned state start_node" using changed act by auto
              have "java_pending (java_call state action) node = None" using alive act same by simp
              with pend show ?thesis by simp
            next
              case nonstart: False
              show ?thesis
              proof (cases "\<exists>decommissioned. action = Java_Decommission decommissioned")
                case True
                then obtain decommissioned where act: "action = Java_Decommission decommissioned" by blast
                have "java_pending (java_call state action) node = None"
                  using act same by (simp add: java_pending_def)
                with pend show ?thesis by simp
              next
                case False
                then have not_decommission: "\<And>decommissioned. action \<noteq> Java_Decommission decommissioned" by blast
                have shape: "plain_shape state (java_call state action) (action_node action)"
                  by (rule plain_shape_call[OF nonstep nonstart not_decommission])
                then obtain new_persisted_state new_memory new_messages
                  where run: "java_running state node"
                    and eq: "java_call state action = (java_set
                                                           state
                                                           node
                                                           new_persisted_state
                                                           new_memory)\<lparr>java_messages := new_messages\<rparr>"
                  using changed same unfolding plain_shape_def by blast
                have s_pend: "java_pending state node = Some pending_action
                              \<and> java_target state node = Some target"
                  using pend eq by simp
                have failed_eq: "java_failed (java_call state action) node = java_failed state node"
                  using eq by simp
                from old s_pend have old_write: "write_action pending_action" "action_node pending_action = node"
                  and old_target: "\<not> java_failed state node \<Longrightarrow>
                                     (is_start pending_action \<longrightarrow> target = java_persisted_state (java_complete state pending_action) node)
                                     \<and> (\<not> is_start pending_action \<longrightarrow> java_call_target state pending_action = Some target)
                                     \<and> (worker_action pending_action \<longrightarrow> target \<noteq> java_persisted_state state node)"
                  unfolding writer_target_at_def by blast+
                have last: "\<not> java_failed (java_call state action) node \<Longrightarrow>
                              (is_start pending_action \<longrightarrow> target = java_persisted_state (java_complete (java_call state action) pending_action) node)
                              \<and> (\<not> is_start pending_action \<longrightarrow> java_call_target (java_call state action) pending_action = Some target)
                              \<and> (worker_action pending_action \<longrightarrow> target \<noteq> java_persisted_state (java_call state action) node)"
                proof -
                  assume nf': "\<not> java_failed (java_call state action) node"
                  then have nf: "\<not> java_failed state node" using failed_eq by simp
                  have worker: "worker_action pending_action"
                    using caller_contract_plain[OF nonstep nonstart cc] s_pend nf same by auto
                  have not_start: "\<not> is_start pending_action" using worker by (cases pending_action) simp_all
                  have t_eq: "target = java_persisted_state (java_complete state pending_action) node"
                    by (rule writer_target_persisted[OF writer s_pend[THEN conjunct1] s_pend[THEN conjunct2] nf])
                  have t_ne: "target \<noteq> java_persisted_state state node" using old_target[OF nf] worker by blast
                  have t_call: "target = java_persisted_state (java_call state pending_action) node"
                    using t_eq not_start by (simp add: java_complete_nonstart)
                  have persisted_state_same: "java_persisted_state (java_call state action) node = java_persisted_state state node"
                    using plain_call_persisted_state[OF contract nonstep nonstart not_decommission] same by simp
                  have fields: "node_role (java_memory state node) = node_role (java_memory (java_call state action) node)
                                \<and> claimed_term (java_memory state node) = claimed_term (java_memory (java_call state action) node)
                                \<and> claimed_state (java_memory state node) = claimed_state (java_memory (java_call state action) node)"
                  proof (cases "(\<exists>n. action = Java_AsyncPersistedState_doRun_claim n)
                                \<or> (\<exists>n. action = Java_AsyncPersistedState_doRun_setCurrentTerm n)
                                \<or> (\<exists>n. action = Java_AsyncPersistedState_doRun_setLastAcceptedState n)")
                    case True
                    have "False"
                      by (rule worker_plain_conflict[OF worker old_write(2) t_call t_ne _ _ changed cc])
                         (use True same in simp_all)
                    then show ?thesis by simp
                  next
                    case False
                    then have "node_role (java_memory (java_call state action) (action_node action))
                               = node_role (java_memory state (action_node action))
                               \<and> claimed_term (java_memory (java_call state action) (action_node action))
                                 = claimed_term (java_memory state (action_node action))
                               \<and> claimed_state (java_memory (java_call state action) (action_node action))
                                 = claimed_state (java_memory state (action_node action))"
                      by (intro plain_call_fields[OF nonstep nonstart not_decommission]) blast+
                    then show ?thesis using same by simp
                  qed
                  have running: "java_running state node = java_running (java_call state action) node"
                    using run eq by (simp add: java_running_def java_set_def)
                  have "java_persisted_state (java_call state pending_action) node
                        = java_persisted_state (java_call (java_call state action) pending_action) node"
                    by (rule java_call_worker_persisted_state_local[OF worker old_write(2) running])
                       (use fields persisted_state_same in simp_all)
                  then have c: "target = java_persisted_state (java_call (java_call state action) pending_action) node"
                    using t_call by simp
                  have ne': "target \<noteq> java_persisted_state (java_call state action) node"
                    using t_ne persisted_state_same by simp
                  have callne': "java_call (java_call state action) pending_action \<noteq> java_call state action"
                    using c ne' by auto
                  have wct: "java_call_target (java_call state action) pending_action = Some target"
                    using worker_call_target[OF worker callne'] c ne' old_write(2) by simp
                  show "(is_start pending_action \<longrightarrow> target = java_persisted_state (java_complete (java_call state action) pending_action) node)
                        \<and> (\<not> is_start pending_action \<longrightarrow> java_call_target (java_call state action) pending_action = Some target)
                        \<and> (worker_action pending_action \<longrightarrow> target \<noteq> java_persisted_state (java_call state action) node)"
                    using not_start wct ne' by blast
                qed
                show ?thesis using old_write last by blast
              qed
            qed
          next
            case step: True
            show ?thesis
              using step
            proof (cases rule: write_step_cases)
              case (Java_Writer_prepareCommit inner)
              have n_eq: "node = action_node inner" using same Java_Writer_prepareCommit by simp
              from prepare_shape[of state inner] show ?thesis
              proof (elim disjE conjE)
                assume "java_call state (Java_Writer_prepareCommit inner) = state"
                then show ?thesis using changed Java_Writer_prepareCommit by simp
              next
                assume "\<exists>prepared. \<not> is_start inner
                                   \<and> write_action inner
                                   \<and> java_started state (action_node inner)
                                   \<and> java_call_target state inner = Some prepared
                                   \<and> java_call state inner \<noteq> state
                                   \<and> java_call state (Java_Writer_prepareCommit inner)
                                     = java_with_write
                                           state
                                           (action_node inner)
                                           (Some (inner, prepared))
                                           (writer_paths state inner)
                                           False"
                then obtain prepared where ns: "\<not> is_start inner" and wa: "write_action inner"
                  and started: "java_started state (action_node inner)"
                  and tgt_call: "java_call_target state inner = Some prepared"
                  and callne: "java_call state inner \<noteq> state"
                  and call_eq: "java_call state (Java_Writer_prepareCommit inner)
                                = java_with_write
                                      state
                                      (action_node inner)
                                      (Some (inner, prepared))
                                      (writer_paths state inner)
                                      False"
                  by blast
                have call_eq': "java_call state action
                                = java_with_write
                                      state
                                      node
                                      (Some (inner, prepared))
                                      (writer_paths state inner)
                                      False"
                  using call_eq n_eq Java_Writer_prepareCommit by simp
                have started': "java_started state node" using started n_eq by simp
                have P: "java_pending (java_call state action) node = Some inner
                         \<and> java_target (java_call state action) node = Some prepared"
                  using call_eq' started' by simp
                have pa: "pending_action = inner" using pend P by simp
                have tg: "target = prepared" using pend P by (metis option.inject)
                have tl: "java_call_target (java_call state action) inner = java_call_target state inner"
                  by (rule sym, rule java_call_target_local[OF wa ns])
                     (use call_eq' started' n_eq in simp_all)
                have persisted_state_same: "java_persisted_state (java_call state action) node = java_persisted_state state node"
                  using call_eq' by simp
                have prepared_eq: "prepared = java_persisted_state (java_call state inner) node"
                  using java_call_target_persisted[OF wa ns tgt_call] n_eq by simp
                have nf: "\<not> java_failed (java_call state action) node \<Longrightarrow>
                            (is_start pending_action \<longrightarrow> target = java_persisted_state (java_complete (java_call state action) pending_action) node)
                            \<and> (\<not> is_start pending_action \<longrightarrow> java_call_target (java_call state action) pending_action = Some target)
                            \<and> (worker_action pending_action \<longrightarrow> target \<noteq> java_persisted_state (java_call state action) node)"
                proof -
                  have "worker_action pending_action \<longrightarrow> target \<noteq> java_persisted_state (java_call state action) node"
                  proof
                    assume worker: "worker_action pending_action"
                    then have worker_inner: "worker_action inner" using pa by simp
                    have "java_persisted_state (java_call state inner) (action_node inner) \<noteq> java_persisted_state state (action_node inner)"
                      using worker_call_target[OF worker_inner callne] tgt_call by (auto split: if_splits)
                    then show "target \<noteq> java_persisted_state (java_call state action) node"
                      using tg prepared_eq persisted_state_same n_eq by simp
                  qed
                  then show "(is_start pending_action \<longrightarrow> target = java_persisted_state (java_complete (java_call state action) pending_action) node)
                             \<and> (\<not> is_start pending_action \<longrightarrow> java_call_target (java_call state action) pending_action = Some target)
                             \<and> (worker_action pending_action \<longrightarrow> target \<noteq> java_persisted_state (java_call state action) node)"
                    using pa ns tl tgt_call tg by simp
                qed
                show ?thesis using pa wa n_eq nf by blast
              next
                assume st: "is_start inner" and wa: "write_action inner"
                  and started: "java_started state (action_node inner)"
                  and call_eq: "java_call state (Java_Writer_prepareCommit inner)
                                = java_to_starting
                                      state
                                      (action_node inner)
                                      inner
                                      (writer_paths state inner)"
                have call_eq': "java_call state action
                                = java_to_starting state node inner (writer_paths state inner)"
                  using call_eq n_eq Java_Writer_prepareCommit by simp
                have started': "java_started state node" using started n_eq by simp
                have same_fields: "java_pending (java_call state action) node = Some inner"
                  "java_target (java_call state action) node = Some (start_on_disk_state inner)"
                  "java_failed (java_call state action) node = False"
                  using java_to_starting_same[OF started', of inner "writer_paths state inner"] call_eq' by simp_all
                have pa: "pending_action = inner" using pend same_fields by simp
                have tg: "target = start_on_disk_state inner" using pend same_fields by (metis option.inject)
                obtain start_node new_role paths read_state where inner_def: "inner = Java_GatewayMetaState_start
                                                                                          start_node
                                                                                          new_role
                                                                                          paths
                                                                                          read_state"
                  using st by (cases inner) simp_all
                have not_coordinating: "new_role \<noteq> Coordinating_Only" using wa inner_def by simp
                have "java_persisted_state (java_complete (java_call state action) inner) node = read_state"
                  using inner_def n_eq not_coordinating by (simp add: java_complete_start)
                then show ?thesis using pa tg wa n_eq inner_def same_fields by simp
              qed
            next
              case (Java_Writer_completeCommit inner path)
              have n_eq: "node = action_node inner" using same Java_Writer_completeCommit by simp
              show ?thesis
              proof (cases "java_pending state (action_node inner) = Some inner
                            \<and> \<not> java_failed state (action_node inner)
                            \<and> path \<in> java_remaining state (action_node inner)")
                case False
                then have "java_call state action = state" using Java_Writer_completeCommit by (auto simp: Let_def)
                with changed show ?thesis by simp
              next
                case True
                then have pending: "java_pending state (action_node inner) = Some inner"
                  and nf: "\<not> java_failed state (action_node inner)"
                  and path_in: "path \<in> java_remaining state (action_node inner)" by simp_all
                obtain stored where stored: "java_target state (action_node inner) = Some stored"
                  using java_pending_target[OF pending] by blast
                from old pending stored n_eq nf have old_write: "write_action inner"
                  and old_nonstart: "\<not> is_start inner \<longrightarrow> java_call_target state inner = Some stored"
                  and old_worker: "worker_action inner \<longrightarrow> stored \<noteq> java_persisted_state state (action_node inner)"
                  unfolding writer_target_at_def by blast+
                have old_target: "stored = java_persisted_state (java_complete state inner) (action_node inner)"
                  by (rule writer_target_persisted[OF writer pending stored nf])
                show ?thesis
                proof (cases "java_remaining state (action_node inner) = {path}")
                  case is_last: True
                  have "java_pending (java_call state action) node = None"
                    using complete_commit_last[OF writer pending nf path_in is_last] Java_Writer_completeCommit n_eq
                    by simp
                  with pend show ?thesis by simp
                next
                  case not_last: False
                  have call_eq: "java_call state action
                                 = java_with_guarantee
                                     (java_with_write
                                          (java_with_copies
                                               state
                                               (action_node inner)
                                               ((java_copies state (action_node inner))
                                                (path \<mapsto> java_persisted_state (java_complete state inner) (action_node inner))))
                                          (action_node inner)
                                          (Some (inner, java_persisted_state (java_complete state inner) (action_node inner)))
                                          (java_remaining state (action_node inner) - {path})
                                          False)
                                     (action_node inner)"
                    using complete_commit_more[OF writer pending nf path_in not_last] Java_Writer_completeCommit by simp
                  have started: "java_started state (action_node inner)"
                    by (rule java_pending_started) (simp add: pending)
                  have P: "java_pending (java_call state action) node = Some inner
                           \<and> java_target (java_call state action) node
                             = Some (java_persisted_state (java_complete state inner) node)"
                    using call_eq started n_eq by simp
                  have pa: "pending_action = inner" using pend P by simp
                  have tg: "target = java_persisted_state (java_complete state inner) node" using pend P by (metis option.inject)
                  have stored_eq: "stored = target" using tg old_target n_eq by simp
                  have local_worker: "(is_start inner \<longrightarrow> java_persisted_state (java_complete state inner) node
                                          = java_persisted_state (java_complete (java_call state action) inner) node)
                                      \<and> (\<not> is_start inner \<longrightarrow> java_call_target (java_call state action) inner = java_call_target state inner)
                                      \<and> (worker_action inner \<longrightarrow> stored \<noteq> java_persisted_state (java_call state action) node)"
                  proof (cases "stored_node state node")
                    case not_stored: False
                    have eq0: "java_call state action
                               = java_with_write
                                     (java_with_copies
                                          state
                                          (action_node inner)
                                          ((java_copies state (action_node inner))
                                           (path \<mapsto> java_persisted_state (java_complete state inner) (action_node inner))))
                                     (action_node inner)
                                     (Some (inner, java_persisted_state (java_complete state inner) (action_node inner)))
                                     (java_remaining state (action_node inner) - {path})
                                     False"
                      using call_eq not_stored n_eq by (simp add: java_with_guarantee_noop)
                    have local: "java_persisted_state (java_complete state inner) node
                                 = java_persisted_state (java_complete (java_call state action) inner) node"
                      by (rule java_complete_persisted_state_local[OF old_write n_eq[symmetric]])
                         (use eq0 n_eq started in simp_all)
                    have tl: "\<not> is_start inner \<Longrightarrow> java_call_target (java_call state action) inner = java_call_target state inner"
                      by (rule sym, rule java_call_target_local[OF old_write])
                         (use eq0 n_eq started in simp_all)
                    have persisted_state_same: "java_persisted_state (java_call state action) node = java_persisted_state state node"
                      using eq0 by simp
                    show ?thesis using local tl old_worker persisted_state_same n_eq by auto
                  next
                    case stored_yes: True
                    have shape: "\<forall>action. java_pending state node = Some action \<longrightarrow> (is_start action \<longleftrightarrow> \<not> java_running state node)"
                      using pending_shape unfolding pending_shape_ok_def pending_shape_at_def by blast
                    have pending_node: "java_pending state node = Some inner" using pending n_eq by simp
                    show ?thesis
                    proof (cases "java_running state node")
                      case running: True
                      have role: "node_role (java_memory state node) = Coordinating_Only" by (rule stored_node_running[OF running stored_yes])
                      have nonstart: "\<not> is_start inner" using shape running pending_node by blast
                      have mem_same: "java_memory (java_call state action) node = java_memory state node"
                        using call_eq running n_eq by simp
                      have running_next: "java_running (java_call state action) node" using call_eq running n_eq by simp
                      have tl: "java_call_target (java_call state action) inner = java_call_target state inner"
                        by (rule sym, rule java_call_target_local_coord[OF old_write nonstart])
                           (use role running running_next mem_same n_eq in simp_all)
                      have not_worker: "\<not> worker_action inner"
                      proof
                        assume worker: "worker_action inner"
                        from old_nonstart nonstart
                        have some: "java_call_target state inner = Some stored" by blast
                        have role': "node_role (java_memory state (action_node inner)) = Coordinating_Only" using role n_eq by simp
                        from coord_call_cases[OF role' old_write nonstart]
                        show False
                        proof (elim disjE exE conjE)
                          assume "java_call_target state inner = None"
                          then show False using some by simp
                        next
                          fix leader position startup_term startup_position
                          assume "inner = Java_CoordinationState_handleCommit
                                              (action_node inner)
                                              leader
                                              position"
                          then show False using worker by (cases inner) simp_all
                        qed
                      qed
                      show ?thesis using nonstart tl not_worker by simp
                    next
                      case not_running: False
                      with shape pending_node have start_inner: "is_start inner" by blast
                      then obtain start_node new_role paths read_state where inner_def:
                        "inner = Java_GatewayMetaState_start start_node new_role paths read_state" by (cases inner) simp_all
                      have not_coord: "new_role \<noteq> Coordinating_Only" using old_write inner_def by simp
                      have lhs: "java_persisted_state (java_complete state inner) node = read_state"
                        using inner_def n_eq not_coord by (simp add: java_complete_start)
                      have rhs: "java_persisted_state (java_complete (java_call state action) inner) node = read_state"
                        using inner_def n_eq not_coord by (simp add: java_complete_start)
                      show ?thesis using lhs rhs inner_def by simp
                    qed
                  qed
                  show ?thesis
                    using pa tg old_write n_eq stored_eq old_nonstart local_worker by auto
                qed
              qed
            next
              case (Java_Writer_completeCommit_fails inner)
              have n_eq: "node = action_node inner" using same Java_Writer_completeCommit_fails by simp
              show ?thesis
              proof (cases "java_pending state (action_node inner) = Some inner
                            \<and> \<not> java_failed state (action_node inner)")
                case False
                then have "java_call state action = state"
                  using Java_Writer_completeCommit_fails by (auto simp: Let_def)
                with changed show ?thesis by simp
              next
                case True
                then have call_eq: "java_call state action
                                    = java_with_write
                                          state
                                          (action_node inner)
                                          (java_writing state (action_node inner))
                                          (java_remaining state (action_node inner))
                                          True"
                  using Java_Writer_completeCommit_fails by (simp add: Let_def)
                have started: "java_started state node"
                  using True n_eq java_pending_started by auto
                have fields: "java_pending (java_call state action) node = java_pending state node"
                  "java_target (java_call state action) node = java_target state node"
                  "java_failed (java_call state action) node"
                  using call_eq started n_eq by (simp_all add: java_pending_writing java_target_writing)
                with pend have s_pend: "java_pending state node = Some pending_action
                                        \<and> java_target state node = Some target" by simp
                from old s_pend have "write_action pending_action" "action_node pending_action = node"
                  unfolding writer_target_at_def by blast+
                then show ?thesis using fields(3) by simp
              qed
            qed
          qed
        qed
      qed
    qed
  qed
qed

text \<open>
  \<^bold>\<open>The progress of a write.\<close> The first step makes every path of the write remaining. Each later step removes the
  path that it writes from the remaining paths and writes the target to it, so the paths that are no longer remaining hold the
  target, and the paths of the write stay what they were: the active paths of a node that is making a write do not change, and a
  start has the paths that it was given. No other call of the node changes the paths, what they hold, or what the write
  has still to reach.
\<close>

theorem writer_progress_ok_call:
  assumes contract: "java_call state action \<noteq> state \<longrightarrow> caller_contract
                                                          initial_configuration
                                                          state
                                                          action"
  shows "writer_progress_ok (java_call state action)"
  unfolding writer_progress_ok_def
proof
  fix node
  have old: "writer_progress_at state node" using progress unfolding writer_progress_ok_def by blast
  show "writer_progress_at (java_call state action) node"
  proof (cases "java_call state action = state")
    case True
    then show ?thesis using old by simp
  next
    case changed: False
    show ?thesis
    proof (cases "node = action_node action")
      case other: False
      have "java_node (java_call state action) node = java_node state node"
        by (rule java_call_other_node) (use other in simp)
      then show ?thesis by (rule writer_progress_at_frame[OF _ old])
    next
      case same: True
      show ?thesis unfolding writer_progress_at_def
      proof (intro allI)
        fix pending_action target
        show "java_pending (java_call state action) node = Some pending_action
              \<and> java_target (java_call state action) node = Some target \<longrightarrow>
              action_node pending_action = node
              \<and> java_remaining (java_call state action) node \<subseteq> writer_paths (java_call state action) pending_action
              \<and> (\<forall>path\<in>writer_paths (java_call state action) pending_action.
                   path \<notin> java_remaining (java_call state action) node \<longrightarrow>
                   java_copies (java_call state action) node path = Some target)"
        proof (intro impI)
          assume pend: "java_pending (java_call state action) node = Some pending_action
                        \<and> java_target (java_call state action) node = Some target"
          show "action_node pending_action = node
                \<and> java_remaining (java_call state action) node \<subseteq> writer_paths (java_call state action) pending_action
                \<and> (\<forall>path\<in>writer_paths (java_call state action) pending_action.
                     path \<notin> java_remaining (java_call state action) node \<longrightarrow>
                     java_copies (java_call state action) node path = Some target)"
          proof (cases "write_step action")
            case nonstep: False
            show ?thesis
            proof (cases "is_start action")
              case True
              then obtain start_node new_role paths read_state where act: "action = Java_GatewayMetaState_start
                                                                                        start_node
                                                                                        new_role
                                                                                        paths
                                                                                        read_state"
                by (cases action) simp_all
              have alive: "\<not> java_decommissioned state start_node" using changed act by auto
              have "java_pending (java_call state action) node = None" using alive act same by simp
              with pend show ?thesis by simp
            next
              case nonstart: False
              show ?thesis
              proof (cases "\<exists>decommissioned. action = Java_Decommission decommissioned")
                case True
                then obtain decommissioned where act: "action = Java_Decommission decommissioned" by blast
                have "java_pending (java_call state action) node = None"
                  using act same by (simp add: java_pending_def)
                with pend show ?thesis by simp
              next
                case False
                then have not_decommission: "\<And>decommissioned. action \<noteq> Java_Decommission decommissioned" by blast
                have shape: "plain_shape state (java_call state action) (action_node action)"
                  by (rule plain_shape_call[OF nonstep nonstart not_decommission])
                then obtain new_persisted_state new_memory new_messages
                  where eq: "java_call state action = (java_set
                                                           state
                                                           node
                                                           new_persisted_state
                                                           new_memory)\<lparr>java_messages := new_messages\<rparr>"
                  using changed same unfolding plain_shape_def by blast
                have s_pend: "java_pending state node = Some pending_action
                              \<and> java_target state node = Some target"
                  using pend eq by simp
                have fields: "java_remaining (java_call state action) node = java_remaining state node"
                  "java_copies (java_call state action) node = java_copies state node"
                  "java_active (java_call state action) node = java_active state node"
                  using eq by simp_all
                from old s_pend have old_prog: "action_node pending_action = node"
                  "java_remaining state node \<subseteq> writer_paths state pending_action"
                  "\<And>path. path \<in> writer_paths state pending_action \<Longrightarrow> path \<notin> java_remaining state node
                     \<Longrightarrow> java_copies state node path = Some target"
                  unfolding writer_progress_at_def by auto
                have paths: "writer_paths (java_call state action) pending_action = writer_paths state pending_action"
                  by (rule writer_paths_same) (use old_prog(1) fields(3) in simp)
                show ?thesis using old_prog paths fields by auto
              qed
            qed
          next
            case step: True
            show ?thesis
              using step
            proof (cases rule: write_step_cases)
              case (Java_Writer_prepareCommit inner)
              have n_eq: "node = action_node inner" using same Java_Writer_prepareCommit by simp
              from prepare_shape[of state inner] show ?thesis
              proof (elim disjE conjE)
                assume "java_call state (Java_Writer_prepareCommit inner) = state"
                then show ?thesis using changed Java_Writer_prepareCommit by simp
              next
                assume "\<exists>prepared. \<not> is_start inner
                                   \<and> write_action inner
                                   \<and> java_started state (action_node inner)
                                   \<and> java_call_target state inner = Some prepared
                                   \<and> java_call state inner \<noteq> state
                                   \<and> java_call state (Java_Writer_prepareCommit inner)
                                     = java_with_write
                                           state
                                           (action_node inner)
                                           (Some (inner, prepared))
                                           (writer_paths state inner)
                                           False"
                then obtain prepared where ns: "\<not> is_start inner" and wa: "write_action inner"
                  and started: "java_started state (action_node inner)"
                  and call_eq: "java_call state (Java_Writer_prepareCommit inner)
                                = java_with_write
                                      state
                                      (action_node inner)
                                      (Some (inner, prepared))
                                      (writer_paths state inner)
                                      False"
                  by blast
                have call_eq': "java_call state action
                                = java_with_write
                                      state
                                      node
                                      (Some (inner, prepared))
                                      (writer_paths state inner)
                                      False"
                  using call_eq n_eq Java_Writer_prepareCommit by simp
                have started': "java_started state node" using started n_eq by simp
                have P: "java_pending (java_call state action) node = Some inner"
                  using call_eq' started' by simp
                with pend have pa: "pending_action = inner" by simp
                have rem: "java_remaining (java_call state action) node = writer_paths state inner"
                  using call_eq' started' by simp
                have paths: "writer_paths (java_call state action) inner = writer_paths state inner"
                  by (rule writer_paths_same) (use call_eq' n_eq in simp)
                show ?thesis using pa n_eq rem paths by auto
              next
                assume st: "is_start inner" and wa: "write_action inner"
                  and started: "java_started state (action_node inner)"
                  and call_eq: "java_call state (Java_Writer_prepareCommit inner)
                                = java_to_starting
                                      state
                                      (action_node inner)
                                      inner
                                      (writer_paths state inner)"
                have call_eq': "java_call state action
                                = java_to_starting state node inner (writer_paths state inner)"
                  using call_eq n_eq Java_Writer_prepareCommit by simp
                have started': "java_started state node" using started n_eq by simp
                have same_fields: "java_pending (java_call state action) node = Some inner"
                  "java_remaining (java_call state action) node = writer_paths state inner"
                  using java_to_starting_same[OF started', of inner "writer_paths state inner"] call_eq' by simp_all
                with pend have pa: "pending_action = inner" by simp
                have paths: "writer_paths (java_call state action) inner = writer_paths state inner"
                  by (rule writer_paths_same) (use call_eq' n_eq st java_to_starting_same[OF started'] in simp)
                show ?thesis using pa n_eq same_fields(2) paths by auto
              qed
            next
              case (Java_Writer_completeCommit inner path)
              have n_eq: "node = action_node inner" using same Java_Writer_completeCommit by simp
              show ?thesis
              proof (cases "java_pending state (action_node inner) = Some inner
                            \<and> \<not> java_failed state (action_node inner)
                            \<and> path \<in> java_remaining state (action_node inner)")
                case False
                then have "java_call state action = state" using Java_Writer_completeCommit by (auto simp: Let_def)
                with changed show ?thesis by simp
              next
                case True
                then have pending: "java_pending state (action_node inner) = Some inner"
                  and nf: "\<not> java_failed state (action_node inner)"
                  and path_in: "path \<in> java_remaining state (action_node inner)" by simp_all
                obtain stored where stored: "java_target state (action_node inner) = Some stored"
                  using java_pending_target[OF pending] by blast
                have stored_eq: "stored = java_persisted_state (java_complete state inner) (action_node inner)"
                  by (rule writer_target_persisted[OF writer pending stored nf])
                have inst: "java_pending state node = Some inner
                            \<and> java_target state node = Some stored"
                  using pending stored n_eq by simp
                note old_inst = old[unfolded writer_progress_at_def, THEN spec, THEN spec, THEN mp, OF inst]
                have old_prog: "java_remaining state node \<subseteq> writer_paths state inner"
                  "\<And>other_path. other_path \<in> writer_paths state inner \<Longrightarrow> other_path \<notin> java_remaining state node
                     \<Longrightarrow> java_copies state node other_path = Some stored"
                  using old_inst by blast+
                show ?thesis
                proof (cases "java_remaining state (action_node inner) = {path}")
                  case is_last: True
                  have "java_pending (java_call state action) node = None"
                    using complete_commit_last[OF writer pending nf path_in is_last] Java_Writer_completeCommit n_eq
                    by simp
                  with pend show ?thesis by simp
                next
                  case not_last: False
                  have call_eq: "java_call state action
                                 = java_with_guarantee
                                     (java_with_write
                                          (java_with_copies
                                               state
                                               (action_node inner)
                                               ((java_copies state (action_node inner))
                                                (path \<mapsto> java_persisted_state (java_complete state inner) (action_node inner))))
                                          (action_node inner)
                                          (Some (inner, java_persisted_state (java_complete state inner) (action_node inner)))
                                          (java_remaining state (action_node inner) - {path})
                                          False)
                                     (action_node inner)"
                    using complete_commit_more[OF writer pending nf path_in not_last] Java_Writer_completeCommit by simp
                  have started: "java_started state (action_node inner)"
                    by (rule java_pending_started) (simp add: pending)
                  have P: "java_pending (java_call state action) node = Some inner
                           \<and> java_target (java_call state action) node
                             = Some (java_persisted_state (java_complete state inner) node)"
                    using call_eq started n_eq by simp
                  have pa: "pending_action = inner" using pend P by simp
                  have tg: "target = java_persisted_state (java_complete state inner) node" using pend P by (metis option.inject)
                  have paths: "writer_paths (java_call state action) inner = writer_paths state inner"
                    by (rule writer_paths_same) (use call_eq n_eq in simp)
                  have fields: "java_remaining (java_call state action) node = java_remaining state node - {path}"
                    "java_copies (java_call state action) node
                     = (java_copies state node)(path \<mapsto> java_persisted_state (java_complete state inner) node)"
                    using call_eq started n_eq by simp_all
                  show ?thesis
                    using pa tg n_eq paths fields old_prog stored_eq by auto
                qed
              qed
            next
              case (Java_Writer_completeCommit_fails inner)
              have n_eq: "node = action_node inner" using same Java_Writer_completeCommit_fails by simp
              show ?thesis
              proof (cases "java_pending state (action_node inner) = Some inner
                            \<and> \<not> java_failed state (action_node inner)")
                case False
                then have "java_call state action = state"
                  using Java_Writer_completeCommit_fails by (auto simp: Let_def)
                with changed show ?thesis by simp
              next
                case True
                then have call_eq: "java_call state action
                                    = java_with_write
                                          state
                                          (action_node inner)
                                          (java_writing state (action_node inner))
                                          (java_remaining state (action_node inner))
                                          True"
                  using Java_Writer_completeCommit_fails by (simp add: Let_def)
                have started: "java_started state node"
                  using True n_eq java_pending_started by auto
                have fields: "java_pending (java_call state action) node = java_pending state node"
                  "java_target (java_call state action) node = java_target state node"
                  "java_remaining (java_call state action) node = java_remaining state node"
                  "java_copies (java_call state action) node = java_copies state node"
                  "java_active (java_call state action) node = java_active state node"
                  using call_eq started n_eq by (simp_all add: java_pending_writing java_target_writing)
                with pend have s_pend: "java_pending state node = Some pending_action
                                        \<and> java_target state node = Some target" by simp
                from old s_pend have old_prog: "action_node pending_action = node"
                  "java_remaining state node \<subseteq> writer_paths state pending_action"
                  "\<And>other_path. other_path \<in> writer_paths state pending_action \<Longrightarrow> other_path \<notin> java_remaining state node
                     \<Longrightarrow> java_copies state node other_path = Some target"
                  unfolding writer_progress_at_def by auto
                have paths: "writer_paths (java_call state action) pending_action = writer_paths state pending_action"
                  by (rule writer_paths_same) (use old_prog(1) fields(5) in simp)
                show ?thesis using old_prog paths fields by auto
              qed
            qed
          qed
        qed
      qed
    qed
  qed
qed


lemma writer_paths_nonstart: "\<not> is_start action \<Longrightarrow> writer_paths state action = java_active state (action_node action)"
  by (cases action) simp_all

lemma java_complete_active:
  assumes wa: "write_action a"
  shows "java_active (java_complete state a) (action_node a) = writer_paths state a"
proof (cases "is_start a")
  case True
  then obtain node new_role paths read_state where a_def: "a = Java_GatewayMetaState_start
                                                                   node
                                                                   new_role
                                                                   paths
                                                                   read_state"
    by (cases a) simp_all
  then show ?thesis by (simp add: java_complete_start)
next
  case False
  have nonstep: "\<not> write_step a" using wa by (cases a) simp_all
  have not_decommission: "\<And>node. a \<noteq> Java_Decommission node" using wa by auto
  have shape: "plain_shape state (java_call state a) (action_node a)"
    by (rule plain_shape_call[OF nonstep False not_decommission])
  show ?thesis using shape False unfolding plain_shape_def
    by (auto simp: java_complete_nonstart writer_paths_nonstart)
qed

lemma derived_ok_plain_call:
  assumes contract: "java_call state action \<noteq> state \<longrightarrow> caller_contract
                                                          initial_configuration
                                                          state
                                                          action"
  assumes nonstep: "\<not> write_step action" "\<not> is_start action" "\<And>node. action \<noteq> Java_Decommission node"
  shows "derived_ok (java_call state action)"
  by (rule derived_ok_plain[OF derived plain_shape_call[OF nonstep]
        plain_call_persisted_state[OF contract nonstep] plain_call_role[OF nonstep]])

lemma derived_ok_write_path:
  assumes wa: "write_action action" "action_contract initial_configuration state action"
  shows "derived_ok (java_call state (Java_Writer_completeCommit action path))"
proof -
  let ?node = "action_node action"
  show ?thesis
  proof (cases "java_pending state ?node = Some action
                \<and> \<not> java_failed state ?node
                \<and> path \<in> java_remaining state ?node")
    case False
    then have "java_call state (Java_Writer_completeCommit action path) = state" by (auto simp: Let_def)
    then show ?thesis using derived by simp
  next
    case True
    then have pending: "java_pending state ?node = Some action" by simp
    have nf: "\<not> java_failed state ?node" and pa: "path \<in> java_remaining state ?node" using True by simp_all
    have started: "java_started state ?node" by (rule java_pending_started) (simp add: pending)
    show ?thesis
    proof (cases "java_remaining state ?node = {path}")
      case more: False
      have call: "java_call state (Java_Writer_completeCommit action path)
                  = java_with_guarantee
                      (java_with_write
                           (java_with_copies state ?node ((java_copies state ?node)(path := Some (java_persisted_state (java_complete state action) ?node))))
                           ?node (Some (action, java_persisted_state (java_complete state action) ?node))
                           (java_remaining state ?node - {path}) False)
                      ?node"
        using complete_commit_more[OF writer pending nf pa more] by simp
      show ?thesis unfolding call
        by (rule derived_ok_with_guarantee[OF derived_ok_write_more[OF derived pending pa more]])
    next
      case last: True
      let ?completed = "java_complete state action"
      let ?target = "java_persisted_state ?completed ?node"
      define new_copies where "new_copies = (java_copies ?completed ?node)(path := Some ?target)"
      define written where "written = writer_paths state action"
      have call: "java_call state (Java_Writer_completeCommit action path)
                  = java_with_recorded
                        (java_with_copies (java_with_write ?completed ?node None {} False) ?node new_copies)
                        ?node
                        written"
        using complete_commit_last[OF writer pending nf pa last] by (simp add: new_copies_def written_def)
      obtain stored where stored: "java_target state ?node = Some stored"
        using java_pending_target[OF pending] by blast
      have stored_eq: "stored = ?target"
        by (rule writer_target_persisted[OF writer pending stored nf])
      have prog_sub: "java_remaining state ?node \<subseteq> writer_paths state action"
        and prog_hold: "\<And>other_path. other_path \<in> writer_paths state action \<Longrightarrow>
                          other_path \<notin> java_remaining state ?node \<Longrightarrow>
                          java_copies state ?node other_path = Some ?target"
        using progress pending stored stored_eq unfolding writer_progress_ok_def writer_progress_at_def by blast+
      have completed_started: "java_started ?completed ?node"
        by (rule java_complete_write_started[OF wa(1) started started])
      have completed_active: "java_active ?completed ?node \<noteq> {}"
        and completed_copies: "java_copies ?completed ?node = java_copies state ?node"
        using java_complete_node[OF wa(1,2) started] by simp_all
      have written_active: "written = java_active ?completed ?node"
        unfolding written_def using java_complete_active[OF wa(1)] by simp
      have written_ne: "written \<noteq> {}" using written_active completed_active by simp
      have holds: "\<And>other_path. other_path \<in> written \<Longrightarrow> path_on_disk_state new_copies other_path = ?target"
      proof -
        fix other_path
        assume in_written: "other_path \<in> written"
        show "path_on_disk_state new_copies other_path = ?target"
        proof (cases "other_path = path")
          case True
          then show ?thesis by (simp add: new_copies_def path_on_disk_state_def)
        next
          case False
          then have "other_path \<notin> java_remaining state ?node" using last by simp
          from prog_hold[OF in_written[unfolded written_def] this] False
          show ?thesis by (simp add: new_copies_def completed_copies path_on_disk_state_def)
        qed
      qed
      have others: "\<And>other. other \<noteq> ?node \<Longrightarrow> java_node ?completed other = java_node state other"
        by (rule java_complete_other[OF wa(1)])
      show ?thesis
        unfolding call
        by (rule derived_ok_write_last[OF derived completed_started others written_active written_ne holds])
    qed
  qed
qed

theorem derived_ok_call:
  assumes contract: "java_call state action \<noteq> state \<longrightarrow> caller_contract
                                                          initial_configuration
                                                          state
                                                          action"
  shows "derived_ok (java_call state action)"
proof (cases "java_call state action = state")
  case True
  then show ?thesis using derived by simp
next
  case changed: False
  with contract have cc: "caller_contract initial_configuration state action" by simp
  show ?thesis
  proof (cases "write_step action")
    case False
    have ac: "action_contract initial_configuration state action"
      by (rule caller_contract_action[OF False cc copies recorded])
    show ?thesis
    proof (cases "is_start action")
      case nonstart: False
      show ?thesis
      proof (cases action)
        case (Java_Decommission node)
        then show ?thesis using derived_ok_decommission[OF derived] by simp
      qed (use derived_ok_plain_call[OF contract False nonstart] in simp_all)
    next
      case True
      then obtain node new_role paths read_state where action_def:
        "action = Java_GatewayMetaState_start node new_role paths read_state"
        by (cases action) simp_all
      show ?thesis
      proof (cases "java_decommissioned state node")
        case True
        then show ?thesis using action_def derived by simp
      next
        case alive: False
        from cc action_def have role: "new_role = Coordinating_Only \<or> \<not> java_started state node"
          by (simp del: java_call.simps)
        from ac action_def have target: "start_target initial_configuration state node read_state"
          and paths: "paths \<noteq> {}" by simp_all
        have unstarted_read: "\<not> java_started state node \<Longrightarrow> read_state = no_on_disk_state"
          using target unfolding start_target_def by blast
        have call: "java_call state action
                    = java_with_guarantee
                        (java_start
                             state
                             node
                             (if new_role = Coordinating_Only then java_persisted_state state node else read_state)
                             ((memory_of_persisted_state new_role read_state)\<lparr>ephemeral_id := Suc (java_ephemeral_id state node)\<rparr>)
                             paths
                             (if new_role = Coordinating_Only then java_recorded state node else paths))
                        node"
          using alive action_def by simp
        show ?thesis
          unfolding call
        proof (rule derived_ok_with_guarantee, rule derived_ok_java_start[OF derived])
          assume "node_role ((memory_of_persisted_state new_role read_state)\<lparr>ephemeral_id := Suc (java_ephemeral_id state node)\<rparr>)
                  \<noteq> Coordinating_Only"
          then have "new_role \<noteq> Coordinating_Only" by (simp add: memory_of_persisted_state_def)
          with role have unstarted: "\<not> java_started state node" by simp
          show "(if new_role = Coordinating_Only then java_recorded state node else paths) = paths
                \<and> paths \<noteq> {}
                \<and> \<not> java_started state node
                \<and> (if new_role = Coordinating_Only then java_persisted_state state node else read_state) = no_on_disk_state"
            using \<open>new_role \<noteq> Coordinating_Only\<close> paths unstarted unstarted_read[OF unstarted] by simp
        next
          assume nonc: "node_role ((memory_of_persisted_state new_role read_state)\<lparr>ephemeral_id := Suc (java_ephemeral_id state node)\<rparr>) \<noteq> Coordinating_Only"
          show "running_persisted_state ((memory_of_persisted_state new_role read_state)\<lparr>ephemeral_id := Suc (java_ephemeral_id state node)\<rparr>)
                  unstarted_persisted_state
                = (if new_role = Coordinating_Only then java_persisted_state state node else read_state)"
            using nonc by simp
        qed
      qed
    qed
  next
    case True
    then show ?thesis
    proof (cases rule: write_step_cases)
      case (Java_Writer_prepareCommit inner)
      then have prepare_contract: "caller_contract
                                       initial_configuration
                                       state
                                       (Java_Writer_prepareCommit inner)"
        using cc by simp
      have shape: "java_call state action = state
                   \<or> (\<not> is_start inner
                      \<and> java_started state (action_node inner)
                      \<and> java_pending state (action_node inner) = None
                      \<and> (\<exists>target. java_call state action
                          = java_with_write
                                state
                                (action_node inner)
                                (Some (inner, target))
                                (writer_paths state inner)
                                False))
                   \<or> (is_start inner
                      \<and> java_started state (action_node inner)
                      \<and> java_call state action
                        = java_to_starting
                              state
                              (action_node inner)
                              inner
                              (writer_paths state inner))"
        using Java_Writer_prepareCommit by (auto simp: Let_def split: if_splits)
      from shape show ?thesis
      proof (elim disjE conjE)
        assume "java_call state action = state"
        then show ?thesis using derived by simp
      next
        assume nonstart: "\<not> is_start inner" and started: "java_started state (action_node inner)"
          and none: "java_pending state (action_node inner) = None"
          and "\<exists>target. java_call state action
                = java_with_write
                      state
                      (action_node inner)
                      (Some (inner, target))
                      (writer_paths state inner)
                      False"
        then obtain target where "java_call state action
                = java_with_write
                      state
                      (action_node inner)
                      (Some (inner, target))
                      (writer_paths state inner)
                      False"
          by blast
        then show ?thesis
          using derived_ok_prepare_write[OF derived started none, of inner target] writer_paths_nonstart[OF nonstart]
          by simp
      next
        assume "is_start inner" and started: "java_started state (action_node inner)"
          and call: "java_call state action
                     = java_to_starting state (action_node inner) inner (writer_paths state inner)"
        show ?thesis unfolding call by (rule derived_ok_to_starting[OF derived started])
      qed
    next
      case (Java_Writer_completeCommit inner path)
      then have wa: "write_action inner" and ac: "action_contract initial_configuration state inner"
        using cc by simp_all
      show ?thesis unfolding Java_Writer_completeCommit by (rule derived_ok_write_path[OF wa ac])
    next
      case (Java_Writer_completeCommit_fails inner)
      then show ?thesis
        using derived_ok_fails[OF derived] derived
        by (auto simp: Let_def java_pending_started split: if_splits)
    qed
  qed
qed


lemma stale_copies_ok_write_path:
  assumes wa: "write_action action" "action_contract initial_configuration state action"
  shows "stale_copies_ok (java_call state (Java_Writer_completeCommit action path))"
proof -
  let ?node = "action_node action"
  let ?target = "java_persisted_state (java_complete state action) ?node"
  show ?thesis
  proof (cases "java_pending state ?node = Some action
                \<and> \<not> java_failed state ?node
                \<and> path \<in> java_remaining state ?node")
    case False
    then have "java_call state (Java_Writer_completeCommit action path) = state" by (auto simp: Let_def)
    then show ?thesis using stale by simp
  next
    case True
    then have pending: "java_pending state ?node = Some action" by simp
    have nf: "\<not> java_failed state ?node" and pa: "path \<in> java_remaining state ?node" using True by simp_all
    have started: "java_started state ?node" by (rule java_pending_started) (simp add: pending)
    have target: "ahead_ok
                      initial_configuration
                      (java_messages state)
                      (java_persisted_state state ?node) ?target"
      and target_wf: "on_disk_state_wf ?target"
      using write_target_complete[OF wa(1,2) started] by blast+
    have target_ok: "stale_copy_ok (java_messages state) ?target"
      unfolding stale_copy_ok_def
    proof (intro impI conjI)
      assume stale_target: "on_disk_accepted_configuration ?target = stale_config"
      show "claim_pair (java_messages state) (on_disk_position ?target) (on_disk_value ?target)"
        by (rule ahead_any_stale_claim[OF nonstale ahead_ok_ahead_any[OF target] stale_target held[OF started]])
      show "on_disk_state_wf ?target" by (rule target_wf)
    qed
    have messages_mono: "java_messages state \<subseteq> java_messages (java_call state (Java_Writer_completeCommit action path))"
      by (rule call_messages_mono)
    show ?thesis
    proof (cases "java_remaining state ?node = {path}")
      case more: False
      have call: "java_call state (Java_Writer_completeCommit action path)
                  = java_with_guarantee
                      (java_with_write
                           (java_with_copies state ?node ((java_copies state ?node)(path := Some ?target)))
                           ?node (Some (action, ?target)) (java_remaining state ?node - {path}) False)
                      ?node"
        using complete_commit_more[OF writer pending nf pa more] by simp
      show ?thesis
      proof (rule stale_copies_ok_sub[OF stale])
        show "java_messages state \<subseteq> java_messages (java_call state (Java_Writer_completeCommit action path))"
          by (rule messages_mono)
      next
        fix node other_path copy
        assume "java_copies
                    (java_call state (Java_Writer_completeCommit action path))
                    node
                    other_path
                =
                 Some copy"
        then show "java_copies state node other_path = Some copy
                   \<or> stale_copy_ok (java_messages (java_call state (Java_Writer_completeCommit action path))) copy"
          using call started target_ok messages_mono stale_copy_ok_mono
          by (cases "node = ?node"; cases "other_path = path") auto
      qed
    next
      case last: True
      let ?returned = "java_with_write (java_complete state action) ?node None {} False"
      obtain recorded where call: "java_call state (Java_Writer_completeCommit action path)
                  = java_with_recorded
                        (java_with_copies ?returned ?node ((java_copies ?returned ?node)(path := Some (java_persisted_state ?returned ?node))))
                        ?node
                        recorded"
        using complete_commit_last[OF writer pending nf pa last] by simp
      have completed_started: "java_started (java_complete state action) ?node"
        by (rule java_complete_write_started[OF wa(1) started started])
      have completed_copies: "java_copies (java_complete state action) ?node = java_copies state ?node"
        using java_complete_node[OF wa(1,2) started] by simp
      have others: "\<And>other. other \<noteq> ?node \<Longrightarrow> java_node (java_complete state action) other = java_node state other"
        by (rule java_complete_other[OF wa(1)])
      show ?thesis
      proof (rule stale_copies_ok_sub[OF stale])
        show "java_messages state \<subseteq> java_messages (java_call state (Java_Writer_completeCommit action path))"
          by (rule messages_mono)
      next
        fix node other_path copy
        assume copy: "java_copies
                          (java_call state (Java_Writer_completeCommit action path))
                          node
                          other_path
                      =
                       Some copy"
        show "java_copies state node other_path = Some copy
              \<or> stale_copy_ok (java_messages (java_call state (Java_Writer_completeCommit action path))) copy"
        proof (cases "node = ?node")
          case True
          then show ?thesis
            using copy call completed_started completed_copies target_ok messages_mono stale_copy_ok_mono
            by (cases "other_path = path") auto
        next
          case False
          have "java_copies (java_complete state action) node = java_copies state node"
            using java_node_fields(2)[OF others[OF False]] .
          then show ?thesis using copy call False by (auto simp: java_node_with_recorded java_node_with_copies java_node_with_write java_copies_def)
        qed
      qed
    qed
  qed
qed

theorem stale_copies_ok_call:
  assumes contract: "java_call state action \<noteq> state \<longrightarrow> caller_contract
                                                          initial_configuration
                                                          state
                                                          action"
  shows "stale_copies_ok (java_call state action)"
proof (cases "java_call state action = state")
  case True
  then show ?thesis using stale by simp
next
  case changed: False
  with contract have cc: "caller_contract initial_configuration state action" by simp
  show ?thesis
  proof (cases "\<exists>inner path. action = Java_Writer_completeCommit inner path")
    case True
    then obtain inner path where action: "action = Java_Writer_completeCommit inner path" by blast
    then have wa: "write_action inner" and ac: "action_contract initial_configuration state inner"
      using cc by simp_all
    show ?thesis unfolding action by (rule stale_copies_ok_write_path[OF wa ac])
  next
    case False
    then have notcc: "\<And>inner path. action \<noteq> Java_Writer_completeCommit inner path" by blast
    show ?thesis
      by (rule stale_copies_ok_sub[OF stale call_messages_mono]) (use copies_call_frame[OF notcc] in blast) 
  qed
qed

text \<open>
  \<^bold>\<open>Non-stale copies of equal rank and term agree after every call.\<close> The copies change only in the steps of a write. A step writes a copy that is ahead of
  the persisted state of the node (\<open>write_target_complete\<close>), and every other copy of the node is below the persisted state or ahead of it (\<open>copies_ok\<close>), so
  \<open>legit_copy_agree\<close> gives that the new copy agrees with it. Every other call leaves the copies as they were (\<open>copies_call_frame\<close>).
\<close>

lemma nonstale_agree_ok_sub:
  assumes new: "\<And>node path copy. java_copies next_state node path = Some copy \<Longrightarrow>
      java_copies state node path = Some copy
      \<or> (node = written
         \<and> ahead_any
               initial_configuration
               (java_messages state)
               (java_persisted_state state written)
               copy)"
  shows "nonstale_agree_ok next_state"
  unfolding nonstale_agree_ok_def
proof (intro allI impI)
  fix node path_a path_b copy_a copy_b
  assume a: "java_copies next_state node path_a = Some copy_a" and b: "java_copies
                                                                           next_state
                                                                           node
                                                                           path_b
                                                                       =
                                                                        Some copy_b"
  from new[OF a] show "copies_agree copy_a copy_b"
  proof
    assume old_a: "java_copies state node path_a = Some copy_a"
    from new[OF b] show ?thesis
    proof
      assume "java_copies state node path_b = Some copy_b"
      then show ?thesis using old_a agree unfolding nonstale_agree_ok_def by blast
    next
      assume new_b: "node = written
                     \<and> ahead_any
                           initial_configuration
                           (java_messages state)
                           (java_persisted_state state written)
                           copy_b"
      then have "ahead_any
                     initial_configuration
                     (java_messages state)
                     (java_persisted_state state node)
                     copy_b" by simp
      then show ?thesis using legit_copy_agree[OF unique boot copy_legit[OF old_a]] by blast
    qed
  next
    assume new_a: "node = written
                   \<and> ahead_any
                         initial_configuration
                         (java_messages state)
                         (java_persisted_state state written)
                         copy_a"
    then have ahead_a: "ahead_any
                            initial_configuration
                            (java_messages state)
                            (java_persisted_state state node)
                            copy_a" by simp
    from new[OF b] show ?thesis
    proof
      assume old_b: "java_copies state node path_b = Some copy_b"
      show ?thesis
        by (rule copies_agree_sym[OF legit_copy_agree[OF unique boot copy_legit[OF old_b] ahead_a]])
    next
      assume new_b: "node = written
                     \<and> ahead_any
                           initial_configuration
                           (java_messages state)
                           (java_persisted_state state written)
                           copy_b"
      then have "ahead_any
                     initial_configuration
                     (java_messages state)
                     (java_persisted_state state node)
                     copy_b" by simp
      then show ?thesis using ahead_any_agree[OF unique boot ahead_a] by blast
    qed
  qed
qed

lemma persisted_state_copy_agree_state:
  assumes "java_copies state node path = Some copy"
  shows "copies_agree (java_persisted_state state node) copy"
  by (rule persisted_state_copy_agree[OF unique boot copy_legit[OF assms]])

lemma nonstale_agree_ok_write_path:
  assumes wa: "write_action action" "action_contract initial_configuration state action"
  shows "nonstale_agree_ok (java_call state (Java_Writer_completeCommit action path))"
proof -
  let ?node = "action_node action"
  let ?target = "java_persisted_state (java_complete state action) ?node"
  show ?thesis
  proof (cases "java_pending state ?node = Some action
                \<and> \<not> java_failed state ?node
                \<and> path \<in> java_remaining state ?node")
    case False
    then have "java_call state (Java_Writer_completeCommit action path) = state" by (auto simp: Let_def)
    then show ?thesis using agree by simp
  next
    case True
    then have pending: "java_pending state ?node = Some action" by simp
    have nf: "\<not> java_failed state ?node" and pa: "path \<in> java_remaining state ?node" using True by simp_all
    have started: "java_started state ?node" by (rule java_pending_started) (simp add: pending)
    have target: "ahead_ok
                      initial_configuration
                      (java_messages state)
                      (java_persisted_state state ?node) ?target"
      using write_target_complete[OF wa(1,2) started] by blast
    show ?thesis
    proof (cases "java_remaining state ?node = {path}")
      case more: False
      have call: "java_call state (Java_Writer_completeCommit action path)
                  = java_with_guarantee
                      (java_with_write
                           (java_with_copies state ?node ((java_copies state ?node)(path := Some ?target)))
                           ?node (Some (action, ?target)) (java_remaining state ?node - {path}) False)
                      ?node"
        using complete_commit_more[OF writer pending nf pa more] by simp
      show ?thesis
      proof (rule nonstale_agree_ok_sub[where written = ?node])
        fix node other_path copy
        assume "java_copies
                    (java_call state (Java_Writer_completeCommit action path))
                    node
                    other_path
                =
                 Some copy"
        then show "java_copies state node other_path = Some copy
                   \<or> (node = ?node
                      \<and> ahead_any
                            initial_configuration
                            (java_messages state)
                            (java_persisted_state state ?node)
                            copy)"
          using call started ahead_ok_ahead_any[OF target]
          by (cases "node = ?node"; cases "other_path = path") auto
      qed
    next
      case last: True
      let ?returned = "java_with_write (java_complete state action) ?node None {} False"
      obtain recorded where call: "java_call state (Java_Writer_completeCommit action path)
                  = java_with_recorded
                        (java_with_copies ?returned ?node ((java_copies ?returned ?node)(path := Some (java_persisted_state ?returned ?node))))
                        ?node
                        recorded"
        using complete_commit_last[OF writer pending nf pa last] by simp
      have completed_started: "java_started (java_complete state action) ?node"
        by (rule java_complete_write_started[OF wa(1) started started])
      have completed_copies: "java_copies (java_complete state action) ?node = java_copies state ?node"
        using java_complete_node[OF wa(1,2) started] by simp
      have others: "\<And>other. other \<noteq> ?node \<Longrightarrow> java_node (java_complete state action) other = java_node state other"
        by (rule java_complete_other[OF wa(1)])
      show ?thesis
      proof (rule nonstale_agree_ok_sub[where written = ?node])
        fix node other_path copy
        assume copy: "java_copies
                          (java_call state (Java_Writer_completeCommit action path))
                          node
                          other_path
                      =
                       Some copy"
        show "java_copies state node other_path = Some copy
              \<or> (node = ?node
                 \<and> ahead_any
                       initial_configuration
                       (java_messages state)
                       (java_persisted_state state ?node)
                       copy)"
        proof (cases "node = ?node")
          case True
          then show ?thesis
            using copy call completed_started completed_copies ahead_ok_ahead_any[OF target]
            by (cases "other_path = path") auto
        next
          case False
          have "java_copies (java_complete state action) node = java_copies state node"
            using java_node_fields(2)[OF others[OF False]] .
          then show ?thesis using copy call False by (auto simp: java_node_with_recorded java_node_with_copies java_node_with_write java_copies_def)
        qed
      qed
    qed
  qed
qed

theorem nonstale_agree_ok_call:
  assumes contract: "java_call state action \<noteq> state \<longrightarrow> caller_contract
                                                          initial_configuration
                                                          state
                                                          action"
  shows "nonstale_agree_ok (java_call state action)"
proof (cases "java_call state action = state")
  case True
  then show ?thesis using agree by simp
next
  case changed: False
  with contract have cc: "caller_contract initial_configuration state action" by simp
  show ?thesis
  proof (cases "\<exists>inner path. action = Java_Writer_completeCommit inner path")
    case True
    then obtain inner path where action: "action = Java_Writer_completeCommit inner path" by blast
    then have wa: "write_action inner" and ac: "action_contract initial_configuration state inner"
      using cc by simp_all
    show ?thesis unfolding action by (rule nonstale_agree_ok_write_path[OF wa ac])
  next
    case False
    then have notcc: "\<And>inner path. action \<noteq> Java_Writer_completeCommit inner path" by blast
    show ?thesis
      by (rule nonstale_agree_ok_sub[where written = undefined]) (use copies_call_frame[OF notcc] in blast)
  qed
qed

text \<open>
  \<^bold>\<open>The completed persisted state is preserved by every call.\<close> A call that is not a step of a write, a start or a decommission is made of
  \<open>java_put\<close> and \<open>java_persist\<close> (\<open>completed_ok_plain_call\<close>). The steps of a write change neither the in-memory state nor the persisted state that the node persists,
  except the last, which returns the call (\<open>complete_commit_last\<close>): that is a call of the kind just described, or a start.
\<close>

lemma completed_ok_write_path:
  assumes wa: "write_action action"
  shows "completed_ok (java_call state (Java_Writer_completeCommit action path))"
proof (cases "java_pending state (action_node action) = Some action
              \<and> \<not> java_failed state (action_node action)
              \<and> path \<in> java_remaining state (action_node action)")
  case False
  then have "java_call state (Java_Writer_completeCommit action path) = state" by (auto simp: Let_def)
  then show ?thesis using completed by simp
next
  case True
  then have pending: "java_pending state (action_node action) = Some action"
    and nf: "\<not> java_failed state (action_node action)"
    and pa: "path \<in> java_remaining state (action_node action)" by simp_all
  show ?thesis
  proof (cases "java_remaining state (action_node action) = {path}")
    case more: False
    show ?thesis using complete_commit_more[OF writer pending nf pa more] completed by simp
  next
    case last: True
    show ?thesis
      using complete_commit_last[OF writer pending nf pa last] completed_ok_complete[OF completed wa] by simp
  qed
qed

theorem completed_ok_call:
  assumes contract: "java_call state action \<noteq> state \<longrightarrow> caller_contract
                                                          initial_configuration
                                                          state
                                                          action"
  shows "completed_ok (java_call state action)"
proof (cases "java_call state action = state")
  case True
  then show ?thesis using completed by simp
next
  case changed: False
  with contract have cc: "caller_contract initial_configuration state action" by simp
  show ?thesis
  proof (cases "write_step action")
    case False
    show ?thesis
    proof (cases "is_start action")
      case nonstart: False
      show ?thesis
      proof (cases "\<exists>node. action = Java_Decommission node")
        case True
        then obtain node where "action = Java_Decommission node" by blast
        then show ?thesis using completed_ok_decommission[OF completed] by simp
      next
        case nodecom: False
        then have notdecom: "\<And>node. action \<noteq> Java_Decommission node" by blast
        then show ?thesis using completed_ok_plain_call[OF completed \<open>\<not> write_step action\<close> nonstart] by blast
      qed
    next
      case True
      then obtain node new_role paths read_state where action_def:
        "action = Java_GatewayMetaState_start node new_role paths read_state"
        by (cases action) simp_all
      show ?thesis
      proof (cases "java_decommissioned state node")
        case True
        then show ?thesis using action_def completed by simp
      next
        case alive: False
        have call: "java_call state action
                    = java_with_guarantee
                        (java_start
                             state
                             node
                             (if new_role = Coordinating_Only then java_persisted_state state node else read_state)
                             ((memory_of_persisted_state new_role read_state)\<lparr>ephemeral_id := Suc (java_ephemeral_id state node)\<rparr>)
                             paths
                             (if new_role = Coordinating_Only then java_recorded state node else paths))
                        node"
          using alive action_def by simp
        show ?thesis unfolding call using completed_ok_start_call[OF completed] by simp
      qed
    qed
  next
    case True
    then show ?thesis
    proof (cases rule: write_step_cases)
      case (Java_Writer_prepareCommit inner)
      have shape: "java_call state action = state
                   \<or> (java_started state (action_node inner)
                      \<and> (\<exists>pending. java_call state action
                          = java_with_write
                                state
                                (action_node inner)
                                pending
                                (writer_paths state inner)
                                False))
                   \<or> (java_started state (action_node inner)
                      \<and> java_call state action
                        = java_to_starting
                              state
                              (action_node inner)
                              inner
                              (writer_paths state inner))"
        using Java_Writer_prepareCommit by (auto simp: Let_def split: if_splits)
      from shape show ?thesis
      proof (elim disjE conjE exE)
        assume "java_call state action = state"
        then show ?thesis using completed by simp
      next
        fix pending
        assume "java_call state action
                = java_with_write state (action_node inner) pending (writer_paths state inner) False"
        then show ?thesis using completed by simp
      next
        assume started: "java_started state (action_node inner)"
          and call: "java_call state action
                     = java_to_starting state (action_node inner) inner (writer_paths state inner)"
        show ?thesis unfolding call by (rule completed_ok_to_starting[OF completed started])
      qed
    next
      case (Java_Writer_completeCommit inner path)
      then have wa: "write_action inner" using cc by simp
      show ?thesis unfolding Java_Writer_completeCommit by (rule completed_ok_write_path[OF wa])
    next
      case (Java_Writer_completeCommit_fails inner)
      then show ?thesis using completed by (auto simp: Let_def split: if_splits)
    qed
  qed
qed

text \<open>
  \<^bold>\<open>The persisted state of a node that has started does not go down.\<close> A call that is not a step of a write, a start or a decommission
  leaves the persisted state of the node that it updates as it was (\<open>plain_call_persisted_state\<close>) and does not touch the other nodes. A
  step of a write changes the persisted state only in its last step, which returns the call, and that is an \<open>ahead_ok\<close> step from the
  persisted state (\<open>write_target_complete\<close>). A start reads a state that is \<open>ahead_ok\<close> of the persisted state, by the restart contract
  (\<open>start_target\<close>), and a coordinating-only node keeps its persisted state when it starts.
\<close>

lemma lifecycle_mono_plain:
  assumes contract: "java_call state action \<noteq> state \<longrightarrow> caller_contract
                                                          initial_configuration
                                                          state
                                                          action"
  assumes nonstep: "\<not> write_step action" "\<not> is_start action" "\<And>other. action \<noteq> Java_Decommission other"
  shows "lifecycle_mono state (java_call state action) node"
proof -
  have shape: "plain_shape state (java_call state action) (action_node action)"
    by (rule plain_shape_call[OF nonstep])
  have same_ps: "java_persisted_state (java_call state action) (action_node action)
                 = java_persisted_state state (action_node action)"
    by (rule plain_call_persisted_state[OF contract nonstep])
  from shape show ?thesis unfolding plain_shape_def
  proof
    assume "java_call state action = state"
    then show ?thesis by (simp add: lifecycle_mono_refl)
  next
    assume "java_running state (action_node action)
            \<and> (\<exists>persisted_state memory messages.
                 java_call state action
                 = (java_set state (action_node action) persisted_state memory)\<lparr>java_messages := messages\<rparr>)"
    then obtain persisted_state memory messages where running: "java_running state (action_node action)"
      and eq: "java_call state action
               = (java_set state (action_node action) persisted_state memory)\<lparr>java_messages := messages\<rparr>"
      by blast
    show ?thesis
    proof (cases "node = action_node action")
      case True
      have started: "java_started state node" using running True by simp
      then have alive: "\<not> java_decommissioned state node" by (rule started_alive)
      have s1: "java_started (java_call state action) node = java_started state node" using started True by (simp add: eq)
      have s2: "java_decommissioned (java_call state action) node = java_decommissioned state node"
        using alive True by (simp add: eq)
      have s3: "java_persisted_state (java_call state action) node = java_persisted_state state node"
        using same_ps True by simp
      show ?thesis by (rule lifecycle_mono_same[OF s1 s2 s3])
    next
      case False
      then show ?thesis by (intro lifecycle_mono_same) (simp_all add: eq)
    qed
  qed
qed

lemma lifecycle_mono_complete:
  assumes wa: "write_action inner" and ac: "action_contract initial_configuration state inner"
  assumes started: "java_started state (action_node inner)"
  shows "lifecycle_mono state (java_complete state inner) node"
proof (cases "node = action_node inner")
  case True
  have ok: "java_started (java_complete state inner) node"
    using java_complete_write_started[OF wa started started] True by simp
  have target: "ahead_ok
                    initial_configuration
                    (java_messages state)
                    (java_persisted_state state node)
                    (java_persisted_state (java_complete state inner) node)"
    using write_target_complete[OF wa ac started] True by simp
  have alive: "\<not> java_decommissioned state node" using started True by (simp)
  show ?thesis using ok alive persisted_le_ahead_ok[OF target] unfolding lifecycle_mono_def by simp
next
  case False
  have jn: "java_node (java_complete state inner) node = java_node state node"
    using java_complete_other[OF wa False] .
  show ?thesis
    by (intro lifecycle_mono_same) (simp_all add: java_started_def java_decommissioned_def java_persisted_state_def jn)
qed

lemma lifecycle_mono_call:
  assumes contract: "java_call state action \<noteq> state \<longrightarrow> caller_contract
                                                          initial_configuration
                                                          state
                                                          action"
  shows "lifecycle_mono state (java_call state action) node"
proof (cases "java_call state action = state")
  case True
  then show ?thesis by (simp add: lifecycle_mono_refl)
next
  case changed: False
  with contract have cc: "caller_contract initial_configuration state action" by simp
  show ?thesis
  proof (cases "write_step action")
    case nonwrite: False
    show ?thesis
    proof (cases "is_start action")
      case nonstart: False
      show ?thesis
      proof (cases "\<exists>other. action = Java_Decommission other")
        case True
        then obtain other where action: "action = Java_Decommission other" by blast
        show ?thesis
        proof (cases "node = other")
          case True
          then show ?thesis using action by (simp add: lifecycle_mono_def java_started_def java_decommissioned_def)
        next
          case False
          then show ?thesis using action
            by (intro lifecycle_mono_same) (simp_all add: java_started_def java_decommissioned_def java_persisted_state_def)
        qed
      next
        case nodecom: False
        then have notdecom: "\<And>other. action \<noteq> Java_Decommission other" by blast
        show ?thesis by (rule lifecycle_mono_plain[OF contract nonwrite nonstart notdecom])
      qed
    next
      case True
      then obtain start_node new_role paths read_state where action_def:
        "action = Java_GatewayMetaState_start start_node new_role paths read_state"
        by (cases action) simp_all
      show ?thesis
      proof (cases "java_decommissioned state start_node")
        case True
        then show ?thesis using action_def changed by simp
      next
        case alive: False
        have ac: "action_contract initial_configuration state action"
          by (rule caller_contract_action[OF nonwrite cc copies recorded])
        then have target_ok: "start_target initial_configuration state start_node read_state"
          using action_def by simp
        have call: "java_call state action
                    = java_with_guarantee
                        (java_start
                             state
                             start_node
                             (if new_role = Coordinating_Only then java_persisted_state state start_node else read_state)
                             ((memory_of_persisted_state new_role read_state)\<lparr>ephemeral_id := Suc (java_ephemeral_id state start_node)\<rparr>)
                             paths
                             (if new_role = Coordinating_Only then java_recorded state start_node else paths))
                        start_node"
          using alive action_def by simp
        show ?thesis
        proof (cases "node = start_node")
          case True
          have target: "java_started state start_node \<Longrightarrow>
              ahead_ok
                  initial_configuration
                  (java_messages state)
                  (java_persisted_state state start_node)
                  read_state"
            using target_ok unfolding start_target_def by blast
          show ?thesis
          proof (cases "new_role = Coordinating_Only")
            case coordinating: True
            show ?thesis
            proof (cases rule: java_with_guarantee_start_cases[of state start_node new_role read_state "Suc (java_ephemeral_id state start_node)" paths])
              case same
              then show ?thesis unfolding call using alive coordinating True persisted_le_refl by (simp add: lifecycle_mono_def)
            next
              case rise
              have step: "persisted_le (java_persisted_state state start_node) (node_guarantee_state state start_node)"
                by (rule persisted_le_ahead_ok[OF guarantee_rise(1)[OF rise(1)]])
              show ?thesis
                unfolding call java_with_guarantee_def
                by (rule lifecycle_mono_with_stored) (use rise True alive step in \<open>simp_all add: node_guarantee_state_def\<close>)
            qed
          next
            case other_role: False
            have "java_started state start_node \<longrightarrow> persisted_le (java_persisted_state state start_node) read_state"
              using target persisted_le_ahead_ok by blast
            then show ?thesis using alive other_role True by (simp add: lifecycle_mono_def call)
          qed
        next
          case False
          then show ?thesis by (intro lifecycle_mono_same) (simp_all add: call)
        qed
      qed
    qed
  next
    case True
    then show ?thesis
    proof (cases rule: write_step_cases)
      case (Java_Writer_prepareCommit inner)
      have shape: "java_call state action = state
                   \<or> (java_started state (action_node inner)
                      \<and> (\<exists>pending. java_call state action
                          = java_with_write
                                state
                                (action_node inner)
                                pending
                                (writer_paths state inner)
                                False))
                   \<or> (java_started state (action_node inner)
                      \<and> java_call state action
                        = java_to_starting
                              state
                              (action_node inner)
                              inner
                              (writer_paths state inner))"
        using Java_Writer_prepareCommit by (auto simp: Let_def split: if_splits)
      from shape show ?thesis
      proof (elim disjE conjE exE)
        assume "java_call state action = state"
        then show ?thesis by (simp add: lifecycle_mono_refl)
      next
        fix pending
        assume "java_call state action
                = java_with_write state (action_node inner) pending (writer_paths state inner) False"
        then show ?thesis by (intro lifecycle_mono_same) simp_all
      next
        assume started: "java_started state (action_node inner)"
          and call: "java_call state action
                     = java_to_starting state (action_node inner) inner (writer_paths state inner)"
        show ?thesis
        proof (cases "node = action_node inner")
          case True
          have alive: "\<not> java_decommissioned state node" using started True by (simp)
          note ks = java_to_starting_keep_same[OF started, of inner "writer_paths state inner"]
          have step: "persisted_le (java_persisted_state state node) (node_guarantee_state state node)"
            by (rule persisted_le_ahead_ok[OF guarantee_rise(1)]) (use started True in simp)
          show ?thesis
            unfolding call java_to_starting_eq java_with_guarantee_def
            by (rule lifecycle_mono_with_stored) (use ks alive True started step in simp_all)
        next
          case False
          then show ?thesis by (intro lifecycle_mono_same) (simp_all add: call java_to_starting_eq)
        qed
      qed
    next
      case (Java_Writer_completeCommit inner path)
      then have wa: "write_action inner" and ac: "action_contract initial_configuration state inner"
        using cc by simp_all
      have goal: "lifecycle_mono
                      state
                      (java_call state (Java_Writer_completeCommit inner path))
                      node"
      proof (cases "java_pending state (action_node inner) = Some inner
                    \<and> \<not> java_failed state (action_node inner)
                    \<and> path \<in> java_remaining state (action_node inner)")
        case False
        then have "java_call state (Java_Writer_completeCommit inner path) = state" by (auto simp: Let_def)
        then show ?thesis by (simp add: lifecycle_mono_refl)
      next
        case True
        then have pending: "java_pending state (action_node inner) = Some inner"
          and nf: "\<not> java_failed state (action_node inner)"
          and pa: "path \<in> java_remaining state (action_node inner)" by simp_all
        have started: "java_started state (action_node inner)" by (rule java_pending_started) (simp add: pending)
        show ?thesis
        proof (cases "java_remaining state (action_node inner) = {path}")
          case more: False
          have target: "ahead_ok
                            initial_configuration
                            (java_messages state)
                            (java_persisted_state state (action_node inner))
                            (java_persisted_state (java_complete state inner) (action_node inner))"
            using write_target_complete[OF wa ac started] by blast
          have "lifecycle_mono
                    state
                    (java_with_guarantee
                       (java_with_write
                            (java_with_copies
                                 state
                                 (action_node inner)
                                 ((java_copies state (action_node inner))
                                  (path \<mapsto> java_persisted_state (java_complete state inner) (action_node inner))))
                            (action_node inner)
                            (Some (inner, java_persisted_state (java_complete state inner) (action_node inner)))
                            (java_remaining state (action_node inner) - {path})
                            False)
                       (action_node inner))
                    node"
            by (rule lifecycle_mono_more_guarantee[OF started target refl])
          then show ?thesis using complete_commit_more[OF writer pending nf pa more] by simp
        next
          case last: True
          have complete: "lifecycle_mono state (java_complete state inner) node"
            by (rule lifecycle_mono_complete[OF wa ac started])
          show ?thesis
            using complete_commit_last[OF writer pending nf pa last] by (intro lifecycle_mono_transfer[OF complete]) simp_all
        qed
      qed
      show ?thesis using goal Java_Writer_completeCommit by simp
    next
      case (Java_Writer_completeCommit_fails inner)
      then show ?thesis
        by (auto simp: Let_def lifecycle_mono_refl intro!: lifecycle_mono_same split: if_splits)
    qed
  qed
qed

text \<open>
  \<^bold>\<open>A call sends a message of a master only from its own state.\<close> A step of a write sends a message only in its last step, which
  returns the call (\<open>step_emission\<close>). The calls that send a message with a term and a position of the persisted state of a master-eligible
  node are \<open>handleStartJoin\<close> and \<open>handlePublishRequest\<close>, and a master-eligible node writes through to its persisted state in the same call
  (\<open>java_put\<close>), so the persisted state that the call returns has the term and the position that the message carries
  (\<open>emitted_bound_call\<close>). No other call sends such a message (\<open>call_messages_other\<close>).
\<close>

lemma call_messages_other:
  assumes nonstep: "\<not> write_step action"
  assumes notjoin: "\<And>voter candidate new_term. action \<noteq> Java_CoordinationState_handleStartJoin
                                                            voter
                                                            candidate
                                                            new_term"
  assumes notrequest: "\<And>other request new_value. action \<noteq> Java_CoordinationState_handlePublishRequest
                                                              other
                                                              request
                                                              new_value"
  assumes new: "message \<in> java_messages (java_call state action)" "message \<notin> java_messages state"
  shows "master_bound_of message = None"
  using nonstep notjoin notrequest new
  by (cases action)
     (auto simp: Let_def java_put_def java_persist_def split: if_splits option.splits prod.splits)

lemma emitted_bound_call:
  assumes nonstep: "\<not> write_step action"
  assumes new: "message \<in> java_messages (java_call state action)" "message \<notin> java_messages state"
  assumes issued: "master_bound_of message = Some (node, message_term, message_position)"
  shows "\<not> is_start action
         \<and> java_started (java_call state action) node
         \<and> message_term \<le> on_disk_term (java_persisted_state (java_call state action) node)
         \<and> message_position \<le> on_disk_position (java_persisted_state (java_call state action) node)"
proof (cases "\<exists>voter candidate new_term. action = Java_CoordinationState_handleStartJoin
                                                      voter
                                                      candidate
                                                      new_term")
  case True
  then obtain voter candidate new_term where action: "action = Java_CoordinationState_handleStartJoin
                                                                   voter
                                                                   candidate
                                                                   new_term"
    by blast
  let ?voter_state = "java_memory state voter"
  let ?new_memory = "queue_term (?voter_state\<lparr>
    current_term                   := new_term,
    join_votes                     := {},
    election_won                   := False,
    last_published_version         := 0,
    last_published_configuration   := last_accepted_configuration ?voter_state,
    publish_votes                  := {},
    started_join_since_last_reboot := True
  \<rparr>)"
  have call: "java_call state action
              = java_put state voter (current_term ?voter_state < new_term) ?new_memory
                  {Join_Msg
                       voter
                       (node_role ?voter_state)
                       candidate
                       new_term
                       (last_accepted_position ?voter_state)}"
    unfolding action by (simp add: Let_def)
  have ran: "java_running state voter \<and> current_term ?voter_state < new_term"
  proof (rule ccontr)
    assume not_ran: "\<not> (java_running state voter \<and> current_term ?voter_state < new_term)"
    then have "java_put state voter (current_term ?voter_state < new_term) ?new_memory
                 {Join_Msg
                      voter
                      (node_role ?voter_state)
                      candidate
                      new_term
                      (last_accepted_position ?voter_state)}
               =
                state"
      by (simp only: java_put_def if_not_P[OF not_ran] if_False)
    then show False using new call by simp
  qed
  have msg: "message = Join_Msg
                           voter
                           (node_role ?voter_state)
                           candidate
                           new_term
                           (last_accepted_position ?voter_state)"
    using new call ran by (auto simp: java_put_def)
  have role: "node_role ?voter_state = Master_Eligible"
    using issued msg by (cases "node_role ?voter_state") simp_all
  have issued_eq: "master_bound_of message = Some (voter, new_term, last_accepted_position ?voter_state)"
    using msg role by simp
  have tuple: "(voter, new_term, last_accepted_position ?voter_state) = (node, message_term, message_position)"
    using issued_eq issued by (metis option.inject)
  then have both: "voter = node
                   \<and> new_term = message_term
                   \<and> last_accepted_position ?voter_state = message_position"
    by (metis Pair_inject)
  then have f1: "node = voter" and f2: "message_term = new_term" and f3: "message_position = last_accepted_position ?voter_state"
    by blast+
  have ps: "java_persisted_state (java_call state action) voter = persisted_state_of ?new_memory"
    using ran role unfolding call by (simp add: java_put_def)
  have st: "java_started (java_call state action) voter" using ran unfolding call by (simp add: java_put_def)
  have nostart: "\<not> is_start action" by (simp add: action)
  have b: "new_term \<le> on_disk_term (persisted_state_of ?new_memory)
           \<and> last_accepted_position ?voter_state \<le> on_disk_position (persisted_state_of ?new_memory)"
    by (simp add: persisted_state_of_def queue_term_def)
  show ?thesis using nostart st b by (simp add: f1 f2 f3 ps)
next
  case notjoin: False
  show ?thesis
  proof (cases "\<exists>other request new_value. action = Java_CoordinationState_handlePublishRequest
                                                       other
                                                       request
                                                       new_value")
    case True
    then obtain other request new_value where action: "action = Java_CoordinationState_handlePublishRequest
                                                                    other
                                                                    request
                                                                    new_value"
      by blast
    let ?memory = "java_memory state other"
    let ?new_memory = "queue_state (?memory\<lparr>
      last_accepted_position       := publication_position request,
      last_accepted_value          := new_value,
      last_accepted_configuration  := publication_config request,
      last_committed_configuration := publication_previous_config request
    \<rparr>)"
    let ?cond = "position_term (publication_position request) = current_term ?memory
                 \<and> \<not> (position_term (publication_position request) = position_term (last_accepted_position ?memory)
                      \<and> position_version (publication_position request) \<le> position_version (last_accepted_position ?memory))"
    let ?sent = "{Response_Msg other (node_role ?memory) sender (publication_position request)
                  | sender. Publish_Msg sender (address_of state other) request new_value \<in> java_messages state
                    \<and> address_node sender = publication_owner request}"
    have call: "java_call state action = java_put state other ?cond ?new_memory ?sent"
      unfolding action by (simp add: Let_def)
    have ran: "java_running state other \<and> ?cond"
    proof (rule ccontr)
      assume not_ran: "\<not> (java_running state other \<and> ?cond)"
      then have "java_put state other ?cond ?new_memory ?sent = state" by (simp only: java_put_def if_not_P[OF not_ran] if_False)
      then show False using new call by simp
    qed
    have msg: "\<exists>sender. message = Response_Msg
                                      other
                                      (node_role ?memory)
                                      sender
                                      (publication_position request)"
      using new call ran by (auto simp: java_put_def)
    then obtain sender where msg_eq: "message = Response_Msg
                                                    other
                                                    (node_role ?memory)
                                                    sender
                                                    (publication_position request)"
      by blast
    have role: "node_role ?memory = Master_Eligible"
      using issued msg_eq by (cases "node_role ?memory") simp_all
    have issued_eq: "master_bound_of message
                      = Some (other, position_term (publication_position request), publication_position request)"
      using msg_eq role by simp
    have tuple: "(other, position_term (publication_position request), publication_position request)
                 = (node, message_term, message_position)"
      using issued_eq issued by (metis option.inject)
    then have both: "other = node
                     \<and> position_term (publication_position request) = message_term
                     \<and> publication_position request = message_position"
      by (metis Pair_inject)
    then have f1: "node = other" and f2: "message_term = position_term (publication_position request)"
      and f3: "message_position = publication_position request"
      by blast+
    have ps: "java_persisted_state (java_call state action) other = persisted_state_of ?new_memory"
      using ran role unfolding call by (simp add: java_put_def)
    have st: "java_started (java_call state action) other" using ran unfolding call by (simp add: java_put_def)
    have nostart: "\<not> is_start action" by (simp add: action)
    have b: "position_term (publication_position request) \<le> on_disk_term (persisted_state_of ?new_memory)
             \<and> publication_position request \<le> on_disk_position (persisted_state_of ?new_memory)"
      using ran by (simp add: persisted_state_of_def queue_state_def)
    show ?thesis using nostart st b by (simp add: f1 f2 f3 ps)
  next
    case False
    have "master_bound_of message = None"
      by (rule call_messages_other[OF nonstep _ _ new]) (use notjoin False in blast)+
    then show ?thesis using issued by simp
  qed
qed

lemma step_emission:
  assumes cc: "caller_contract initial_configuration state action" and step: "write_step action"
  shows "java_messages (java_call state action) = java_messages state
         \<or> (\<exists>inner. write_action inner
                    \<and> java_messages (java_call state action) = java_messages (java_call state inner)
                    \<and> java_started (java_call state action) node = java_started (java_complete state inner) node
                    \<and> java_persisted_state (java_call state action) node = java_persisted_state (java_complete state inner) node)"
  using step
proof (cases rule: write_step_cases)
  case (Java_Writer_prepareCommit inner)
  then show ?thesis by (auto simp: Let_def split: if_splits)
next
  case (Java_Writer_completeCommit inner path)
  then have wa: "write_action inner" using cc by simp
  have call_eq: "java_call state action = java_call state (Java_Writer_completeCommit inner path)"
    using Java_Writer_completeCommit by simp
  show ?thesis
  proof (cases "java_pending state (action_node inner) = Some inner
                \<and> \<not> java_failed state (action_node inner)
                \<and> path \<in> java_remaining state (action_node inner)")
    case False
    then have "java_call state (Java_Writer_completeCommit inner path) = state" by (auto simp: Let_def)
    then show ?thesis using call_eq by simp
  next
    case True
    then have pending: "java_pending state (action_node inner) = Some inner"
      and nf: "\<not> java_failed state (action_node inner)"
      and pa: "path \<in> java_remaining state (action_node inner)" by simp_all
    show ?thesis
    proof (cases "java_remaining state (action_node inner) = {path}")
      case more: False
      show ?thesis using call_eq complete_commit_more[OF writer pending nf pa more] by simp
    next
      case last: True
      show ?thesis
        using call_eq complete_commit_last[OF writer pending nf pa last] wa
        by (intro disjI2 exI[of _ inner] conjI) simp_all
    qed
  qed
next
  case (Java_Writer_completeCommit_fails inner)
  then show ?thesis by (auto simp: Let_def split: if_splits)
qed

theorem messages_bounded_ok_call:
  assumes bounded: "messages_bounded_ok state"
  assumes contract: "java_call state action \<noteq> state \<longrightarrow> caller_contract
                                                          initial_configuration
                                                          state
                                                          action"
  shows "messages_bounded_ok (java_call state action)"
  unfolding messages_bounded_ok_def
proof (intro ballI allI impI)
  fix message node message_term message_position
  assume in_next: "message \<in> java_messages (java_call state action)"
    and issued: "master_bound_of message = Some (node, message_term, message_position)"
  have mono: "lifecycle_mono state (java_call state action) node" by (rule lifecycle_mono_call[OF contract])
  show "(java_started (java_call state action) node
         \<or> java_decommissioned (java_call state action) node)
        \<and> (java_started (java_call state action) node \<longrightarrow>
             message_term \<le> on_disk_term (java_persisted_state (java_call state action) node)
             \<and> message_position \<le> on_disk_position (java_persisted_state (java_call state action) node))"
  proof (cases "message \<in> java_messages state")
    case old: True
    from bounded old issued have ob: "(java_started state node \<or> java_decommissioned state node)
                                      \<and> (java_started state node \<longrightarrow>
                                           message_term \<le> on_disk_term (java_persisted_state state node)
                                           \<and> message_position \<le> on_disk_position (java_persisted_state state node))"
      unfolding messages_bounded_ok_def by blast
    show ?thesis
    proof (cases "java_started state node")
      case started: True
      then have bound: "message_term \<le> on_disk_term (java_persisted_state state node)
                        \<and> message_position \<le> on_disk_position (java_persisted_state state node)"
        using ob by simp
      have touched: "java_started (java_call state action) node
                     \<or> java_decommissioned (java_call state action) node"
        using mono started unfolding lifecycle_mono_def by blast
      have kept: "java_started (java_call state action) node \<Longrightarrow>
          persisted_le (java_persisted_state state node) (java_persisted_state (java_call state action) node)"
        using mono started unfolding lifecycle_mono_def by blast
      show ?thesis
      proof (rule conjI[OF touched], rule impI)
        assume next_started: "java_started (java_call state action) node"
        from kept[OF next_started] bound show
          "message_term \<le> on_disk_term (java_persisted_state (java_call state action) node)
           \<and> message_position \<le> on_disk_position (java_persisted_state (java_call state action) node)"
          unfolding persisted_le_def by (blast intro: order_trans)
      qed
    next
      case not_started: False
      with ob have decommissioned: "java_decommissioned state node" by blast
      then have dn: "java_decommissioned (java_call state action) node" using mono unfolding lifecycle_mono_def by blast
      then have ns: "\<not> java_started (java_call state action) node" using started_alive by blast
      show ?thesis using dn ns by blast
    qed
  next
    case new: False
    show ?thesis
    proof (cases "write_step action")
      case nonwrite: False
      from emitted_bound_call[OF nonwrite in_next new issued]
      show ?thesis by blast
    next
      case True
      have cc: "caller_contract initial_configuration state action"
      proof (rule ccontr)
        assume "\<not> caller_contract initial_configuration state action"
        with contract have "java_call state action = state" by blast
        then show False using in_next new by simp
      qed
      from step_emission[OF cc True, of node] show ?thesis
      proof
        assume "java_messages (java_call state action) = java_messages state"
        then show ?thesis using in_next new by simp
      next
        assume "\<exists>inner. write_action inner
                        \<and> java_messages (java_call state action) = java_messages (java_call state inner)
                        \<and> java_started (java_call state action) node = java_started (java_complete state inner) node
                        \<and> java_persisted_state (java_call state action) node = java_persisted_state (java_complete state inner) node"
        then obtain inner where wa: "write_action inner"
          and msgs: "java_messages (java_call state action) = java_messages (java_call state inner)"
          and started_eq: "java_started (java_call state action) node = java_started (java_complete state inner) node"
          and ps_eq: "java_persisted_state (java_call state action) node = java_persisted_state (java_complete state inner) node"
          by blast
        have inner_nonstep: "\<not> write_step inner" using wa by (cases inner) simp_all
        from emitted_bound_call[OF inner_nonstep _ new issued] in_next msgs
        have emitted: "\<not> is_start inner
                       \<and> java_started (java_call state inner) node
                       \<and> message_term \<le> on_disk_term (java_persisted_state (java_call state inner) node)
                       \<and> message_position \<le> on_disk_position (java_persisted_state (java_call state inner) node)"
          by simp
        then have "java_complete state inner = java_call state inner" by (simp add: java_complete_nonstart)
        then show ?thesis using emitted started_eq ps_eq by simp
      qed
    qed
  qed
qed

end

section \<open>The recorded paths meet the active paths, and the copies on the paths of a write are bounded\<close>

text \<open>
  \<^bold>\<open>Why the paths guarantee anything to a coordinating-only or starting node.\<close> The guarantee of a node (\<open>node_guarantee\<close>) is the least term and the least
  position of the copies on its recorded paths. The two invariants below say what it is at most, and the last results of this section
  (\<open>node_guarantee_mono_call\<close>, \<open>java_restart_reads_guarantee\<close> in \<open>Persisted_State\<close>) what it is at least. They are used when the stored persisted state of a coordinating-only or
  starting node follows the guarantee (the later steps of the plan in \<open>PLAN_recorded_paths.md\<close>).

  \<open>recorded_meets_ok\<close>: for every node that has started the recorded paths are empty or meet its active paths, and, while a write is pending, they are empty or meet the paths of that
  write (\<open>writer_paths\<close>: the active paths for an ordinary write, the paths that it is given for a start). A start meets them by the contract of a restart (\<open>restart_paths_ok\<close>); the last
  step of a write makes them the paths of the write; no other step changes them or the active paths. A node that is starting up keeps the active paths and recorded
  paths of the incarnation that it replaces, so the second part of the statement is what says that its start meets them.

  \<open>copies_bounded_ok\<close>, per node, three statements. (1) A pending write is a start exactly when the node is starting up (not running). (2) The copies on the paths of a
  pending write are at most its target, in term and in position (\<open>store_bounded\<close>). (3) For a node that is running as a coordinating-only node and still has the term and position that it read at its
  start (\<open>startup_persisted = Some\<close>), the copies on its active paths are at most that term and position. These are the upper bounds that the guarantee needs:
  with the previous invariant the guarantee is at most the target of a pending write (\<open>java_guarantee_below_target\<close>), and, for a coordinating-only node, at most the startup term and position (\<open>java_guarantee_below_startup\<close>).
  For a node that is running with another role and has no write pending there is nothing more to say: every active path holds its persisted state (\<open>derived_ok\<close>), and the guarantee is the
  persisted state (\<open>java_guarantee_running\<close>), which for a master-eligible node is its in-memory term and position.

  The bound is on the active paths (or the paths of the write), not on every path that the node has: a path that the operator removed keeps what it held, and a copy is only legitimate with some term
  (\<open>ahead_any\<close>), so a removed path can hold a term above anything that the node has now.
\<close>

definition recorded_meets_at :: "java_state \<Rightarrow> node \<Rightarrow> bool" where
  "recorded_meets_at state node \<longleftrightarrow>
    (java_started state node \<longrightarrow>
       (java_recorded state node = {} \<or> java_recorded state node \<inter> java_active state node \<noteq> {})
       \<and> (\<forall>action. java_pending state node = Some action \<longrightarrow>
            java_recorded state node = {}
            \<or> java_recorded state node \<inter> writer_paths state action \<noteq> {}))"

definition recorded_meets_ok :: "java_state \<Rightarrow> bool" where
  "recorded_meets_ok state \<longleftrightarrow> (\<forall>node. recorded_meets_at state node)"

definition store_bounded :: "path_store \<Rightarrow> data_path set \<Rightarrow> nat \<Rightarrow> position \<Rightarrow> bool" where
  "store_bounded store paths bound_term bound_position \<longleftrightarrow>
    (\<forall>path\<in>paths. \<forall>copy. store path = Some copy \<longrightarrow>
       on_disk_term copy \<le> bound_term \<and> on_disk_position copy \<le> bound_position)"

definition copies_bounded_at :: "java_state \<Rightarrow> node \<Rightarrow> bool" where
  "copies_bounded_at state node \<longleftrightarrow>
    (\<forall>action. java_pending state node = Some action \<longrightarrow> (is_start action \<longleftrightarrow> \<not> java_running state node))
    \<and> (\<forall>action target. java_pending state node = Some action \<longrightarrow> java_target state node = Some target \<longrightarrow>
         store_bounded
             (java_copies state node)
             (writer_paths state action)
             (on_disk_term target)
             (on_disk_position target))
    \<and> (java_running state node \<longrightarrow> node_role (java_memory state node) = Coordinating_Only \<longrightarrow>
         (\<forall>startup_term startup_position.
            startup_persisted (java_memory state node) = Some (startup_term, startup_position) \<longrightarrow>
            store_bounded
                (java_copies state node)
                (java_active state node)
                startup_term
                startup_position))"

definition copies_bounded_ok :: "java_state \<Rightarrow> bool" where
  "copies_bounded_ok state \<longleftrightarrow> (\<forall>node. copies_bounded_at state node)"

lemma recorded_meets_ok_initial: "recorded_meets_ok java_initial"
  by (simp add: recorded_meets_ok_def recorded_meets_at_def java_started_def java_initial_def)

lemma copies_bounded_ok_initial: "copies_bounded_ok java_initial"
  by (simp add: copies_bounded_ok_def copies_bounded_at_def java_pending_def java_running_def java_initial_def)

text \<open>
  What a restart reads is at least every copy of the paths that it is given, in term and in position.
\<close>

lemma load_best_bounded:
  assumes "load_best_on_disk_state store paths read_state"
  shows "store_bounded store paths (on_disk_term read_state) (on_disk_position read_state)"
  unfolding store_bounded_def
proof (intro ballI allI impI)
  fix path copy
  assume path: "path \<in> paths" and copy: "store path = Some copy"
  have in_copies: "copy \<in> path_copies store paths" using path copy unfolding path_copies_def by blast
  from assms in_copies obtain best where best: "best \<in> path_copies store paths"
    and rank: "\<forall>other\<in>path_copies store paths. on_disk_state_order other \<le> on_disk_state_order best"
    and terms: "\<forall>other\<in>path_copies store paths. on_disk_term other \<le> on_disk_term read_state"
    and read_eq: "read_state = best\<lparr>on_disk_term := on_disk_term read_state\<rparr>"
    unfolding load_best_on_disk_state_def by auto
  have "on_disk_position copy \<le> on_disk_position best"
    by (rule on_disk_state_order_position_le) (use rank in_copies in blast)
  moreover have "on_disk_position read_state = on_disk_position best" using read_eq by (metis on_disk_state.select_convs(2) on_disk_state.surjective on_disk_state.update_convs(1))
  ultimately show "on_disk_term copy \<le> on_disk_term read_state
                   \<and> on_disk_position copy \<le> on_disk_position read_state"
    using terms in_copies by simp
qed

lemma write_call_running:
  assumes "write_action a" "\<not> is_start a" "java_call state a \<noteq> state"
  shows "java_running state (action_node a)"
proof -
  have nonstep: "\<not> write_step a" using assms(1) by (cases a) simp_all
  have not_decommission: "\<And>node. a \<noteq> Java_Decommission node" using assms(1) by auto
  have shape: "plain_shape state (java_call state a) (action_node a)"
    by (rule plain_shape_call[OF nonstep assms(2) not_decommission])
  then show ?thesis using assms(3) unfolding plain_shape_def by blast
qed

text \<open>
  The guarantee of a set of paths is below any bound that one of them holds a copy below, and does not fall when a copy that is
  not below it replaces another.
\<close>

definition pair_below :: "nat \<times> position \<Rightarrow> nat \<times> position \<Rightarrow> bool" where
  "pair_below first second \<longleftrightarrow> fst first \<le> fst second \<and> snd first \<le> snd second"

lemma guarantee_below_bound:
  assumes bounded: "store_bounded store paths bound_term bound_position"
  assumes meet: "recorded = {} \<or> recorded \<inter> paths \<noteq> {}"
  shows "pair_below (guarantee_of_paths store recorded) (bound_term, bound_position)"
proof (cases "recorded = {}")
  case True
  then show ?thesis
    by (simp add: pair_below_def guarantee_of_paths_empty no_on_disk_state_def position_zero_least)
next
  case nonempty: False
  with meet obtain path where path: "path \<in> recorded" "path \<in> paths" by blast
  have term_le: "path_term store path \<le> bound_term"
    using bounded path(2) unfolding store_bounded_def path_term_def path_on_disk_state_def
    by (cases "store path") (auto simp: no_on_disk_state_def)
  have position_le: "path_position store path \<le> bound_position"
    using bounded path(2) unfolding store_bounded_def path_position_def path_on_disk_state_def
    by (cases "store path") (auto simp: no_on_disk_state_def position_zero_least)
  have "guarantee_term store recorded \<le> path_term store path" using guarantee_term_spec[OF nonempty] path(1) by blast
  moreover have "guarantee_position store recorded \<le> path_position store path"
    using guarantee_position_spec[OF nonempty] path(1) by blast
  ultimately show ?thesis using term_le position_le unfolding pair_below_def by (auto intro: order_trans)
qed

lemma guarantee_update_mono:
  assumes below: "pair_below (guarantee_of_paths store recorded) (on_disk_term new_copy, on_disk_position new_copy)"
  shows "pair_below (guarantee_of_paths store recorded) (guarantee_of_paths (store(path \<mapsto> new_copy)) recorded)"
proof (cases "recorded = {}")
  case True
  then show ?thesis by (simp add: pair_below_def guarantee_of_paths_def guarantee_term_def guarantee_position_def)
next
  case nonempty: False
  note old_term = guarantee_term_spec[OF nonempty, of store]
  note old_position = guarantee_position_spec[OF nonempty, of store]
  note new_term = guarantee_term_spec[OF nonempty, of "store(path \<mapsto> new_copy)"]
  note new_position = guarantee_position_spec[OF nonempty, of "store(path \<mapsto> new_copy)"]
  from new_term obtain term_path where tp: "term_path \<in> recorded"
    "path_term (store(path \<mapsto> new_copy)) term_path = guarantee_term (store(path \<mapsto> new_copy)) recorded" by blast
  from new_position obtain position_path where pp: "position_path \<in> recorded"
    "path_position (store(path \<mapsto> new_copy)) position_path = guarantee_position (store(path \<mapsto> new_copy)) recorded" by blast
  have term_ok: "guarantee_term store recorded \<le> guarantee_term (store(path \<mapsto> new_copy)) recorded"
  proof (cases "term_path = path")
    case True
    then have "path_term (store(path \<mapsto> new_copy)) term_path = on_disk_term new_copy"
      by (simp add: path_term_def path_on_disk_state_def)
    then show ?thesis using tp(2) below unfolding pair_below_def by simp
  next
    case False
    then have "path_term (store(path \<mapsto> new_copy)) term_path = path_term store term_path"
      by (simp add: path_term_def path_on_disk_state_def)
    then show ?thesis using tp old_term by auto
  qed
  have position_ok: "guarantee_position store recorded \<le> guarantee_position (store(path \<mapsto> new_copy)) recorded"
  proof (cases "position_path = path")
    case True
    then have "path_position (store(path \<mapsto> new_copy)) position_path = on_disk_position new_copy"
      by (simp add: path_position_def path_on_disk_state_def)
    then show ?thesis using pp(2) below unfolding pair_below_def by simp
  next
    case False
    then have "path_position (store(path \<mapsto> new_copy)) position_path = path_position store position_path"
      by (simp add: path_position_def path_on_disk_state_def)
    then show ?thesis using pp old_position by auto
  qed
  show ?thesis using term_ok position_ok unfolding pair_below_def guarantee_of_paths_def by simp
qed

lemma pair_below_trans: "pair_below first second \<Longrightarrow> pair_below second third \<Longrightarrow> pair_below first third"
  unfolding pair_below_def by (auto intro: order_trans)

lemma pair_below_refl: "pair_below pair pair" by (simp add: pair_below_def)

lemma writer_paths_nonstart_any: "\<not> is_start a \<Longrightarrow> writer_paths s a = java_active s (action_node a)"
  by (cases a) simp_all

locale copies_state_bounds = copies_state +
  assumes meets: "recorded_meets_ok state"
  assumes bounded: "copies_bounded_ok state"

context copies_state_bounds
begin

text \<open>
  A call that is not a step of a write, a start or a decommission leaves the startup state of the node that it updates as it was, or
  clears it (the first commit of a coordinating-only node).
\<close>

lemma plain_call_startup:
  assumes "\<not> write_step action" "\<not> is_start action" "\<And>node. action \<noteq> Java_Decommission node"
  shows "startup_persisted (java_memory (java_call state action) (action_node action)) = None
         \<or> startup_persisted (java_memory (java_call state action) (action_node action))
           = startup_persisted (java_memory state (action_node action))"
proof (cases action)
  case (Java_Decommission node)
  then show ?thesis using assms(3)[of node] by simp
qed (use assms in \<open>simp_all add: Let_def java_put_def java_persist_def split: if_splits option.splits prod.splits\<close>)

lemma java_with_write_keep_target:
  "java_target (java_with_write state node (java_writing state node) remaining failed) node = java_target state node"
proof (cases "java_started state node")
  case True
  then show ?thesis by (simp add: java_target_writing)
next
  case False
  have none: "\<And>s. \<not> java_started s node \<Longrightarrow> java_target s node = None"
  proof -
    fix s
    assume "\<not> java_started s node"
    then show "java_target s node = None" by (cases "java_node s node") (simp_all add: java_target_def java_started_def)
  qed
  have "\<not> java_started (java_with_write state node (java_writing state node) remaining failed) node" using False by simp
  from none[OF this] none[OF False] show ?thesis by simp
qed

lemma java_with_write_keep:
  "java_pending (java_with_write state node (java_writing state node) remaining failed) node = java_pending state node"
proof (cases "java_started state node")
  case True
  then show ?thesis by (simp add: java_pending_writing)
next
  case False
  then have "java_pending state node = None" using java_pending_started by blast
  moreover have "java_pending (java_with_write state node (java_writing state node) remaining failed) node = None"
  proof (rule ccontr)
    assume "java_pending (java_with_write state node (java_writing state node) remaining failed) node \<noteq> None"
    then have "java_started (java_with_write state node (java_writing state node) remaining failed) node"
      by (rule java_pending_started)
    then show False using False by simp
  qed
  ultimately show ?thesis by simp
qed

text \<open>
  \<^bold>\<open>The shapes of a call.\<close> Every call that the caller contract allows is of one of these shapes, and each shape has what the proofs of the invariants of a node
  need: a call that changes nothing; a call that does not write, start or decommission (it keeps the role of the node, and its startup state or clears it); a
  decommission; a start in one step; the first step of a write that is not a start, which stores the persisted state that the call returns as the target; the first
  step of a start; a step of a write that is not the last, and the last step; and a failure.
\<close>

lemma call_shape:
  assumes contract: "java_call state action \<noteq> state \<longrightarrow> caller_contract
                                                          initial_configuration
                                                          state
                                                          action"
  obtains
    (same) "java_call state action = state"
  | (plain) "\<not> write_step action" "\<not> is_start action" "\<And>other. action \<noteq> Java_Decommission other"
      "plain_shape state (java_call state action) (action_node action)"
      "node_role (java_memory (java_call state action) (action_node action)) = node_role (java_memory state (action_node action))"
      "startup_persisted (java_memory (java_call state action) (action_node action)) = None
       \<or> startup_persisted (java_memory (java_call state action) (action_node action))
         = startup_persisted (java_memory state (action_node action))"
  | (decommission) node where "action = Java_Decommission node"
  | (start) node new_role paths read_state where
      "action = Java_GatewayMetaState_start node new_role paths read_state"
      "\<not> java_decommissioned state node"
      "restart_contract state node paths read_state"
      "new_role = Coordinating_Only \<or> \<not> java_started state node"
      "java_call state action
       = java_with_guarantee
             (java_start
                  state
                  node
                  (if new_role = Coordinating_Only then java_persisted_state state node else read_state)
                  ((memory_of_persisted_state new_role read_state)\<lparr>ephemeral_id := Suc (java_ephemeral_id state node)\<rparr>)
                  paths
                  (if new_role = Coordinating_Only then java_recorded state node else paths))
             node"
  | (prepare) inner where
      "action = Java_Writer_prepareCommit inner" "\<not> is_start inner" "write_action inner"
      "action_contract initial_configuration state inner"
      "java_started state (action_node inner)"
      "java_pending state (action_node inner) = None"
      "java_call state inner \<noteq> state"
      "java_call_target state inner \<noteq> None"
      "java_call state action
       = java_with_write
             state
             (action_node inner)
             (Some (inner, java_persisted_state (java_call state inner) (action_node inner)))
             (java_active state (action_node inner))
             False"
  | (prepare_start) inner node new_role paths read_state where
      "action = Java_Writer_prepareCommit inner"
      "inner = Java_GatewayMetaState_start node new_role paths read_state"
      "write_action inner" "action_contract initial_configuration state inner"
      "java_started state node" "restart_contract state node paths read_state"
      "java_call state action = java_to_starting state node inner paths"
  | (more) inner path where
      "action = Java_Writer_completeCommit inner path"
      "write_action inner" "action_contract initial_configuration state inner"
      "java_started state (action_node inner)"
      "java_pending state (action_node inner) = Some inner"
      "\<not> java_failed state (action_node inner)"
      "path \<in> java_remaining state (action_node inner)"
      "java_remaining state (action_node inner) \<noteq> {path}"
      "java_target state (action_node inner) = Some (java_persisted_state (java_complete state inner) (action_node inner))"
      "java_call state action
       = java_with_guarantee
           (java_with_write
                (java_with_copies
                     state
                     (action_node inner)
                     ((java_copies state (action_node inner))
                      (path \<mapsto> java_persisted_state (java_complete state inner) (action_node inner))))
                (action_node inner)
                (Some (inner, java_persisted_state (java_complete state inner) (action_node inner)))
                (java_remaining state (action_node inner) - {path})
                False)
           (action_node inner)"
  | (last) inner path where
      "action = Java_Writer_completeCommit inner path"
      "write_action inner" "action_contract initial_configuration state inner"
      "java_started state (action_node inner)"
      "java_pending state (action_node inner) = Some inner"
      "\<not> java_failed state (action_node inner)"
      "path \<in> java_remaining state (action_node inner)"
      "java_remaining state (action_node inner) = {path}"
      "java_target state (action_node inner) = Some (java_persisted_state (java_complete state inner) (action_node inner))"
      "java_call state action
       = java_with_recorded
             (java_with_copies
                  (java_with_write (java_complete state inner) (action_node inner) None {} False)
                  (action_node inner)
                  ((java_copies (java_complete state inner) (action_node inner))
                   (path \<mapsto> java_persisted_state (java_complete state inner) (action_node inner))))
             (action_node inner)
             (writer_paths state inner)"
  | (fails) inner where
      "action = Java_Writer_completeCommit_fails inner"
      "java_call state action
       = java_with_write
             state
             (action_node inner)
             (java_writing state (action_node inner))
             (java_remaining state (action_node inner))
             True"
proof (cases "java_call state action = state")
  case True
  then show ?thesis by (rule same)
next
  case changed: False
  with contract have cc: "caller_contract initial_configuration state action" by simp
  show ?thesis
  proof (cases "write_step action")
    case nonwrite: False
    show ?thesis
    proof (cases "is_start action")
      case nonstart: False
      show ?thesis
      proof (cases "\<exists>other. action = Java_Decommission other")
        case True
        then obtain other where "action = Java_Decommission other" by blast
        then show ?thesis by (rule decommission)
      next
        case nodecom: False
        then have notdecom: "\<And>other. action \<noteq> Java_Decommission other" by blast
        show ?thesis
          by (rule plain[OF nonwrite nonstart notdecom plain_shape_call[OF nonwrite nonstart notdecom]
                plain_call_role[OF nonwrite nonstart notdecom] plain_call_startup[OF nonwrite nonstart notdecom]])
      qed
    next
      case True
      then obtain node new_role paths read_state where action_def:
        "action = Java_GatewayMetaState_start node new_role paths read_state"
        by (cases action) simp_all
      show ?thesis
      proof (cases "java_decommissioned state node")
        case True
        then show ?thesis using action_def changed by simp
      next
        case alive: False
        from cc action_def have rc: "restart_contract state node paths read_state"
          and role: "new_role = Coordinating_Only \<or> \<not> java_started state node"
          by (simp_all del: java_call.simps)
        have call: "java_call state action
                    = java_with_guarantee
                        (java_start
                             state
                             node
                             (if new_role = Coordinating_Only then java_persisted_state state node else read_state)
                             ((memory_of_persisted_state new_role read_state)\<lparr>ephemeral_id := Suc (java_ephemeral_id state node)\<rparr>)
                             paths
                             (if new_role = Coordinating_Only then java_recorded state node else paths))
                        node"
          using alive action_def by simp
        show ?thesis by (rule start[OF action_def alive rc role call])
      qed
    qed
  next
    case True
    then show ?thesis
    proof (cases rule: write_step_cases)
      case (Java_Writer_prepareCommit inner)
      then have pc: "caller_contract initial_configuration state (Java_Writer_prepareCommit inner)" using cc by simp
      from caller_contract_prepare[OF pc copies recorded]
      have wa: "write_action inner" and ac: "action_contract initial_configuration state inner" by simp_all
      from changed Java_Writer_prepareCommit
      have cond: "java_started state (action_node inner)
                  \<and> (is_start inner
                     \<or> (java_pending state (action_node inner) = None
                        \<and> java_call_target state inner \<noteq> None
                        \<and> java_call state inner \<noteq> state))"
        using wa by (auto simp: Let_def split: if_splits)
      show ?thesis
      proof (cases "is_start inner")
        case start_inner: True
        then obtain node new_role paths read_state where inner_def:
          "inner = Java_GatewayMetaState_start node new_role paths read_state"
          by (cases inner) simp_all
        have rc: "restart_contract state node paths read_state"
          using pc inner_def Java_Writer_prepareCommit by (simp del: java_call.simps)
        have call: "java_call state action = java_to_starting state node inner paths"
          using cond start_inner inner_def Java_Writer_prepareCommit wa by (simp add: Let_def)
        show ?thesis
          by (rule prepare_start[OF Java_Writer_prepareCommit inner_def wa ac _ rc call]) (use cond inner_def in simp)
      next
        case nonstart: False
        from cond nonstart obtain prepared where tgt: "java_call_target state inner = Some prepared" by blast
        then have prepared_eq: "prepared = java_persisted_state (java_call state inner) (action_node inner)"
          by (rule java_call_target_persisted[OF wa nonstart])
        have call: "java_call state action
                    = java_with_write
                          state
                          (action_node inner)
                          (Some (inner, java_persisted_state (java_call state inner) (action_node inner)))
                          (java_active state (action_node inner))
                          False"
          using cond nonstart wa Java_Writer_prepareCommit writer_paths_nonstart[OF nonstart] tgt prepared_eq
          by (simp add: Let_def)
        show ?thesis
          by (rule prepare[OF Java_Writer_prepareCommit nonstart wa ac _ _ _ _ call]) (use cond nonstart in auto)
      qed
    next
      case (Java_Writer_completeCommit inner path)
      then have wa: "write_action inner" and ac: "action_contract initial_configuration state inner"
        using cc by simp_all
      have guard: "java_pending state (action_node inner) = Some inner
                   \<and> \<not> java_failed state (action_node inner)
                   \<and> path \<in> java_remaining state (action_node inner)"
      proof (rule ccontr)
        assume "\<not> ?thesis"
        then have "java_call state (Java_Writer_completeCommit inner path) = state" by (auto simp: Let_def)
        then show False using changed Java_Writer_completeCommit by simp
      qed
      then have pending: "java_pending state (action_node inner) = Some inner"
        and nf: "\<not> java_failed state (action_node inner)"
        and pa: "path \<in> java_remaining state (action_node inner)" by simp_all
      have started: "java_started state (action_node inner)" by (rule java_pending_started) (simp add: pending)
      obtain stored where stored: "java_target state (action_node inner) = Some stored"
        using java_pending_target[OF pending] by blast
      have stored_eq: "stored = java_persisted_state (java_complete state inner) (action_node inner)"
        by (rule writer_target_persisted[OF writer pending stored nf])
      have target: "java_target state (action_node inner) = Some (java_persisted_state (java_complete state inner) (action_node inner))"
        using stored stored_eq by simp
      show ?thesis
      proof (cases "java_remaining state (action_node inner) = {path}")
        case not_last: False
        have call: "java_call state action
              = java_with_guarantee
                  (java_with_write
                       (java_with_copies
                            state
                            (action_node inner)
                            ((java_copies state (action_node inner))
                             (path \<mapsto> java_persisted_state (java_complete state inner) (action_node inner))))
                       (action_node inner)
                       (Some (inner, java_persisted_state (java_complete state inner) (action_node inner)))
                       (java_remaining state (action_node inner) - {path})
                       False)
                  (action_node inner)"
          using complete_commit_more[OF writer pending nf pa not_last] Java_Writer_completeCommit by simp
        show ?thesis by (rule more[OF Java_Writer_completeCommit wa ac started pending nf pa not_last target call])
      next
        case last_path: True
        have call: "java_call state action
              = java_with_recorded
                    (java_with_copies
                         (java_with_write
                              (java_complete state inner)
                              (action_node inner)
                              None
                              {}
                              False)
                         (action_node inner)
                         ((java_copies (java_complete state inner) (action_node inner))
                          (path \<mapsto> java_persisted_state (java_complete state inner) (action_node inner))))
                    (action_node inner)
                    (writer_paths state inner)"
          using complete_commit_last[OF writer pending nf pa last_path] Java_Writer_completeCommit by simp
        show ?thesis by (rule last[OF Java_Writer_completeCommit wa ac started pending nf pa last_path target call])
      qed
    next
      case (Java_Writer_completeCommit_fails inner)
      have "java_call state action
            = java_with_write
                  state
                  (action_node inner)
                  (java_writing state (action_node inner))
                  (java_remaining state (action_node inner))
                  True"
        using changed Java_Writer_completeCommit_fails by (auto simp: Let_def split: if_splits)
      then show ?thesis by (rule fails[OF Java_Writer_completeCommit_fails])
    qed
  qed
qed

text \<open>
  \<^bold>\<open>What a pending write looks like (\<open>pending_shape_ok\<close>).\<close> Preservation. A write that a node that is running as a coordinating-only node makes is the first commit: the first step
  of a write that is not a start is taken only if the call changes the persisted state that the node persists (\<open>caller_contract\<close>, \<open>java_call\<close>), and the only call that does that
  for a coordinating-only node is \<open>handleCommit\<close> of a node that remembers the state that it started with and whose position is the one that it accepted (\<open>coord_write_commit\<close>).
\<close>

lemma coord_write_commit:
  assumes role: "node_role (java_memory state (action_node a)) = Coordinating_Only"
    and wa: "write_action a" and nonstart: "\<not> is_start a"
    and target: "java_call_target state a \<noteq> None"
  shows "\<exists>leader position. a = Java_CoordinationState_handleCommit (action_node a) leader position
                           \<and> startup_persisted (java_memory state (action_node a)) \<noteq> None
                           \<and> position_term position = current_term (java_memory state (action_node a))
                           \<and> position = last_accepted_position (java_memory state (action_node a))"
  using coord_call_cases[OF role wa nonstart] target by (elim disjE exE conjE) auto

lemma pending_shape_at_cong:
  assumes "java_node next_state node = java_node state node"
  shows "pending_shape_at next_state node = pending_shape_at state node"
  by (simp add: pending_shape_at_def java_pending_def java_running_def java_memory_def java_failed_def java_starting_def java_target_def assms)

lemma pending_shape_ok_update:
  assumes others: "\<And>other. other \<noteq> node \<Longrightarrow> java_node next_state other = java_node state other"
  assumes node_ok: "pending_shape_at next_state node"
  shows "pending_shape_ok next_state"
  unfolding pending_shape_ok_def
proof
  fix other
  show "pending_shape_at next_state other"
  proof (cases "other = node")
    case True
    then show ?thesis using node_ok by simp
  next
    case False
    then show ?thesis using pending_shape_at_cong[OF others[OF False]] pending_shape unfolding pending_shape_ok_def by blast
  qed
qed

lemma pending_shape_at_same:
  assumes old: "pending_shape_at state node"
  assumes "java_running next_state node = java_running state node"
    "java_pending next_state node = java_pending state node"
    "java_failed next_state node = java_failed state node \<or> java_failed next_state node"
    "java_running state node \<Longrightarrow> java_memory next_state node = java_memory state node"
    "java_starting next_state node = java_starting state node"
    "java_starting state node \<Longrightarrow> java_target next_state node = java_target state node"
    "java_starting state node \<Longrightarrow> java_memory next_state node = java_memory state node"
  shows "pending_shape_at next_state node"
  using old assms unfolding pending_shape_at_def by auto

lemma pending_shape_at_none:
  assumes "java_pending next_state node = None" "\<not> java_starting next_state node"
  shows "pending_shape_at next_state node"
  using assms unfolding pending_shape_at_def by simp

lemma java_complete_running:
  assumes wa: "write_action a" and ok: "is_start a \<or> java_running state (action_node a)"
  shows "java_running (java_complete state a) (action_node a)"
proof (cases "is_start a")
  case True
  then obtain node new_role paths read_state where a_def: "a = Java_GatewayMetaState_start
                                                                   node
                                                                   new_role
                                                                   paths
                                                                   read_state"
    by (cases a) simp_all
  then show ?thesis by (simp add: java_complete_start java_running_def java_start_def)
next
  case nonstart: False
  then have run: "java_running state (action_node a)" using ok by blast
  have nonstep: "\<not> write_step a" using wa by (cases a) simp_all
  have notdecom: "\<And>node. a \<noteq> Java_Decommission node" using wa by auto
  have shape: "plain_shape state (java_call state a) (action_node a)" by (rule plain_shape_call[OF nonstep nonstart notdecom])
  then show ?thesis using run java_complete_nonstart[OF nonstart] unfolding plain_shape_def by (auto simp: java_running_def java_set_def)
qed

lemma others_of_call:
  assumes "action_node action = target_node"
  shows "\<And>other. other \<noteq> target_node \<Longrightarrow> java_node (java_call state action) other = java_node state other"
  using java_call_other_node assms by blast

theorem pending_shape_ok_call:
  assumes contract: "java_call state action \<noteq> state \<longrightarrow> caller_contract
                                                          initial_configuration
                                                          state
                                                          action"
  shows "pending_shape_ok (java_call state action)"
  using contract
proof (cases rule: call_shape)
  case same
  then show ?thesis using pending_shape by simp
next
  case plain
  note plain_facts = plain(1,2,3)
  show ?thesis
  proof (cases "java_call state action = state")
    case True
    then show ?thesis using pending_shape by simp
  next
    case changed: False
    with contract have cc: "caller_contract initial_configuration state action" by simp
    from plain(4) changed obtain persisted_state memory messages where
      run: "java_running state (action_node action)"
      and eq: "java_call state action = (java_set state (action_node action) persisted_state memory)\<lparr>java_messages := messages\<rparr>"
      unfolding plain_shape_def by blast
    have old_node: "pending_shape_at state (action_node action)" using pending_shape unfolding pending_shape_ok_def by blast
    have contract_plain: "java_pending state (action_node action) = None
                          \<or> java_failed state (action_node action)
                          \<or> (\<exists>pending. java_pending state (action_node action) = Some pending
                                       \<and> worker_action pending)"
      by (rule caller_contract_plain[OF plain(1,2) cc])
    have run_next: "java_running (java_call state action) (action_node action)"
      using eq by (simp add: java_running_def java_set_def)
    have node_ok: "pending_shape_at (java_call state action) (action_node action)"
      unfolding pending_shape_at_def
    proof (intro conjI allI impI)
      fix pending_action
      assume "java_pending (java_call state action) (action_node action) = Some pending_action"
      then have "java_pending state (action_node action) = Some pending_action" using eq by simp
      then show "is_start pending_action = (\<not> java_running (java_call state action) (action_node action))"
        using old_node run run_next unfolding pending_shape_at_def by simp
    next
      fix pending_action
      assume r: "java_running (java_call state action) (action_node action)"
        and role: "node_role (java_memory (java_call state action) (action_node action)) = Coordinating_Only"
        and p: "java_pending (java_call state action) (action_node action) = Some pending_action"
        and nf: "\<not> java_failed (java_call state action) (action_node action)"
      have p0: "java_pending state (action_node action) = Some pending_action" using p eq by simp
      have nf0: "\<not> java_failed state (action_node action)" using nf eq by simp
      have role0: "node_role (java_memory state (action_node action)) = Coordinating_Only"
        using role plain(5) by simp
      from old_node run role0 p0 nf0 obtain leader position where
        a_def: "pending_action
                = Java_CoordinationState_handleCommit (action_node action) leader position"
        unfolding pending_shape_at_def by blast
      have "\<not> worker_action pending_action" using a_def by simp
      with contract_plain p0 nf0 show "\<exists>leader position. pending_action = Java_CoordinationState_handleCommit
                                                                              (action_node action)
                                                                              leader
                                                                              position
                                                         \<and> startup_persisted (java_memory (java_call state action) (action_node action)) \<noteq> None
                                                         \<and> position_term position = current_term (java_memory (java_call state action) (action_node action))
                                                         \<and> position = last_accepted_position (java_memory (java_call state action) (action_node action))"
        by simp
    next
      assume "java_starting (java_call state action) (action_node action)"
      then show "\<exists>target. java_target (java_call state action) (action_node action) = Some target
                          \<and> current_term (java_memory (java_call state action) (action_node action)) = on_disk_term target
                          \<and> last_accepted_position (java_memory (java_call state action) (action_node action)) = on_disk_position target"
        using run_next java_running_not_starting by blast
    qed
    show ?thesis
      by (rule pending_shape_ok_update[OF others_of_call[OF refl] node_ok])
  qed
next
  case (decommission node)
  have eq: "java_call state action = state\<lparr>java_node := (java_node state)(node := Decommissioned)\<rparr>" using decommission by simp
  have dec: "java_decommissioned (java_call state action) node" using eq by (simp add: java_decommissioned_def)
  have node_ok: "pending_shape_at (java_call state action) node"
  proof (rule pending_shape_at_none)
    show "java_pending (java_call state action) node = None"
    proof (rule ccontr)
      assume "java_pending (java_call state action) node \<noteq> None"
      then have "java_started (java_call state action) node" by (rule java_pending_started)
      then show False using started_alive dec by blast
    qed
    show "\<not> java_starting (java_call state action) node"
      using eq by (simp add: java_starting_def)
  qed
  show ?thesis
    by (rule pending_shape_ok_update[OF others_of_call[of action node] node_ok]) (use decommission in simp)
next
  case (start node new_role paths read_state)
  have node_ok: "pending_shape_at (java_call state action) node"
    by (rule pending_shape_at_none) (use start(5) in simp_all)
  show ?thesis
    by (rule pending_shape_ok_update[OF others_of_call[of action node] node_ok]) (use start(1) in simp)
next
  case (prepare inner)
  let ?node = "action_node inner"
  have running: "java_running state ?node"
    by (rule write_call_running[OF prepare(3,2,7)])
  have node_ok: "pending_shape_at (java_call state action) ?node"
    unfolding pending_shape_at_def
  proof (intro conjI allI impI)
    fix pending_action
    assume "java_pending (java_call state action) ?node = Some pending_action"
    then have "pending_action = inner" using prepare(9,5) by simp
    then show "is_start pending_action = (\<not> java_running (java_call state action) ?node)"
      using prepare(2,9,5) running by simp
  next
    fix pending_action
    assume r: "java_running (java_call state action) ?node"
      and role: "node_role (java_memory (java_call state action) ?node) = Coordinating_Only"
      and p: "java_pending (java_call state action) ?node = Some pending_action"
    have pa: "pending_action = inner" using p prepare(9,5) by simp
    have role0: "node_role (java_memory state ?node) = Coordinating_Only" using role prepare(9,5) by simp
    from coord_write_commit[OF role0 prepare(3,2) prepare(8)] pa
    show "\<exists>leader position. pending_action = Java_CoordinationState_handleCommit ?node leader position
                            \<and> startup_persisted (java_memory (java_call state action) ?node) \<noteq> None
                            \<and> position_term position = current_term (java_memory (java_call state action) ?node)
                            \<and> position = last_accepted_position (java_memory (java_call state action) ?node)"
      using prepare(9) by simp
  next
    assume "java_starting (java_call state action) ?node"
    then show "\<exists>target. java_target (java_call state action) (?node) = Some target
                        \<and> current_term (java_memory (java_call state action) (?node)) = on_disk_term target
                        \<and> last_accepted_position (java_memory (java_call state action) (?node)) = on_disk_position target"
      using prepare(9) java_running_not_starting[OF running] by simp
  qed
  show ?thesis
    by (rule pending_shape_ok_update[OF others_of_call[of action "action_node inner"] node_ok]) (use prepare(1) in simp)
next
  case (prepare_start inner node new_role paths read_state)
  have node_ok: "pending_shape_at (java_call state action) node"
    unfolding pending_shape_at_def
    using prepare_start(2,3,5,7) java_to_starting_same[OF prepare_start(5), of inner paths]
    by auto
  show ?thesis
    by (rule pending_shape_ok_update[OF others_of_call[of action node] node_ok]) (use prepare_start(1,2) in simp)
next
  case (more inner path)
  have old_node: "pending_shape_at state (action_node inner)" using pending_shape unfolding pending_shape_ok_def by blast
  have node_ok: "pending_shape_at (java_call state action) (action_node inner)"
    by (rule pending_shape_at_same[OF old_node]) (use more(4,5,6,9,10) in simp_all)
  show ?thesis
    by (rule pending_shape_ok_update[OF others_of_call[of action "action_node inner"] node_ok]) (use more(1) in simp)
next
  case (last inner path)
  have old_node: "pending_shape_at state (action_node inner)" using pending_shape unfolding pending_shape_ok_def by blast
  have shape: "is_start inner \<or> java_running state (action_node inner)"
    using old_node last(5) unfolding pending_shape_at_def by blast
  have run: "java_running (java_complete state inner) (action_node inner)" by (rule java_complete_running[OF last(2) shape])
  then have not_starting: "\<not> java_starting (java_complete state inner) (action_node inner)" by (rule java_running_not_starting)
  have node_ok: "pending_shape_at (java_call state action) (action_node inner)"
    by (rule pending_shape_at_none) (use last(10) not_starting in simp_all)
  show ?thesis
    by (rule pending_shape_ok_update[OF others_of_call[of action "action_node inner"] node_ok]) (use last(1) in simp)
next
  case (fails inner)
  have old_node: "pending_shape_at state (action_node inner)" using pending_shape unfolding pending_shape_ok_def by blast
  have node_ok: "pending_shape_at (java_call state action) (action_node inner)"
  proof (cases "java_started state (action_node inner)")
    case started: True
    show ?thesis
      by (rule pending_shape_at_same[OF old_node]) (use fails(2) started in \<open>simp_all add: java_pending_writing java_target_writing\<close>)
  next
    case unstarted: False
    have not_started: "\<not> java_started (java_call state action) (action_node inner)" using fails(2) unstarted by simp
    have "java_pending (java_call state action) (action_node inner) = None"
    proof (rule ccontr)
      assume "java_pending (java_call state action) (action_node inner) \<noteq> None"
      then have "java_started (java_call state action) (action_node inner)" by (rule java_pending_started)
      then show False using not_started by blast
    qed
    moreover have "\<not> java_starting (java_call state action) (action_node inner)"
      using not_started by (auto simp: java_started_def java_starting_def)
    ultimately show ?thesis by (rule pending_shape_at_none)
  qed
  show ?thesis
    by (rule pending_shape_ok_update[OF others_of_call[of action "action_node inner"] node_ok]) (use fails(1) in simp)
qed

text \<open>
  \<^bold>\<open>The recorded paths meet the active paths (\<open>recorded_meets_ok\<close>).\<close> Preservation. The proofs of this and of the next invariant share a frame lemma, which says that a
  node whose started flag, recorded paths, active paths and pending call are as they were is as it was, and an update lemma, which says that the nodes
  that a call does not touch are as they were.
\<close>

lemma recorded_meets_at_fields:
  assumes "java_started next_state node = java_started state node"
    "java_recorded next_state node = java_recorded state node" "java_active next_state node = java_active state node"
    "java_pending next_state node = java_pending state node"
  shows "recorded_meets_at next_state node = recorded_meets_at state node"
proof -
  have paths: "\<And>action. java_pending state node = Some action \<Longrightarrow> writer_paths next_state action = writer_paths state action"
  proof -
    fix action
    assume pending: "java_pending state node = Some action"
    from pending obtain target where "java_target state node = Some target" using java_pending_target by blast
    then have "action_node action = node"
      using progress pending unfolding writer_progress_ok_def writer_progress_at_def by blast
    then show "writer_paths next_state action = writer_paths state action"
      by (intro writer_paths_same) (simp add: assms(3))
  qed
  show ?thesis unfolding recorded_meets_at_def using assms paths by auto
qed

lemma recorded_meets_ok_update:
  assumes others: "\<And>other. other \<noteq> node \<Longrightarrow> java_node next_state other = java_node state other"
  assumes node_ok: "recorded_meets_at next_state node"
  shows "recorded_meets_ok next_state"
  unfolding recorded_meets_ok_def
proof
  fix other
  show "recorded_meets_at next_state other"
  proof (cases "other = node")
    case True
    then show ?thesis using node_ok by simp
  next
    case False
    have old: "recorded_meets_at state other" using meets unfolding recorded_meets_ok_def by blast
    from others[OF False] have fields: "java_started next_state other = java_started state other"
      "java_recorded next_state other = java_recorded state other" "java_active next_state other = java_active state other"
      "java_pending next_state other = java_pending state other"
      by (simp_all add: java_started_def java_recorded_def java_active_def java_pending_def)
    show ?thesis using recorded_meets_at_fields[OF fields] old by simp
  qed
qed

theorem recorded_meets_ok_call:
  assumes contract: "java_call state action \<noteq> state \<longrightarrow> caller_contract
                                                          initial_configuration
                                                          state
                                                          action"
  shows "recorded_meets_ok (java_call state action)"
proof (rule recorded_meets_ok_update[where node = "action_node action"])
  fix other
  assume "other \<noteq> action_node action"
  then show "java_node (java_call state action) other = java_node state other" by (rule java_call_other_node)
next
  have old: "recorded_meets_at state (action_node action)" using meets unfolding recorded_meets_ok_def by blast
  show "recorded_meets_at (java_call state action) (action_node action)"
    using contract
  proof (cases rule: call_shape)
    case same
    then show ?thesis using old by simp
  next
    case plain
    from plain(4) show ?thesis unfolding plain_shape_def
    proof
      assume "java_call state action = state"
      then show ?thesis using old by simp
    next
      assume "java_running state (action_node action)
              \<and> (\<exists>persisted_state memory messages.
                   java_call state action = (java_set
                                                 state
                                                 (action_node action)
                                                 persisted_state
                                                 memory)\<lparr>java_messages := messages\<rparr>)"
      then obtain persisted_state memory messages where running: "java_running state (action_node action)"
        and eq: "java_call state action = (java_set
                                               state
                                               (action_node action)
                                               persisted_state
                                               memory)\<lparr>java_messages := messages\<rparr>"
        by blast
      have started: "java_started state (action_node action)" using running by simp
      have fields: "java_started (java_call state action) (action_node action) = java_started state (action_node action)"
        "java_recorded (java_call state action) (action_node action) = java_recorded state (action_node action)"
        "java_active (java_call state action) (action_node action) = java_active state (action_node action)"
        "java_pending (java_call state action) (action_node action) = java_pending state (action_node action)"
        using started by (simp_all add: eq)
      show ?thesis using recorded_meets_at_fields[OF fields] old by simp
    qed
  next
    case (decommission node)
    then show ?thesis by (simp add: recorded_meets_at_def java_started_def)
  next
    case (start node new_role paths read_state)
    have paths_ne: "paths \<noteq> {}" and meet: "restart_paths_ok (java_recorded state node) paths"
      using start(3) unfolding restart_contract_def by blast+
    show ?thesis
      using start paths_ne meet
      by (cases "new_role = Coordinating_Only") (simp_all add: recorded_meets_at_def restart_paths_ok_def)
  next
    case (prepare inner)
    have started: "java_started state (action_node inner)" using prepare(5) .
    have old_inner: "recorded_meets_at state (action_node inner)" using old prepare(1) by simp
    then have first: "java_recorded state (action_node inner) = {}
                      \<or> java_recorded state (action_node inner) \<inter> java_active state (action_node inner) \<noteq> {}"
      using started unfolding recorded_meets_at_def by blast
    have n: "action_node action = action_node inner" using prepare(1) by simp
    show ?thesis
      using started first
      by (simp add: recorded_meets_at_def n prepare(9) writer_paths_nonstart_any[OF prepare(2)])
  next
    case (prepare_start inner node new_role paths read_state)
    have started: "java_started state node" using prepare_start(5) .
    have first: "java_recorded state node = {}
                 \<or> java_recorded state node \<inter> java_active state node \<noteq> {}"
      using old started prepare_start(1,2) unfolding recorded_meets_at_def by simp
    have meet: "restart_paths_ok (java_recorded state node) paths"
      using prepare_start(6) unfolding restart_contract_def by blast
    show ?thesis
      using prepare_start(1,2,7) java_to_starting_same[OF started, of inner paths] first meet
      by (simp add: recorded_meets_at_def restart_paths_ok_def)
  next
    case (more inner path)
    have n: "action_node action = action_node inner" using more(1) by simp
    have fields: "java_started (java_call state action) (action_node inner) = java_started state (action_node inner)"
      "java_recorded (java_call state action) (action_node inner) = java_recorded state (action_node inner)"
      "java_active (java_call state action) (action_node inner) = java_active state (action_node inner)"
      "java_pending (java_call state action) (action_node inner) = java_pending state (action_node inner)"
      using more(4,5,10) by (simp_all add: more(10))
    show ?thesis unfolding n using recorded_meets_at_fields[OF fields] old[unfolded n] by simp
  next
    case (last inner path)
    have n: "action_node action = action_node inner" using last(1) by simp
    have started_complete: "java_started (java_complete state inner) (action_node inner)"
      by (rule java_complete_write_started[OF last(2) last(4) last(4)])
    have node_facts: "java_active (java_complete state inner) (action_node inner) \<noteq> {}"
      using java_complete_node[OF last(2,3,4)] by blast
    have active_eq: "java_active (java_complete state inner) (action_node inner) = writer_paths state inner"
      by (rule java_complete_active[OF last(2)])
    show ?thesis
      unfolding n
      using last(10) started_complete node_facts active_eq by (simp add: recorded_meets_at_def)
  next
    case (fails inner)
    have n: "action_node action = action_node inner" using fails(1) by simp
    have fields: "java_started (java_call state action) (action_node inner) = java_started state (action_node inner)"
      "java_recorded (java_call state action) (action_node inner) = java_recorded state (action_node inner)"
      "java_active (java_call state action) (action_node inner) = java_active state (action_node inner)"
      "java_pending (java_call state action) (action_node inner) = java_pending state (action_node inner)"
      using fails(2) by (simp_all add: java_with_write_keep)
    show ?thesis unfolding n using recorded_meets_at_fields[OF fields] old[unfolded n] by simp
  qed
qed

text \<open>
  \<^bold>\<open>What a coordinating-only node can write.\<close> A call that writes, made by a node that is running as a coordinating-only node, has no target, or has the first commit's target:
  the state that the node started with, replaced (\<open>replaced_on_disk_state\<close>). Both are read off the memory of the node (\<open>java_write_target\<close>), not off its stored persisted state.
\<close>

lemma coord_write_target:
  assumes role: "node_role (java_memory state (action_node a)) = Coordinating_Only"
    and wa: "write_action a" and nonstart: "\<not> is_start a"
  shows "java_call_target state a = None
         \<or> (\<exists>startup_term startup_position.
               startup_persisted (java_memory state (action_node a)) = Some (startup_term, startup_position)
               \<and> java_call_target state a = Some (replaced_on_disk_state startup_term startup_position))"
  using coord_call_cases[OF role wa nonstart] by blast

lemma link_startup_bound:
  assumes alive: "\<not> java_decommissioned state node"
    and role: "node_role (java_memory state node) = Coordinating_Only"
    and startup: "startup_persisted (java_memory state node) = Some (startup_term, startup_position)"
  shows "on_disk_term (java_persisted_state state node) \<le> startup_term"
    "on_disk_position (java_persisted_state state node) \<le> startup_position"
  using linkedD(8)[OF link alive] role startup unfolding persisted_state_link_def by simp_all

lemma store_bounded_update:
  assumes "store_bounded store paths bound_term bound_position"
    "on_disk_term new_copy \<le> bound_term" "on_disk_position new_copy \<le> bound_position"
  shows "store_bounded (store(path \<mapsto> new_copy)) paths bound_term bound_position"
  using assms unfolding store_bounded_def by auto

lemma target_startup_bound:
  assumes role: "node_role (java_memory state (action_node inner)) = Coordinating_Only"
    and startup: "startup_persisted (java_memory state (action_node inner)) = Some (startup_term, startup_position)"
    and wa: "write_action inner" and nonstart: "\<not> is_start inner"
    and target: "java_call_target state inner = Some target"
  shows "on_disk_term target \<le> startup_term" "on_disk_position target \<le> startup_position"
  using coord_write_target[OF role wa nonstart] target startup by (auto simp: replaced_on_disk_state_def)

lemma writer_paths_pending_same:
  assumes pending: "java_pending state node = Some action" and active: "java_active next_state node = java_active state node"
  shows "writer_paths next_state action = writer_paths state action"
proof -
  from pending obtain target where "java_target state node = Some target" using java_pending_target by blast
  then have "action_node action = node"
    using progress pending unfolding writer_progress_ok_def writer_progress_at_def by blast
  then show ?thesis by (intro writer_paths_same) (simp add: active)
qed

text \<open>
  A call that leaves the running flag, the pending write, its target, the paths, the active paths and the role of a node as they were, and
  does not give it a startup state that it did not have, keeps the invariant of the node.
\<close>

lemma copies_bounded_at_frame:
  assumes old: "copies_bounded_at state node"
  assumes "java_running next_state node = java_running state node"
    "java_pending next_state node = java_pending state node"
    "java_target next_state node = java_target state node"
    "java_copies next_state node = java_copies state node"
    "java_active next_state node = java_active state node"
    "node_role (java_memory next_state node) = node_role (java_memory state node)"
    "startup_persisted (java_memory next_state node) = None
     \<or> startup_persisted (java_memory next_state node) = startup_persisted (java_memory state node)"
  shows "copies_bounded_at next_state node"
proof -
  have paths: "\<And>action. java_pending state node = Some action \<Longrightarrow> writer_paths next_state action = writer_paths state action"
    by (rule writer_paths_pending_same) (use assms in simp_all)
  show ?thesis
    using old assms(2-6) paths unfolding copies_bounded_at_def
  proof (intro conjI allI impI)
    fix action
    assume "java_pending next_state node = Some action"
    then show "is_start action = (\<not> java_running next_state node)" using old assms(2,3) unfolding copies_bounded_at_def by simp
  next
    fix action target
    assume "java_pending next_state node = Some action" "java_target next_state node = Some target"
    then show "store_bounded
                   (java_copies next_state node)
                   (writer_paths next_state action)
                   (on_disk_term target)
                   (on_disk_position target)"
      using old assms(3,4,5) paths unfolding copies_bounded_at_def by simp
  next
    fix startup_term startup_position
    assume run: "java_running next_state node" "node_role (java_memory next_state node) = Coordinating_Only"
      and su: "startup_persisted (java_memory next_state node) = Some (startup_term, startup_position)"
    from su assms(8) have "startup_persisted (java_memory state node) = Some (startup_term, startup_position)" by auto
    then show "store_bounded
                   (java_copies next_state node)
                   (java_active next_state node)
                   startup_term
                   startup_position"
      using old run assms(2,5,6,7,8) unfolding copies_bounded_at_def by simp
  qed
qed

lemma copies_bounded_ok_update:
  assumes others: "\<And>other. other \<noteq> node \<Longrightarrow> java_node next_state other = java_node state other"
  assumes node_ok: "copies_bounded_at next_state node"
  shows "copies_bounded_ok next_state"
  unfolding copies_bounded_ok_def
proof
  fix other
  show "copies_bounded_at next_state other"
  proof (cases "other = node")
    case True
    then show ?thesis using node_ok by simp
  next
    case False
    have old: "copies_bounded_at state other" using bounded unfolding copies_bounded_ok_def by blast
    from others[OF False] show ?thesis
      by (intro copies_bounded_at_frame[OF old])
         (simp_all add: java_running_def java_pending_def java_target_def java_copies_def java_active_def java_memory_def)
  qed
qed

theorem copies_bounded_ok_call:
  assumes contract: "java_call state action \<noteq> state \<longrightarrow> caller_contract
                                                          initial_configuration
                                                          state
                                                          action"
  shows "copies_bounded_ok (java_call state action)"
proof (rule copies_bounded_ok_update[where node = "action_node action"])
  fix other
  assume "other \<noteq> action_node action"
  then show "java_node (java_call state action) other = java_node state other" by (rule java_call_other_node)
next
  have old: "copies_bounded_at state (action_node action)" using bounded unfolding copies_bounded_ok_def by blast
  show "copies_bounded_at (java_call state action) (action_node action)"
    using contract
  proof (cases rule: call_shape)
    case same
    then show ?thesis using old by simp
  next
    case plain
    from plain(4) show ?thesis unfolding plain_shape_def
    proof
      assume "java_call state action = state"
      then show ?thesis using old by simp
    next
      assume "java_running state (action_node action)
              \<and> (\<exists>persisted_state memory messages.
                   java_call state action = (java_set
                                                 state
                                                 (action_node action)
                                                 persisted_state
                                                 memory)\<lparr>java_messages := messages\<rparr>)"
      then obtain persisted_state memory messages where running: "java_running state (action_node action)"
        and eq: "java_call state action = (java_set
                                               state
                                               (action_node action)
                                               persisted_state
                                               memory)\<lparr>java_messages := messages\<rparr>"
        by blast
      have run_next: "java_running (java_call state action) (action_node action)"
        by (simp add: eq java_running_def java_set_def)
      show ?thesis
        by (rule copies_bounded_at_frame[OF old])
           (use running run_next plain(5,6) in \<open>simp_all add: eq\<close>)
    qed
  next
    case (decommission node)
    then show ?thesis by (simp add: copies_bounded_at_def java_pending_def java_running_def)
  next
    case (start node new_role paths read_state)
    have lb: "load_best_on_disk_state (java_copies state node) paths read_state"
      using start(3) unfolding restart_contract_def by blast
    have n: "action_node action = node" using start(1) by simp
    show ?thesis
      unfolding n copies_bounded_at_def start(5)
      using load_best_bounded[OF lb] by (simp add: memory_of_persisted_state_def)
  next
    case (prepare inner)
    have n: "action_node action = action_node inner" using prepare(1) by simp
    have running: "java_running state (action_node inner)" by (rule write_call_running[OF prepare(3,2,7)])
    have nonstep: "\<not> write_step inner" using prepare(3) by (cases inner) simp_all
    have notdecom: "\<And>other. inner \<noteq> Java_Decommission other" using prepare(3) by auto
    have role_call: "node_role (java_memory (java_call state inner) (action_node inner)) = node_role (java_memory state (action_node inner))"
      by (rule plain_call_role[OF nonstep prepare(2) notdecom])
    have bound: "store_bounded
                     (java_copies state (action_node inner))
                     (java_active state (action_node inner))
                     (on_disk_term (java_persisted_state (java_call state inner) (action_node inner)))
                     (on_disk_position (java_persisted_state (java_call state inner) (action_node inner)))"
    proof (cases "node_role (java_memory state (action_node inner)) = Coordinating_Only")
      case coord: True
      from prepare(8) obtain written where tgt: "java_call_target state inner = Some written" by blast
      from coord_write_target[OF coord prepare(3,2)] tgt
      obtain startup_term startup_position where
        startup: "startup_persisted (java_memory state (action_node inner)) = Some (startup_term, startup_position)"
        and written_eq: "written = replaced_on_disk_state startup_term startup_position"
        by auto
      have target: "java_persisted_state (java_call state inner) (action_node inner)
                    = replaced_on_disk_state startup_term startup_position"
        using java_call_target_persisted[OF prepare(3,2) tgt] written_eq by simp
      have "store_bounded
                (java_copies state (action_node inner))
                (java_active state (action_node inner))
                startup_term
                startup_position"
        using old running coord startup n unfolding copies_bounded_at_def by simp
      then show ?thesis using target by (simp add: replaced_on_disk_state_def)
    next
      case noncoord: False
      have derived_node: "derived_at state (action_node inner)" using derived unfolding derived_ok_def by blast
      have facts: "\<forall>path\<in>java_active state (action_node inner).
                     path_on_disk_state (java_copies state (action_node inner)) path = java_persisted_state state (action_node inner)"
        using derived_node running noncoord prepare(6) unfolding derived_at_def java_unwritten_def by simp
      have target: "ahead_ok
                        initial_configuration
                        (java_messages state)
                        (java_persisted_state state (action_node inner))
                        (java_persisted_state (java_call state inner) (action_node inner))"
        using write_target[OF prepare(3,4,5)] by blast
      note le = persisted_le_ahead_ok[OF target]
      show ?thesis
        unfolding store_bounded_def
      proof (intro ballI allI impI)
        fix path copy
        assume path: "path \<in> java_active state (action_node inner)" and copy: "java_copies
                                                                                   state
                                                                                   (action_node inner)
                                                                                   path
                                                                               =
                                                                                Some copy"
        have "path_on_disk_state (java_copies state (action_node inner)) path = java_persisted_state state (action_node inner)"
          using facts path by blast
        then have "copy = java_persisted_state state (action_node inner)" using copy by (simp add: path_on_disk_state_def)
        then show "on_disk_term copy \<le> on_disk_term (java_persisted_state (java_call state inner) (action_node inner))
                   \<and> on_disk_position copy \<le> on_disk_position (java_persisted_state (java_call state inner) (action_node inner))"
          using le unfolding persisted_le_def by simp
      qed
    qed
    show ?thesis
      unfolding n copies_bounded_at_def prepare(9)
      using bound old[unfolded copies_bounded_at_def] prepare(2,5) running n
      by (simp add: writer_paths_nonstart_any[OF prepare(2)])
  next
    case (prepare_start inner node new_role paths read_state)
    have n: "action_node action = node" using prepare_start(1,2) by simp
    have lb: "load_best_on_disk_state (java_copies state node) paths read_state"
      using prepare_start(6) unfolding restart_contract_def by blast
    show ?thesis
      unfolding n copies_bounded_at_def prepare_start(7)
      using java_to_starting_same[OF prepare_start(5), of inner paths] load_best_bounded[OF lb] prepare_start(2)
      by simp
  next
    case (more inner path)
    have n: "action_node action = action_node inner" using more(1) by simp
    let ?target = "java_persisted_state (java_complete state inner) (action_node inner)"
    have old_c1: "java_pending state (action_node inner) = Some inner \<longrightarrow>
                  (is_start inner = (\<not> java_running state (action_node inner)))"
      using old unfolding n copies_bounded_at_def by blast
    have old_c2: "store_bounded
                      (java_copies state (action_node inner))
                      (writer_paths state inner)
                      (on_disk_term ?target)
                      (on_disk_position ?target)"
      using old more(5,9) unfolding n copies_bounded_at_def by blast
    have old_c3: "java_running state (action_node inner) \<longrightarrow> node_role (java_memory state (action_node inner)) = Coordinating_Only \<longrightarrow>
                  (\<forall>startup_term startup_position.
                     startup_persisted (java_memory state (action_node inner)) = Some (startup_term, startup_position) \<longrightarrow>
                     store_bounded
                         (java_copies state (action_node inner))
                         (java_active state (action_node inner))
                         startup_term
                         startup_position)"
      using old unfolding n copies_bounded_at_def by blast
    have fields: "java_running (java_call state action) (action_node inner) = java_running state (action_node inner)"
      "java_pending (java_call state action) (action_node inner) = Some inner"
      "java_target (java_call state action) (action_node inner) = Some ?target"
      "java_copies (java_call state action) (action_node inner) = (java_copies state (action_node inner))(path \<mapsto> ?target)"
      "java_active (java_call state action) (action_node inner) = java_active state (action_node inner)"
      "java_running state (action_node inner) \<Longrightarrow> java_memory (java_call state action) (action_node inner) = java_memory state (action_node inner)"
      using more(4) by (simp_all add: more(10))
    have wp: "writer_paths (java_call state action) inner = writer_paths state inner"
      by (rule writer_paths_pending_same[OF more(5)]) (simp add: fields(5))
    have new_c2: "store_bounded
                      ((java_copies state (action_node inner))(path \<mapsto> ?target))
                      (writer_paths state inner)
                      (on_disk_term ?target)
                      (on_disk_position ?target)"
      by (rule store_bounded_update[OF old_c2]) simp_all
    have target_bound: "\<And>startup_term startup_position.
        java_running state (action_node inner) \<Longrightarrow> node_role (java_memory state (action_node inner)) = Coordinating_Only \<Longrightarrow>
        startup_persisted (java_memory state (action_node inner)) = Some (startup_term, startup_position) \<Longrightarrow>
        on_disk_term ?target \<le> startup_term \<and> on_disk_position ?target \<le> startup_position"
    proof -
      fix startup_term startup_position
      assume run: "java_running state (action_node inner)" "node_role (java_memory state (action_node inner)) = Coordinating_Only"
        "startup_persisted (java_memory state (action_node inner)) = Some (startup_term, startup_position)"
      have nonstart: "\<not> is_start inner" using old_c1 more(5) run(1) by auto
      have tc: "java_call_target state inner = Some ?target"
        by (rule writer_target_call[OF writer more(5) more(9) more(6) nonstart])
      show "on_disk_term ?target \<le> startup_term \<and> on_disk_position ?target \<le> startup_position"
        using target_startup_bound[OF run(2,3) more(2) nonstart tc] by simp
    qed
    show ?thesis
      unfolding n copies_bounded_at_def
    proof (intro conjI allI impI)
      fix pending_action
      assume "java_pending (java_call state action) (action_node inner) = Some pending_action"
      then have "pending_action = inner" using fields(2) by simp
      then show "is_start pending_action = (\<not> java_running (java_call state action) (action_node inner))"
        using old_c1 more(5) fields(1) by simp
    next
      fix pending_action target
      assume "java_pending (java_call state action) (action_node inner) = Some pending_action"
        "java_target (java_call state action) (action_node inner) = Some target"
      then have "pending_action = inner" "target = ?target" using fields(2,3) by simp_all
      then show "store_bounded
                     (java_copies (java_call state action) (action_node inner))
                     (writer_paths (java_call state action) pending_action)
                     (on_disk_term target)
                     (on_disk_position target)"
        using new_c2 wp fields(4) by simp
    next
      fix startup_term startup_position
      assume run: "java_running (java_call state action) (action_node inner)"
        and role: "node_role (java_memory (java_call state action) (action_node inner)) = Coordinating_Only"
        and su: "startup_persisted (java_memory (java_call state action) (action_node inner)) = Some (startup_term, startup_position)"
      have run': "java_running state (action_node inner)" using run fields(1) by simp
      have role': "node_role (java_memory state (action_node inner)) = Coordinating_Only" using role fields(6)[OF run'] by simp
      have su': "startup_persisted (java_memory state (action_node inner)) = Some (startup_term, startup_position)"
        using su fields(6)[OF run'] by simp
      have bound_old: "store_bounded
                           (java_copies state (action_node inner))
                           (java_active state (action_node inner))
                           startup_term
                           startup_position"
        using old_c3 run' role' su' by blast
      show "store_bounded
                (java_copies (java_call state action) (action_node inner))
                (java_active (java_call state action) (action_node inner))
                startup_term
                startup_position"
        unfolding fields(4,5)
        by (rule store_bounded_update[OF bound_old]) (use target_bound[OF run' role' su'] in simp_all)
    qed
  next
    case (last inner path)
    have n: "action_node action = action_node inner" using last(1) by simp
    have started_complete: "java_started (java_complete state inner) (action_node inner)"
      by (rule java_complete_write_started[OF last(2) last(4) last(4)])
    let ?target = "java_persisted_state (java_complete state inner) (action_node inner)"
    have old_c1: "java_pending state (action_node inner) = Some inner \<longrightarrow>
                  (is_start inner = (\<not> java_running state (action_node inner)))"
      using old unfolding n copies_bounded_at_def by blast
    have old_c3: "java_running state (action_node inner) \<longrightarrow> node_role (java_memory state (action_node inner)) = Coordinating_Only \<longrightarrow>
                  (\<forall>startup_term startup_position.
                     startup_persisted (java_memory state (action_node inner)) = Some (startup_term, startup_position) \<longrightarrow>
                     store_bounded
                         (java_copies state (action_node inner))
                         (java_active state (action_node inner))
                         startup_term
                         startup_position)"
      using old unfolding n copies_bounded_at_def by blast
    have fields: "java_running (java_call state action) (action_node inner) = java_running (java_complete state inner) (action_node inner)"
      "java_pending (java_call state action) (action_node inner) = None"
      "java_memory (java_call state action) (action_node inner) = java_memory (java_complete state inner) (action_node inner)"
      "java_copies (java_call state action) (action_node inner)
       = (java_copies (java_complete state inner) (action_node inner))(path \<mapsto> ?target)"
      "java_active (java_call state action) (action_node inner) = java_active (java_complete state inner) (action_node inner)"
      using started_complete by (simp_all add: last(10))
    show ?thesis
      unfolding n copies_bounded_at_def
    proof (intro conjI allI impI)
      fix pending_action
      assume "java_pending (java_call state action) (action_node inner) = Some pending_action"
      then show "is_start pending_action = (\<not> java_running (java_call state action) (action_node inner))" using fields(2) by simp
    next
      fix pending_action and target :: on_disk_state
      assume "java_pending (java_call state action) (action_node inner) = Some pending_action"
      then show "store_bounded
                     (java_copies (java_call state action) (action_node inner))
                     (writer_paths (java_call state action) pending_action)
                     (on_disk_term target)
                     (on_disk_position target)"
        using fields(2) by simp
    next
      fix startup_term startup_position
      assume run: "java_running (java_call state action) (action_node inner)"
        and role: "node_role (java_memory (java_call state action) (action_node inner)) = Coordinating_Only"
        and su: "startup_persisted (java_memory (java_call state action) (action_node inner)) = Some (startup_term, startup_position)"
      show "store_bounded
                (java_copies (java_call state action) (action_node inner))
                (java_active (java_call state action) (action_node inner))
                startup_term
                startup_position"
      proof (cases "is_start inner")
        case True
        then obtain node new_role paths read_state where inner_def:
          "inner = Java_GatewayMetaState_start node new_role paths read_state" by (cases inner) simp_all
        have "new_role \<noteq> Coordinating_Only" using last(2) inner_def by simp
        moreover have "node_role (java_memory (java_complete state inner) (action_node inner)) = new_role"
          using inner_def by (simp add: java_complete_start memory_of_persisted_state_def)
        ultimately show ?thesis using role fields(3) by simp
      next
        case nonstart: False
        have run_old: "java_running state (action_node inner)" using old_c1 last(5) nonstart by auto
        have nonstep: "\<not> write_step inner" using last(2) by (cases inner) simp_all
        have notdecom: "\<And>other. inner \<noteq> Java_Decommission other" using last(2) by auto
        have complete_eq: "java_complete state inner = java_call state inner" by (rule java_complete_nonstart[OF nonstart])
        have role_eq: "node_role (java_memory (java_call state inner) (action_node inner)) = node_role (java_memory state (action_node inner))"
          by (rule plain_call_role[OF nonstep nonstart notdecom])
        have su_old: "startup_persisted (java_memory state (action_node inner)) = Some (startup_term, startup_position)"
          using plain_call_startup[OF nonstep nonstart notdecom] su fields(3) complete_eq by auto
        have role_old: "node_role (java_memory state (action_node inner)) = Coordinating_Only"
          using role fields(3) complete_eq role_eq by simp
        have bound_old: "store_bounded
                             (java_copies state (action_node inner))
                             (java_active state (action_node inner))
                             startup_term
                             startup_position"
          using old_c3 run_old role_old su_old by blast
        have copies_eq: "java_copies (java_complete state inner) (action_node inner) = java_copies state (action_node inner)"
          using java_complete_node[OF last(2,3,4)] by blast
        have active_eq: "java_active (java_complete state inner) (action_node inner) = java_active state (action_node inner)"
          using java_complete_active[OF last(2)] writer_paths_nonstart_any[OF nonstart] by simp
        show ?thesis
          unfolding fields(4,5) copies_eq active_eq
          by (rule store_bounded_update[OF bound_old])
             (use target_startup_bound[OF role_old su_old last(2) nonstart
                    writer_target_call[OF writer last(5) last(9) last(6) nonstart]] in simp_all)
      qed
    qed
  next
    case (fails inner)
    have n: "action_node action = action_node inner" using fails(1) by simp
    show ?thesis
      unfolding n
      by (rule copies_bounded_at_frame[OF old[unfolded n]]) (use fails(2) in \<open>simp_all add: java_with_write_keep java_with_write_keep_target\<close>)
  qed
qed

text \<open>
  \<^bold>\<open>The guarantee of a node does not fall.\<close> The paths of a node that has started change only in the steps of a write, and its recorded paths only
  in the last step (and at the start of a node that has never started). A step that writes the target to one path replaces a copy with the target,
  and the guarantee of the recorded paths is below the target (the recorded paths meet the paths of the write, \<open>recorded_meets_ok\<close>, and a copy of the paths of a write is
  below its target, \<open>copies_bounded_ok\<close>), so the least term and the least position do not fall. The last step makes every path of the write hold the
  target, and the recorded paths are those, so the guarantee is the target, which is not below the old guarantee.
\<close>

text \<open>
  \<^bold>\<open>What a step of a write that is not the last guarantees (the facts that the simulation needs).\<close> The state that the recorded paths guarantee after such a step is ahead of
  the persisted state, and, for a node that is running as a coordinating-only node, its term and position do not exceed those of the state that the node started with: a copy on
  an active path is at most the startup state (\<open>copies_bounded_ok\<close>) and so is the target of the write (\<open>target_startup_bound\<close>), and a recorded path is active (\<open>recorded_meets_ok\<close>).
\<close>

lemma more_rise_bounds_holds:
  assumes wa: "write_action inner" "action_contract initial_configuration state inner"
  assumes pending: "java_pending state (action_node inner) = Some inner"
  assumes nf: "\<not> java_failed state (action_node inner)"
  shows "more_rise_bounds initial_configuration state inner path"
proof -
  let ?node = "action_node inner"
  have started: "java_started state ?node" by (rule java_pending_started) (simp add: pending)
  have target: "ahead_ok
                    initial_configuration
                    (java_messages state)
                    (java_persisted_state state ?node)
                    (java_persisted_state (java_complete state inner) ?node)"
    using write_target_complete[OF wa started] by blast
  note g = mid_guarantee[OF started target, of path]
  have starting_part: "java_starting state ?node \<longrightarrow> (on_disk_term (guarantee_state ((java_copies state ?node)(path \<mapsto> java_persisted_state (java_complete state inner) ?node))
                            (java_recorded state ?node)) \<le> current_term (java_memory state ?node)
                                                    \<and> on_disk_position (guarantee_state ((java_copies state ?node)(path \<mapsto> java_persisted_state (java_complete state inner) ?node))
                                                                      (java_recorded state ?node)) \<le> last_accepted_position (java_memory state ?node))"
  proof
    assume starting: "java_starting state ?node"
    obtain target where tgt: "java_target state ?node = Some target"
      and mem_term: "current_term (java_memory state ?node) = on_disk_term target"
      and mem_position: "last_accepted_position (java_memory state ?node) = on_disk_position target"
      using pending_shape starting unfolding pending_shape_ok_def pending_shape_at_def by blast
    have target_eq: "target = java_persisted_state (java_complete state inner) ?node"
      by (rule writer_target_persisted[OF writer pending tgt nf])
    have old_bounded: "store_bounded
                           (java_copies state ?node)
                           (writer_paths state inner)
                           (on_disk_term target)
                           (on_disk_position target)"
      using bounded pending tgt unfolding copies_bounded_ok_def copies_bounded_at_def by blast
    have new_bounded: "store_bounded
                           ((java_copies state ?node)(path \<mapsto> java_persisted_state (java_complete state inner) ?node))
                           (writer_paths state inner)
                           (on_disk_term target)
                           (on_disk_position target)"
      by (rule store_bounded_update[OF old_bounded]) (simp_all add: target_eq)
    have meet: "java_recorded state ?node = {}
                \<or> java_recorded state ?node \<inter> writer_paths state inner \<noteq> {}"
      using meets started pending unfolding recorded_meets_ok_def recorded_meets_at_def by blast
    have below: "pair_below (guarantee_of_paths ((java_copies state ?node)(path \<mapsto> java_persisted_state (java_complete state inner) ?node))
                                (java_recorded state ?node)) (on_disk_term target, on_disk_position target)"
      by (rule guarantee_below_bound[OF new_bounded meet])
    show "on_disk_term (guarantee_state ((java_copies state ?node)(path \<mapsto> java_persisted_state (java_complete state inner) ?node))
                            (java_recorded state ?node)) \<le> current_term (java_memory state ?node)
          \<and> on_disk_position (guarantee_state ((java_copies state ?node)(path \<mapsto> java_persisted_state (java_complete state inner) ?node))
                            (java_recorded state ?node)) \<le> last_accepted_position (java_memory state ?node)"
      using below g(3,4) mem_term mem_position unfolding pair_below_def guarantee_of_paths_def by auto
  qed
  show ?thesis
    unfolding more_rise_bounds_def
  proof (intro conjI impI)
    show "more_rise initial_configuration state inner path" by (rule more_rise_holds[OF wa started])
  next
    assume running: "java_running state ?node" and role: "node_role (java_memory state ?node) = Coordinating_Only"
    have nonstart: "\<not> is_start inner"
      using bounded pending running unfolding copies_bounded_ok_def copies_bounded_at_def by blast
    obtain stored where stored: "java_target state ?node = Some stored"
      using java_pending_target[OF pending] by blast
    have stored_eq: "stored = java_persisted_state (java_complete state inner) ?node"
      by (rule writer_target_persisted[OF writer pending stored nf])
    have tc: "java_call_target state inner = Some stored"
      by (rule writer_target_call[OF writer pending stored nf nonstart])
    from coord_write_target[OF role wa(1) nonstart] tc
    obtain startup_term startup_position where startup: "startup_persisted (java_memory state ?node) = Some (startup_term, startup_position)"
      by auto
    have old_bounded: "store_bounded
                           (java_copies state ?node)
                           (java_active state ?node)
                           startup_term
                           startup_position"
      using bounded running role startup unfolding copies_bounded_ok_def copies_bounded_at_def by blast
    have tb: "on_disk_term (java_persisted_state (java_complete state inner) ?node) \<le> startup_term
              \<and> on_disk_position (java_persisted_state (java_complete state inner) ?node) \<le> startup_position"
      using target_startup_bound[OF role startup wa(1) nonstart tc] stored_eq by simp
    have new_bounded: "store_bounded
                           ((java_copies state ?node)(path \<mapsto> java_persisted_state (java_complete state inner) ?node))
                           (java_active state ?node)
                           startup_term
                           startup_position"
      by (rule store_bounded_update[OF old_bounded]) (use tb in simp_all)
    have meet: "java_recorded state ?node = {}
                \<or> java_recorded state ?node \<inter> java_active state ?node \<noteq> {}"
      using meets started unfolding recorded_meets_ok_def recorded_meets_at_def by blast
    have below: "pair_below (guarantee_of_paths ((java_copies state ?node)(path \<mapsto> java_persisted_state (java_complete state inner) ?node))
                                (java_recorded state ?node)) (startup_term, startup_position)"
      by (rule guarantee_below_bound[OF new_bounded meet])
    show "\<exists>startup_term startup_position. startup_persisted (java_memory state ?node) = Some (startup_term, startup_position)
                                          \<and> on_disk_term (guarantee_state ((java_copies state ?node)(path \<mapsto> java_persisted_state (java_complete state inner) ?node))
                                                              (java_recorded state ?node)) \<le> startup_term
                                          \<and> on_disk_position (guarantee_state ((java_copies state ?node)(path \<mapsto> java_persisted_state (java_complete state inner) ?node))
                                                              (java_recorded state ?node)) \<le> startup_position"
      using startup below g(3,4) unfolding pair_below_def guarantee_of_paths_def by auto
  next
    assume "java_starting state ?node"
    then show "on_disk_term (guarantee_state ((java_copies state ?node)(path \<mapsto> java_persisted_state (java_complete state inner) ?node))
                            (java_recorded state ?node)) \<le> current_term (java_memory state ?node)" using starting_part by blast
  next
    assume "java_starting state ?node"
    then show "on_disk_position (guarantee_state ((java_copies state ?node)(path \<mapsto> java_persisted_state (java_complete state inner) ?node))
                            (java_recorded state ?node)) \<le> last_accepted_position (java_memory state ?node)" using starting_part by blast
  qed
qed

lemma node_guarantee_same:
  assumes "java_copies next_state node = java_copies state node" "java_recorded next_state node = java_recorded state node"
  shows "node_guarantee next_state node = node_guarantee state node"
  using assms by (simp add: node_guarantee_def)

theorem node_guarantee_mono_call:
  assumes contract: "java_call state action \<noteq> state \<longrightarrow> caller_contract
                                                          initial_configuration
                                                          state
                                                          action"
  shows "java_started state node \<longrightarrow> java_started (java_call state action) node \<longrightarrow>
         pair_below (node_guarantee state node) (node_guarantee (java_call state action) node)"
proof (cases "node = action_node action")
  case other: False
  have "java_node (java_call state action) node = java_node state node" by (rule java_call_other_node) (use other in simp)
  then have "node_guarantee (java_call state action) node = node_guarantee state node"
    by (intro node_guarantee_same) (simp_all add: java_copies_def java_recorded_def)
  then show ?thesis by (simp add: pair_below_refl)
next
  case True
  show ?thesis
    using contract
  proof (cases rule: call_shape)
    case same
    then show ?thesis by (simp add: pair_below_refl)
  next
    case plain
    from plain(4) show ?thesis unfolding plain_shape_def
    proof
      assume "java_call state action = state"
      then show ?thesis by (simp add: pair_below_refl)
    next
      assume "java_running state (action_node action)
              \<and> (\<exists>persisted_state memory messages.
                   java_call state action = (java_set
                                                 state
                                                 (action_node action)
                                                 persisted_state
                                                 memory)\<lparr>java_messages := messages\<rparr>)"
      then obtain persisted_state memory messages where
        eq: "java_call state action = (java_set state (action_node action) persisted_state memory)\<lparr>java_messages := messages\<rparr>" by blast
      have "node_guarantee (java_call state action) node = node_guarantee state node"
        using True by (intro node_guarantee_same) (simp_all add: eq)
      then show ?thesis by (simp add: pair_below_refl)
    qed
  next
    case (decommission other)
    then show ?thesis using True by (simp add: java_started_def)
  next
    case (start other new_role paths read_state)
    have n: "node = other" using True start(1) by simp
    show ?thesis
    proof (cases "java_started state node")
      case started: True
      then have coord: "new_role = Coordinating_Only" using start(4) n by simp
      have "node_guarantee (java_call state action) node = node_guarantee state node"
        using n coord by (intro node_guarantee_same) (simp_all add: start(5))
      then show ?thesis by (simp add: pair_below_refl)
    next
      case False
      then show ?thesis by simp
    qed
  next
    case (prepare inner)
    have n: "node = action_node inner" using True prepare(1) by simp
    have "node_guarantee (java_call state action) node = node_guarantee state node"
      unfolding n by (intro node_guarantee_same) (simp_all add: prepare(9))
    then show ?thesis by (simp add: pair_below_refl)
  next
    case (prepare_start inner other new_role paths read_state)
    have n: "node = other" using True prepare_start(1,2) by simp
    have "node_guarantee (java_call state action) node = node_guarantee state node"
      using n by (intro node_guarantee_same) (simp_all add: prepare_start(7))
    then show ?thesis by (simp add: pair_below_refl)
  next
    case (fails inner)
    have n: "node = action_node inner" using True fails(1) by simp
    have "node_guarantee (java_call state action) node = node_guarantee state node"
      unfolding n by (intro node_guarantee_same) (simp_all add: fails(2))
    then show ?thesis by (simp add: pair_below_refl)
  next
    case (more inner path)
    have n: "node = action_node inner" using True more(1) by simp
    let ?target = "java_persisted_state (java_complete state inner) (action_node inner)"
    have old_c2: "store_bounded
                      (java_copies state (action_node inner))
                      (writer_paths state inner)
                      (on_disk_term ?target)
                      (on_disk_position ?target)"
      using bounded more(5,9) unfolding copies_bounded_ok_def copies_bounded_at_def by blast
    have old_meet: "java_recorded state (action_node inner) = {}
                    \<or> java_recorded state (action_node inner) \<inter> writer_paths state inner \<noteq> {}"
      using meets more(4,5) unfolding recorded_meets_ok_def recorded_meets_at_def by blast
    have below: "pair_below (node_guarantee state (action_node inner)) (on_disk_term ?target, on_disk_position ?target)"
      unfolding node_guarantee_def by (rule guarantee_below_bound[OF old_c2 old_meet])
    have copies_eq: "java_copies (java_call state action) (action_node inner)
                     = (java_copies state (action_node inner))(path \<mapsto> ?target)"
      using more(4) by (simp add: more(10))
    have recorded_eq: "java_recorded (java_call state action) (action_node inner) = java_recorded state (action_node inner)"
      using more(4) by (simp add: more(10))
    have "pair_below (node_guarantee state (action_node inner)) (node_guarantee (java_call state action) (action_node inner))"
      unfolding node_guarantee_def copies_eq recorded_eq
      by (rule guarantee_update_mono) (use below in \<open>simp add: node_guarantee_def\<close>)
    then show ?thesis using n by simp
  next
    case (last inner path)
    have n: "node = action_node inner" using True last(1) by simp
    let ?target = "java_persisted_state (java_complete state inner) (action_node inner)"
    have old_c2: "store_bounded
                      (java_copies state (action_node inner))
                      (writer_paths state inner)
                      (on_disk_term ?target)
                      (on_disk_position ?target)"
      using bounded last(5,9) unfolding copies_bounded_ok_def copies_bounded_at_def by blast
    have old_meet: "java_recorded state (action_node inner) = {}
                    \<or> java_recorded state (action_node inner) \<inter> writer_paths state inner \<noteq> {}"
      using meets last(4,5) unfolding recorded_meets_ok_def recorded_meets_at_def by blast
    have below: "pair_below (node_guarantee state (action_node inner)) (on_disk_term ?target, on_disk_position ?target)"
      unfolding node_guarantee_def by (rule guarantee_below_bound[OF old_c2 old_meet])
    have started_complete: "java_started (java_complete state inner) (action_node inner)"
      by (rule java_complete_write_started[OF last(2) last(4) last(4)])
    have complete_facts: "java_active (java_complete state inner) (action_node inner) \<noteq> {}
                          \<and> java_copies (java_complete state inner) (action_node inner) = java_copies state (action_node inner)"
      using java_complete_node[OF last(2,3,4)] .
    have active_eq: "java_active (java_complete state inner) (action_node inner) = writer_paths state inner"
      by (rule java_complete_active[OF last(2)])
    have progress_facts: "\<And>other_path. other_path \<in> writer_paths state inner \<Longrightarrow>
                            other_path \<notin> java_remaining state (action_node inner) \<Longrightarrow>
                            java_copies state (action_node inner) other_path = Some ?target"
      using progress last(5,9) unfolding writer_progress_ok_def writer_progress_at_def by blast
    have recorded_eq: "java_recorded (java_call state action) (action_node inner) = writer_paths state inner"
      using started_complete by (simp add: last(10))
    have copies_eq: "java_copies (java_call state action) (action_node inner)
                     = (java_copies state (action_node inner))(path \<mapsto> ?target)"
      using started_complete complete_facts by (simp add: last(10))
    have same: "\<And>other_path. other_path \<in> writer_paths state inner \<Longrightarrow>
                  path_on_disk_state ((java_copies state (action_node inner))(path \<mapsto> ?target)) other_path = ?target"
    proof -
      fix other_path
      assume in_paths: "other_path \<in> writer_paths state inner"
      show "path_on_disk_state ((java_copies state (action_node inner))(path \<mapsto> ?target)) other_path = ?target"
      proof (cases "other_path = path")
        case True
        then show ?thesis by (simp add: path_on_disk_state_def)
      next
        case False
        then have "other_path \<notin> java_remaining state (action_node inner)" using last(8) by simp
        from progress_facts[OF in_paths this] False
        show ?thesis by (simp add: path_on_disk_state_def)
      qed
    qed
    have nonempty: "writer_paths state inner \<noteq> {}" using complete_facts active_eq by simp
    have "node_guarantee (java_call state action) (action_node inner) = (on_disk_term ?target, on_disk_position ?target)"
      unfolding node_guarantee_def recorded_eq copies_eq by (rule guarantee_of_paths_const[OF nonempty same])
    then show ?thesis using below n by (simp add: pair_below_def)
  qed
qed

end

end
