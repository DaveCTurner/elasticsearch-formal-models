theory Copies
  imports Link "../Client/Values"
begin

section \<open>Every path holds a legitimate copy\<close>

text \<open>
  \<open>copies_ok\<close> (see \<open>Model\<close>) says that every copy on a path of a node is strictly earlier than the disk that the
  node persisted, or ahead of it in a way that a write of the node could have left. This theory shows that it is
  preserved by every call that respects the caller contract, given the link to the abstract state, and that the values
  of the nodes are published. A call changes the disk that a node persists only by a legitimate step
  (\<open>disk_step\<close>), and then every copy that was legitimate is still legitimate (\<open>ahead_trans\<close>). The copies that a call
  writes to the paths are the new disk, or for the steps of a write the disk that the write is making, which is a
  legitimate step from the persisted disk.
\<close>

lemma ahead_base_mono:
  assumes "ahead_base initial_configuration messages persisted base" "messages \<subseteq> more_messages"
  shows "ahead_base initial_configuration more_messages persisted base"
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
  assumes "ahead_any initial_configuration messages persisted copy" "messages \<subseteq> more_messages"
  shows "ahead_any initial_configuration more_messages persisted copy"
  using assms unfolding ahead_any_def by (blast intro: ahead_base_mono)

lemma ahead_ok_mono:
  assumes "ahead_ok initial_configuration messages persisted copy" "messages \<subseteq> more_messages"
  shows "ahead_ok initial_configuration more_messages persisted copy"
  using assms unfolding ahead_ok_def by (blast intro: ahead_base_mono)

lemma disk_step_mono:
  assumes "disk_step initial_configuration messages persisted next_disk" "messages \<subseteq> more_messages"
  shows "disk_step initial_configuration more_messages persisted next_disk"
  using assms unfolding disk_step_def by (blast intro: ahead_ok_mono)

lemma ahead_ok_ahead_any:
  assumes "ahead_ok initial_configuration messages persisted copy"
  shows "ahead_any initial_configuration messages persisted copy"
  using assms unfolding ahead_ok_def ahead_any_def by blast

lemma disk_wf_term_up:
  assumes "disk_wf disk" "disk_term disk \<le> new_term"
  shows "disk_wf (disk\<lparr>disk_term := new_term\<rparr>)"
  using assms unfolding disk_wf_def by (auto intro: order_trans)

lemma ahead_base_term:
  assumes "ahead_base initial_configuration messages persisted base"
  shows "disk_term base = disk_term persisted"
  using assms by (cases rule: ahead_base_cases) simp_all

lemma disk_wf_ahead_base:
  assumes "disk_wf persisted" "ahead_base initial_configuration messages persisted base"
  shows "disk_wf base"
  using assms(2)
proof (cases rule: ahead_base_cases)
  case same
  then show ?thesis using assms(1) by simp
next
  case (publish sender destination request payload)
  then show ?thesis unfolding disk_wf_def by simp
next
  case (commit leader destination commit_position)
  then show ?thesis using assms(1) unfolding disk_wf_def by simp
next
  case bootstrap
  then show ?thesis using assms(1) unfolding disk_wf_def by simp
next
  case (stale_write other_position other_value)
  then show ?thesis unfolding disk_wf_def by simp
qed

lemma disk_wf_disk_step:
  assumes "disk_wf persisted" "disk_step initial_configuration messages persisted next_disk"
  shows "disk_wf next_disk"
proof -
  from assms(2) show ?thesis unfolding disk_step_def
  proof
    assume "ahead_ok initial_configuration messages persisted next_disk"
    then obtain base later where hb: "ahead_base initial_configuration messages persisted base"
      and le: "disk_term persisted \<le> later" and next_eq: "next_disk = base\<lparr>disk_term := later\<rparr>"
      unfolding ahead_ok_def by blast
    have "disk_wf base" using assms(1) hb by (rule disk_wf_ahead_base)
    moreover have "disk_term base = disk_term persisted" using hb by (rule ahead_base_term)
    ultimately show ?thesis using le next_eq unfolding disk_wf_def by simp
  next
    assume "stale_step persisted next_disk"
    then show ?thesis unfolding stale_step_def disk_wf_def by simp
  qed
qed

lemma started_alive: "java_started state node \<Longrightarrow> \<not> java_decommissioned state node"
  by (cases "java_node state node") (simp_all add: java_started_def java_decommissioned_def)

lemma disk_of_queue[simp]: "disk_of (queue_term memory) = disk_of memory" "disk_of (queue_state memory) = disk_of memory"
  by (simp_all add: queue_term_def queue_state_def disk_of_def)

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

lemma copies_ok_with_disk_same:
  "copies_ok initial_configuration (java_with_disk state node (java_disk state node)) = copies_ok initial_configuration state"
  by (simp add: java_with_disk_idem)

lemma copies_ok_with_recorded[simp]:
  "copies_ok initial_configuration (java_with_recorded state node recorded) = copies_ok initial_configuration state"
  unfolding copies_ok_def by simp

lemma ahead_ok_published_position:
  assumes "ahead_ok initial_configuration messages persisted next_disk"
  assumes "published_position messages (disk_position persisted)"
  shows "published_position messages (disk_position next_disk)"
proof -
  from assms(1) obtain base later where hb: "ahead_base
                                                 initial_configuration
                                                 messages
                                                 persisted
                                                 base"
    and next_eq: "next_disk = base\<lparr>disk_term := later\<rparr>"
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
      \<or> on_disk_state_order copy < on_disk_state_order (java_disk state node)
      \<or> ahead_any initial_configuration (java_messages state) (java_disk state node) copy"
  shows "copies_ok initial_configuration (java_with_copies state node new_store)"
proof -
  from ok have nodes: "\<And>n. java_started state n \<Longrightarrow> disk_wf (java_disk state n)
                                                  \<and> (\<forall>startup_term startup_position.
                                                        startup_persisted (java_memory state n) = Some (startup_term, startup_position) \<longrightarrow>
                                                        published_position (java_messages state) startup_position)"
    and old: "\<And>n p c. java_copies state n p = Some c \<Longrightarrow>
      on_disk_state_order c < on_disk_state_order (java_disk state n)
      \<or> ahead_any initial_configuration (java_messages state) (java_disk state n) c"
    unfolding copies_ok_def by blast+
  show ?thesis unfolding copies_ok_def
  proof (rule conjI)
    show "\<forall>n. java_started (java_with_copies state node new_store) n \<longrightarrow>
            disk_wf (java_disk (java_with_copies state node new_store) n)
            \<and> (\<forall>startup_term startup_position.
                  startup_persisted (java_memory (java_with_copies state node new_store) n)
                  = Some (startup_term, startup_position) \<longrightarrow>
                  published_position (java_messages (java_with_copies state node new_store)) startup_position)"
      using nodes by simp
  next
    show "\<forall>n p c. java_copies (java_with_copies state node new_store) n p = Some c \<longrightarrow>
            on_disk_state_order c < on_disk_state_order (java_disk (java_with_copies
                                                                        state
                                                                        node
                                                                        new_store) n)
            \<or> ahead_any
                  initial_configuration
                  (java_messages (java_with_copies state node new_store))
                  (java_disk (java_with_copies state node new_store) n)
                  c"
    proof (intro allI impI)
      fix n p c
      assume copy: "java_copies (java_with_copies state node new_store) n p = Some c"
      show "on_disk_state_order c < on_disk_state_order (java_disk (java_with_copies
                                                                        state
                                                                        node
                                                                        new_store) n)
            \<or> ahead_any
                  initial_configuration
                  (java_messages (java_with_copies state node new_store))
                  (java_disk (java_with_copies state node new_store) n)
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

lemma copies_ok_patch_persisted:
  assumes ok: "copies_ok initial_configuration state" and started: "java_started state node"
  shows "copies_ok initial_configuration
           (java_with_copies
                state
                node
                ((java_copies state node)(path := Some (java_disk state node))))"
proof (rule copies_ok_set_copies[OF ok started])
  fix other_path copy
  assume "((java_copies state node)(path := Some (java_disk state node))) other_path = Some copy"
  then show "java_copies state node other_path = Some copy
             \<or> on_disk_state_order copy < on_disk_state_order (java_disk state node)
             \<or> ahead_any initial_configuration (java_messages state) (java_disk state node) copy"
    by (cases "other_path = path") (auto intro: ahead_any_same[where later = "disk_term (java_disk state node)"])
qed

lemma copies_ok_write_one:
  assumes ok: "copies_ok initial_configuration state" and started: "java_started state node"
  assumes target: "ahead_ok
                       initial_configuration
                       (java_messages state)
                       (java_disk state node)
                       target"
  shows "copies_ok initial_configuration
           (java_with_copies state node ((java_copies state node)(path := Some target)))"
proof (rule copies_ok_set_copies[OF ok started])
  fix other_path copy
  assume "((java_copies state node)(path := Some target)) other_path = Some copy"
  then show "java_copies state node other_path = Some copy
             \<or> on_disk_state_order copy < on_disk_state_order (java_disk state node)
             \<or> ahead_any initial_configuration (java_messages state) (java_disk state node) copy"
    using target ahead_ok_ahead_any by (cases "other_path = path") auto
qed

lemma unstarted_copies: "\<not> java_started state node \<Longrightarrow> java_copies state node path = None"
  by (cases "java_node state node") (simp_all add: java_copies_def java_started_def)

text \<open>
  The paths of a node hold finitely many different copies in every reachable state (\<open>copies_finite\<close>, see
  \<open>Data_Paths\<close>), because every call that changes them is one of the steps of \<open>Node_State\<close>. This holds of every
  call, whether or not it respects the caller contract.
\<close>

lemma copies_finite_with_disk[simp]:
  "copies_finite (java_with_disk state node disk) = copies_finite state"
  by (simp add: copies_finite_def)

lemma copies_finite_initial: "copies_finite java_initial"
  by (simp add: copies_finite_def java_initial_def java_copies_def)

lemma copies_finite_put:
  "copies_finite state \<Longrightarrow> copies_finite (java_put state node condition memory new_messages)"
  by (simp add: java_put_def copies_finite_set copies_finite_messages)

lemma copies_finite_persist:
  "copies_finite state \<Longrightarrow> copies_finite (java_persist state node condition memory disk)"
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
    then obtain start_node new_role paths disk where "inner = Java_GatewayMetaState_start
                                                                  start_node
                                                                  new_role
                                                                  paths
                                                                  disk"
      by (cases inner) simp_all
    then show ?thesis
      using Java_Writer_completeCommit.prems copies_finite_start by (simp add: java_complete_start)
  qed
  have returned: "\<And>node target. copies_finite
      (java_with_copies
           (java_with_write
                (java_with_disk (java_complete state inner) node target)
                node
                None
                {}
                False)
           node
           ((java_copies (java_complete state inner) node)(path := Some target)))"
    by (rule copies_finite_update_path[OF copies_finite_with_write[OF iffD2[OF copies_finite_with_disk inner]] inner])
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
  and active paths, and the disks that they persisted. It does not mention the messages or the abstract state. The steps
  that change them are the steps of a write, a start, and the decommission of a node. Every other call is made of
  \<open>java_put\<close> and \<open>java_persist\<close>, which replace the in-memory state of a running node and what it persisted, and change
  nothing else of the node (\<open>plain_shape\<close>). Such a call keeps \<open>recorded_ok\<close> if it does not change the disk that the node
  persisted, which the caller contract says of a call that writes (a call that changes the disk is made in the steps of
  a write), and which is true of the other calls because they do not change what \<open>disk_of\<close> says.
\<close>

lemma recorded_ok_with_write[simp]:
  "recorded_ok (java_with_write state node pending remaining failed) = recorded_ok state"
  unfolding recorded_ok_def by simp

lemma java_node_fields:
  assumes "java_node first node = java_node second node"
  shows "java_active first node = java_active second node"
    "java_copies first node = java_copies second node"
    "java_recorded first node = java_recorded second node"
    "java_disk first node = java_disk second node"
    "java_started first node = java_started second node"
  using assms by (simp_all add: java_active_def java_copies_def java_recorded_def java_disk_def java_started_def)

lemma recorded_ok_initial: "recorded_ok java_initial"
  by (simp add: recorded_ok_def java_initial_def java_started_def)

definition plain_shape :: "java_state \<Rightarrow> java_state \<Rightarrow> node \<Rightarrow> bool" where
  "plain_shape state next_state node \<longleftrightarrow>
    next_state = state
    \<or> (java_running state node
       \<and> (\<exists>disk memory messages. next_state = (java_set state node disk memory)\<lparr>java_messages := messages\<rparr>))"

lemma plain_shape_put: "plain_shape state (java_put state node cond memory messages) node"
proof (cases "java_running state node \<and> cond")
  case True
  then have "java_put state node cond memory messages
             = (java_set
                    state
                    node
                    (if node_role memory = Master_Eligible then disk_of memory else java_disk state node)
                    memory)
                 \<lparr>java_messages := java_messages state \<union> messages\<rparr>"
    by (simp add: java_put_def)
  then show ?thesis unfolding plain_shape_def using True by blast
next
  case False
  then have "java_put state node cond memory messages = state" by (auto simp: java_put_def)
  then show ?thesis unfolding plain_shape_def by simp
qed

lemma plain_shape_persist: "plain_shape state (java_persist state node cond memory disk) node"
proof (cases "java_running state node \<and> cond")
  case True
  then have "java_persist state node cond memory disk = (java_set state node disk memory)\<lparr>java_messages := java_messages state\<rparr>"
    by (simp add: java_persist_def)
  then show ?thesis unfolding plain_shape_def using True by blast
next
  case False
  then have "java_persist state node cond memory disk = state" by (auto simp: java_persist_def)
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
  assumes disk: "java_disk next_state node = java_disk state node"
  shows "recorded_ok next_state"
proof -
  from shape show ?thesis
  proof (unfold plain_shape_def, elim disjE conjE exE)
    assume "next_state = state"
    then show ?thesis using ok by simp
  next
    fix new_disk new_memory new_messages
    assume running: "java_running state node"
      and next_eq: "next_state = (java_set state node new_disk new_memory)\<lparr>java_messages := new_messages\<rparr>"
    have node_disk: "java_disk next_state node = java_disk state node" by (rule disk)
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
                 \<and> java_disk next_state other = java_disk state other"
        using next_eq node_disk by (cases "other = node") simp_all
    qed
  qed
qed

text \<open>
  A start that writes nothing: a node that is coordinating-only, or that has never started. A node that has never started has
  nothing on any path and records nothing, and the start leaves it so, or records the paths that it is given, which hold
  nothing, with the persisted disk that it has, which is the empty disk.
\<close>

lemma recorded_ok_start:
  assumes ok: "recorded_ok state"
  assumes paths: "paths \<noteq> {}"
  assumes unstarted_read: "\<not> java_started state node \<Longrightarrow> disk = no_on_disk_state"
  assumes role: "new_role = Coordinating_Only \<or> \<not> java_started state node"
  shows "recorded_ok (java_start
                          state
                          node
                          (if new_role = Coordinating_Only then java_disk state node else disk)
                          memory
                          paths
                          (if new_role = Coordinating_Only then java_recorded state node else paths))"
proof (rule recorded_ok_def[THEN iffD2], intro allI impI)
  fix other
  assume started: "java_started (java_start
                                     state
                                     node
                                     (if new_role = Coordinating_Only then java_disk state node else disk)
                                     memory
                                     paths
                                     (if new_role = Coordinating_Only then java_recorded state node else paths)) other"
  show "java_active (java_start
                         state
                         node
                         (if new_role = Coordinating_Only then java_disk state node else disk)
                         memory
                         paths
                         (if new_role = Coordinating_Only then java_recorded state node else paths)) other \<noteq> {}
        \<and> recorded_holds
              (java_copies (java_start
                                state
                                node
                                (if new_role = Coordinating_Only then java_disk state node else disk)
                                memory
                                paths
                                (if new_role = Coordinating_Only then java_recorded state node else paths)) other)
              (java_recorded (java_start
                                  state
                                  node
                                  (if new_role = Coordinating_Only then java_disk state node else disk)
                                  memory
                                  paths
                                  (if new_role = Coordinating_Only then java_recorded state node else paths)) other)
              (java_disk (java_start
                              state
                              node
                              (if new_role = Coordinating_Only then java_disk state node else disk)
                              memory
                              paths
                              (if new_role = Coordinating_Only then java_recorded state node else paths)) other)
        \<and> \<not> on_disk_state_order (java_disk (java_start
                                                state
                                                node
                                                (if new_role = Coordinating_Only then java_disk state node else disk)
                                                memory
                                                paths
                                                (if new_role = Coordinating_Only then java_recorded state node else paths)) other)
             < on_disk_state_order no_on_disk_state
        \<and> (\<forall>path copy. java_copies
                           (java_start
                                state
                                node
                                (if new_role = Coordinating_Only then java_disk state node else disk)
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
        unfolding recorded_ok_def using True coordinating paths by simp
    next
      case unstarted: False
      then have copies: "java_copies state node = (\<lambda>_. None)"
        by (cases "java_node state node") (simp_all add: java_copies_def java_started_def)
      have recorded_none: "java_recorded state node = {}"
        using unstarted by (cases "java_node state node") (simp_all add: java_recorded_def java_started_def)
      have disk_none: "java_disk state node = no_on_disk_state"
        using unstarted
        by (cases "java_node state node") (simp_all add: java_disk_def java_started_def unstarted_disk_eq)
      have read_empty: "disk = no_on_disk_state" by (rule unstarted_read[OF unstarted])
      show ?thesis
        using True paths copies recorded_none disk_none read_empty
        by (cases "new_role = Coordinating_Only") (simp_all add: recorded_holds_def)
    qed
  qed
qed

lemma recorded_ok_to_starting:
  assumes ok: "recorded_ok state" and started: "java_started state node"
  shows "recorded_ok (java_to_starting state node action remaining)"
proof (rule recorded_ok_same[OF ok])
  fix other
  assume "java_started (java_to_starting state node action remaining) other"
  then show "java_started state other"
    using started by (cases "other = node") simp_all
next
  fix other
  assume "java_started (java_to_starting state node action remaining) other"
  then show "java_active (java_to_starting state node action remaining) other = java_active state other
             \<and> java_copies (java_to_starting state node action remaining) other = java_copies state other
             \<and> java_recorded (java_to_starting state node action remaining) other = java_recorded state other
             \<and> java_disk (java_to_starting state node action remaining) other = java_disk state other"
    using java_to_starting_same[OF started, of action remaining] by (cases "other = node") simp_all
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
             \<and> java_disk (state\<lparr>java_node := (java_node state)(node := Decommissioned)\<rparr>) other = java_disk state other"
    by (simp add: java_active_def java_copies_def java_recorded_def java_disk_def)
qed

text \<open>
  \<^bold>\<open>The paths that a node has not written.\<close> \<open>java_unwritten state node\<close> is the set of active paths that still hold the
  persisted disk exactly: all the active paths while no write is pending, and the paths that the pending write has still to reach
  (\<open>java_remaining\<close>) while one is. \<open>derived_at state node\<close> is the invariant for a node that is running with a role that is
  not coordinating-only: its recorded paths are its active paths (a start that writes records the paths that it is given, which
  it makes active, and the last step of every write records the active paths), some active path has not been written, and
  every such path holds exactly the persisted disk (or nothing, if the persisted disk is the empty disk). The paths that have
  been written hold the target of the write (\<open>writer_progress_ok\<close>), which is not below the persisted disk (\<open>recorded_ok\<close>).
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
       \<and> (\<forall>path\<in>java_unwritten state node. path_disk (java_copies state node) path = java_disk state node))"

definition derived_ok :: "java_state \<Rightarrow> bool" where
  "derived_ok state \<longleftrightarrow> (\<forall>node. derived_at state node)"

lemma derived_ok_initial: "derived_ok java_initial"
  by (simp add: derived_ok_def derived_at_def java_running_def java_initial_def)

lemma derived_at_cong:
  assumes "java_node first node = java_node second node"
  shows "derived_at first node = derived_at second node"
  by (simp add: derived_at_def java_unwritten_def java_running_def java_memory_def java_recorded_def java_active_def
        java_pending_def java_remaining_def java_copies_def java_disk_def assms)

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
  A call that does not change the paths, the active paths, the recorded paths, the write or the persisted disk of a node,
  and not its role, keeps the invariant. The calls of a node that do not write are of this kind (\<open>plain_shape\<close>).
\<close>

lemma derived_ok_plain:
  assumes ok: "derived_ok state"
  assumes shape: "plain_shape state next_state node"
  assumes disk: "java_disk next_state node = java_disk state node"
  assumes role: "node_role (java_memory next_state node) = node_role (java_memory state node)"
  shows "derived_ok next_state"
  using shape
proof (unfold plain_shape_def, elim disjE conjE exE)
  assume "next_state = state"
  then show ?thesis using ok by simp
next
  fix new_disk new_memory new_messages
  assume running: "java_running state node"
    and next_eq: "next_state = (java_set state node new_disk new_memory)\<lparr>java_messages := new_messages\<rparr>"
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
                             path_disk (java_copies state node) path = java_disk state node)"
        using old running unfolding derived_at_def by blast
      have unwritten: "java_unwritten next_state node = java_unwritten state node"
        by (simp add: next_eq java_unwritten_def)
      have fields: "java_recorded next_state node = java_recorded state node"
        "java_active next_state node = java_active state node"
        "java_copies next_state node = java_copies state node"
        by (simp_all add: next_eq)
      show ?thesis
        using facts role disk next_running False unfolding derived_at_def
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
  persists the empty disk.
\<close>

lemma derived_ok_java_start:
  assumes ok: "derived_ok state"
  assumes role: "node_role memory \<noteq> Coordinating_Only \<Longrightarrow>
                   recorded = paths
                   \<and> paths \<noteq> {}
                   \<and> \<not> java_started state node
                   \<and> disk = no_on_disk_state"
  shows "derived_ok (java_start state node disk memory paths recorded)"
proof (rule derived_ok_update[OF ok, of node])
  fix other
  assume "other \<noteq> node"
  then show "java_node (java_start state node disk memory paths recorded) other = java_node state other" by simp
next
  show "derived_at (java_start state node disk memory paths recorded) node"
  proof (cases "node_role memory = Coordinating_Only")
    case True
    then show ?thesis by (simp add: derived_at_def)
  next
    case False
    from role[OF False] have facts: "recorded = paths" "paths \<noteq> {}" "\<not> java_started state node" "disk = no_on_disk_state"
      by simp_all
    have copies: "java_copies state node = (\<lambda>_. None)"
      using facts(3) by (cases "java_node state node") (simp_all add: java_copies_def java_started_def)
    show ?thesis
      using facts copies False
      by (simp add: derived_at_def java_unwritten_def path_disk_def)
  qed
qed

text \<open>
  The first step of a write that is not a start: the paths of the write are the active paths, and a node that has no write
  pending holds the persisted disk on all of them.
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

lemma derived_ok_to_starting:
  assumes ok: "derived_ok state" and started: "java_started state node"
  shows "derived_ok (java_to_starting state node action remaining)"
proof (rule derived_ok_update[OF ok, of node])
  fix other
  assume "other \<noteq> node"
  then show "java_node (java_to_starting state node action remaining) other = java_node state other"
    by (simp add: java_node_to_starting)
next
  show "derived_at (java_to_starting state node action remaining) node"
    using java_to_starting_same[OF started, of action remaining] by (simp add: derived_at_def java_running_def)
qed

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
      "\<forall>other\<in>java_remaining state node. path_disk (java_copies state node) other = java_disk state node"
      using old pending unfolding derived_at_def java_unwritten_def by simp_all
    have rest: "java_remaining state node - {path} \<noteq> {}" using path more by blast
    have holds: "\<forall>other\<in>java_remaining state node - {path}.
                   path_disk ((java_copies state node)(path := Some target)) other = java_disk state node"
      using facts(4) by (auto simp: path_disk_def)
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
  assumes holds: "\<And>path. path \<in> written \<Longrightarrow> path_disk new_copies path = java_disk completed node"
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
  pair claimed (\<open>stale_copy_ok_mono\<close>). A step of a write takes the target, which is ahead of the disk that the node persisted and well-formed
  (\<open>write_target_complete\<close>); if it is stale it claims a pair, because the persisted disk does (\<open>values_published\<close>) and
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

lemma java_set_copies: "java_copies (java_set state node disk memory) other = java_copies state other"
  by (cases "other = node"; cases "java_node state node")
     (simp_all add: java_set_def java_copies_def)

lemma java_start_copies: "java_copies (java_start state node disk memory paths recorded) other = java_copies state other"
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

locale copies_state = simulation +
  assumes copies: "copies_ok initial_configuration state"
  assumes recorded: "recorded_ok state"
  assumes writer: "writer_target_ok state"
  assumes progress: "writer_progress_ok state"
  assumes finite_copies: "copies_finite state"
  assumes published: "values_published state"
  assumes derived: "derived_ok state"
  assumes stale: "stale_copies_ok state"
  assumes nonstale: "initial_configuration \<noteq> stale_config"

context copies_state
begin

lemma unique: "wire_unique (java_messages state)"
  by (rule linkedD(4)[OF link])

lemma held:
  assumes "java_started state node"
  shows "claim_pair
             (java_messages state)
             (disk_position (java_disk state node))
             (disk_value (java_disk state node))"
  using published assms unfolding values_published_def by (blast intro: held_pair_claim)

lemma copy_legit:
  assumes "java_copies state node path = Some copy"
  shows "on_disk_state_order copy < on_disk_state_order (java_disk state node)
         \<or> ahead_any initial_configuration (java_messages state) (java_disk state node) copy"
  using copies assms unfolding copies_ok_def by blast

text \<open>
  The state after a call in which one node persists a new disk, which writes no path. Everything else is as it was,
  except that there may be more messages.
\<close>

lemma copies_ok_next:
  assumes messages: "java_messages state \<subseteq> java_messages next_state"
  assumes others: "\<And>other. other \<noteq> node \<Longrightarrow>
      java_copies next_state other = java_copies state other
      \<and> java_disk next_state other = java_disk state other
      \<and> java_memory next_state other = java_memory state other
      \<and> java_started next_state other = java_started state other"
  assumes started_next: "java_started next_state node"
  assumes startup: "\<And>startup_term startup_position.
      startup_persisted (java_memory next_state node) = Some (startup_term, startup_position) \<Longrightarrow>
      published_position (java_messages next_state) startup_position"
  assumes disk_next: "java_disk next_state node = next_disk"
  assumes copies_next: "java_copies next_state node = java_copies state node"
  assumes step: "java_started state node \<Longrightarrow>
      next_disk = java_disk state node
      \<or> disk_step initial_configuration (java_messages state) (java_disk state node) next_disk"
  assumes wf: "disk_wf next_disk"
  shows "copies_ok initial_configuration next_state"
  unfolding copies_ok_def
proof (intro conjI allI impI)
  fix other assume started: "java_started next_state other"
  show "disk_wf (java_disk next_state other)"
  proof (cases "other = node")
    case True
    then show ?thesis using disk_next wf by simp
  next
    case False
    with others[OF False] started have "java_started state other" "java_disk next_state other = java_disk state other"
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
  show "on_disk_state_order copy < on_disk_state_order (java_disk next_state other)
        \<or> ahead_any
              initial_configuration
              (java_messages next_state)
              (java_disk next_state other)
              copy"
  proof (cases "other = node")
    case False
    with others[OF False] copy have old: "java_copies state other path = Some copy"
      and same_disk: "java_disk next_state other = java_disk state other" by simp_all
    from copy_legit[OF old] show ?thesis unfolding same_disk using ahead_any_mono[OF _ messages] by blast
  next
    case True
    then have node_eq: "other = node" .
    have old: "java_copies state node path = Some copy"
      using copy copies_next node_eq by simp
    then have started: "java_started state node" using unstarted_copies by fastforce
    from copy_legit[OF old] have legit:
      "on_disk_state_order copy < on_disk_state_order (java_disk state node)
       \<or> ahead_any initial_configuration (java_messages state) (java_disk state node) copy" .
    from step[OF started] show ?thesis
    proof
      assume "next_disk = java_disk state node"
      with legit show ?thesis using disk_next node_eq ahead_any_mono[OF _ messages] by auto
    next
      assume "disk_step initial_configuration (java_messages state) (java_disk state node) next_disk"
      note stepped = this
      from copies started have wf_old: "disk_wf (java_disk state node)" unfolding copies_ok_def by blast
      from ahead_trans[OF unique boot nonstale held[OF started] wf_old stepped legit]
      show ?thesis using disk_next node_eq ahead_any_mono[OF _ messages] by auto
    qed
  qed
qed

text \<open>
  Calls that change the state of one node, and so possibly the disk that it persists, leave the paths of the node as
  \<open>copies_ok_next\<close> says.
\<close>

lemma disk_wf_state: "disk_wf (java_disk state node)"
proof (cases "java_started state node")
  case True
  then show ?thesis using copies unfolding copies_ok_def by blast
next
  case False
  then have "java_disk state node = unstarted_disk"
    by (cases "java_node state node") (simp_all add: java_disk_def java_started_def)
  then show ?thesis by (simp add: disk_wf_def unstarted_disk_def)
qed

lemma disk_step_refl: "disk_step initial_configuration messages disk disk"
  unfolding disk_step_def by (blast intro: ahead_ok_persisted)

lemma disk_step_ahead_ok: "ahead_ok initial_configuration messages persisted next_disk \<Longrightarrow>
    disk_step initial_configuration messages persisted next_disk"
  unfolding disk_step_def by blast

lemma java_put_target:
  assumes "java_started state node \<Longrightarrow> cond \<Longrightarrow> node_role mem = Master_Eligible \<Longrightarrow> predicate (disk_of mem)"
  assumes "predicate (java_disk state node)"
  shows "predicate (java_disk (java_put state node cond mem msgs) node)"
  using assms by (cases "java_started state node \<and> cond") (auto simp: java_put_def)

lemma java_persist_target:
  assumes "java_started state node \<Longrightarrow> cond \<Longrightarrow> predicate next_disk"
  assumes "predicate (java_disk state node)"
  shows "predicate (java_disk (java_persist state node cond mem next_disk) node)"
  using assms by (cases "java_started state node \<and> cond") (auto simp: java_persist_def)

lemma copies_ok_put:
  assumes eq: "new_state = java_put state node cond mem msgs"
  assumes step: "java_started state node \<Longrightarrow>
    (java_disk new_state node = java_disk state node
     \<or> disk_step
           initial_configuration
           (java_messages state)
           (java_disk state node)
           (java_disk new_state node))
    \<and> disk_wf (java_disk new_state node)"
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
  define next_disk where "next_disk = java_disk new_state node"
  have put: "new_state = (java_set state node next_disk mem)\<lparr>java_messages := java_messages state \<union> msgs\<rparr>"
    using True eq by (simp add: java_put_def next_disk_def split: if_splits)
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
  show ?thesis using step[OF started] unfolding next_disk_def[symmetric] put
    by (intro copies_ok_next[where node = node and next_disk = next_disk])
       (auto split: if_splits intro: startup_ok)
qed

lemma copies_ok_persist:
  assumes eq: "new_state = java_persist state node cond mem next_disk"
  assumes step: "java_started state node \<Longrightarrow> cond \<Longrightarrow>
    (next_disk = java_disk state node
     \<or> disk_step initial_configuration (java_messages state) (java_disk state node) next_disk)
    \<and> disk_wf next_disk"
  assumes startup: "startup_persisted mem = None
                    \<or> startup_persisted mem = startup_persisted (java_memory state node)"
  shows "copies_ok initial_configuration new_state"
proof (cases "java_running state node \<and> cond")
  case False
  have "java_persist state node cond mem next_disk = state" using False by (auto simp: java_persist_def)
  with eq have "new_state = state" by simp
  then show ?thesis using copies by simp
next
  case True
  then have started: "java_started state node" and cond: cond by simp_all
  have persist: "new_state = java_set state node next_disk mem"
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
  show ?thesis using step[OF started cond] unfolding persist
    by (intro copies_ok_next[where node = node and next_disk = next_disk])
       (auto split: if_splits intro: startup_ok)
qed

lemma master_disk_eq:
  assumes "java_started state node" "node_role (java_memory state node) = Master_Eligible"
  shows "java_disk state node = disk_of (java_memory state node)"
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
  have tip: "normalized (last_accepted_position (java_memory state node))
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
  persisted disk, whatever the role of the node.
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
             (java_disk state node)
             (java_disk (java_call state (Java_CoordinationState_setInitialState
                                              node
                                              initial_position
                                              new_value
                                              initial_accepted
                                              initial_committed)) node)
         \<and> disk_wf (java_disk (java_call state (Java_CoordinationState_setInitialState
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
  from contract have facts: "node_role ?memory = Master_Eligible" "initial_position = last_accepted_position ?memory"
    "position_term initial_position = 0" "initial_accepted = initial_configuration"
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
  proof (rule java_put_target[where predicate = "\<lambda>disk. ahead_ok
                                                            initial_configuration
                                                            (java_messages state)
                                                            (java_disk state node)
                                                            disk
                                                        \<and> disk_wf disk"])
    assume started: "java_started state node" and cond: "last_accepted_configuration ?memory = {}"
    have disk_eq: "java_disk state node = disk_of ?memory" by (rule master_disk_eq[OF started facts(1)])
    let ?base = "(java_disk state node)\<lparr>
      disk_value                   := initial_value,
      disk_accepted_configuration  := initial_configuration,
      disk_committed_configuration := initial_configuration
    \<rparr>"
    have base: "ahead_base initial_configuration (java_messages state) (java_disk state node) ?base"
      unfolding ahead_base_def
      by (rule disjI2, rule disjI2, rule disjI2, rule disjI1) (use disk_eq cond facts in \<open>simp add: disk_of_def\<close>)
    have eq: "disk_of ?new_memory = ?base\<lparr>disk_term := disk_term (java_disk state node)\<rparr>"
      using disk_eq facts by (simp add: disk_of_def)
    have "ahead_ok
              initial_configuration
              (java_messages state)
              (java_disk state node)
              (disk_of ?new_memory)"
      unfolding ahead_ok_def eq by (rule exI[of _ ?base], rule exI[of _ "disk_term (java_disk state node)"]) (use base in simp)
    moreover have "disk_wf (disk_of ?new_memory)" using facts(3,4,5) by (simp add: disk_wf_def disk_of_def)
    ultimately show "ahead_ok
                         initial_configuration
                         (java_messages state)
                         (java_disk state node)
                         (disk_of ?new_memory)
                     \<and> disk_wf (disk_of ?new_memory)" by blast
  next
    show "ahead_ok
              initial_configuration
              (java_messages state)
              (java_disk state node)
              (java_disk state node)
          \<and> disk_wf (java_disk state node)"
      using ahead_ok_persisted disk_wf_state by blast
  qed
qed

lemma target_start_join:
  shows "ahead_ok
             initial_configuration
             (java_messages state)
             (java_disk state voter)
             (java_disk (java_call state (Java_CoordinationState_handleStartJoin
                                              voter
                                              candidate
                                              new_term)) voter)
         \<and> disk_wf (java_disk (java_call state (Java_CoordinationState_handleStartJoin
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
  proof (rule java_put_target[where predicate = "\<lambda>disk. ahead_ok
                                                            initial_configuration
                                                            (java_messages state)
                                                            (java_disk state voter)
                                                            disk
                                                        \<and> disk_wf disk"])
    assume started: "java_started state voter" and cond: "current_term ?voter_state < new_term"
      and master: "node_role ?new_memory = Master_Eligible"
    have disk_eq: "java_disk state voter = disk_of ?voter_state"
      by (rule master_disk_eq[OF started]) (use master in simp)
    have eq: "disk_of ?new_memory = (java_disk state voter)\<lparr>disk_term := new_term\<rparr>"
      using disk_eq by (simp add: disk_of_def)
    have "ahead_ok
              initial_configuration
              (java_messages state)
              (java_disk state voter)
              (disk_of ?new_memory)"
      unfolding ahead_ok_def eq
      by (rule exI[of _ "java_disk state voter"], rule exI[of _ new_term])
         (use cond disk_eq in \<open>simp add: ahead_base_def disk_of_def\<close>)
    moreover have "disk_wf (disk_of ?new_memory)"
      unfolding eq by (rule disk_wf_term_up[OF disk_wf_state]) (use cond disk_eq in \<open>simp add: disk_of_def\<close>)
    ultimately show "ahead_ok
                         initial_configuration
                         (java_messages state)
                         (java_disk state voter)
                         (disk_of ?new_memory)
                     \<and> disk_wf (disk_of ?new_memory)" by blast
  next
    show "ahead_ok
              initial_configuration
              (java_messages state)
              (java_disk state voter)
              (java_disk state voter)
          \<and> disk_wf (java_disk state voter)"
      using ahead_ok_persisted disk_wf_state by blast
  qed
qed

lemma target_publish_request:
  assumes contract: "action_contract
                         initial_configuration
                         state
                         (Java_CoordinationState_handlePublishRequest node request new_value)"
  shows "ahead_ok
             initial_configuration
             (java_messages state)
             (java_disk state node)
             (java_disk (java_call state (Java_CoordinationState_handlePublishRequest
                                              node
                                              request
                                              new_value)) node)
         \<and> disk_wf (java_disk (java_call state (Java_CoordinationState_handlePublishRequest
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
  proof (rule java_put_target[where predicate = "\<lambda>disk. ahead_ok
                                                            initial_configuration
                                                            (java_messages state)
                                                            (java_disk state node)
                                                            disk
                                                        \<and> disk_wf disk"])
    assume started: "java_started state node" and cond: ?guard
      and master: "node_role ?new_memory = Master_Eligible"
    have master_old: "node_role ?memory = Master_Eligible" using master by simp
    have disk_eq: "java_disk state node = disk_of ?memory" by (rule master_disk_eq[OF started master_old])
    have tip: "position_term (last_accepted_position ?memory) \<le> current_term ?memory"
      by (rule master_tip_term_le[OF started master_old])
    have less: "disk_position (java_disk state node) < publication_position request"
      using cond tip disk_eq unfolding position_less_iff by (simp add: disk_of_def) arith
    let ?base = "\<lparr>
      disk_term                    = disk_term (java_disk state node),
      disk_position                = publication_position request,
      disk_value                   = new_value,
      disk_accepted_configuration  = publication_config request,
      disk_committed_configuration = publication_previous_config request
    \<rparr>"
    have base: "ahead_base initial_configuration (java_messages state) (java_disk state node) ?base"
      unfolding ahead_base_def
      by (rule disjI2, rule disjI1, rule exI[of _ sender], rule exI[of _ "address_of state node"], rule exI[of _ request],
          rule exI[of _ new_value])
         (use msg cond disk_eq less positive nonstale in \<open>simp add: disk_of_def\<close>)
    have eq: "disk_of ?new_memory = ?base" using disk_eq by (simp add: disk_of_def)
    have tq: "position_term (publication_position request) = current_term ?memory" by (rule conjunct1[OF cond])
    have "ahead_ok
              initial_configuration
              (java_messages state)
              (java_disk state node)
              (disk_of ?new_memory)"
      unfolding ahead_ok_def eq
      by (rule exI[of _ ?base], rule exI[of _ "disk_term (java_disk state node)"]) (use base in simp)
    moreover have "disk_wf (disk_of ?new_memory)" using nonstale tq by (simp add: disk_wf_def disk_of_def)
    ultimately show "ahead_ok
                         initial_configuration
                         (java_messages state)
                         (java_disk state node)
                         (disk_of ?new_memory)
                     \<and> disk_wf (disk_of ?new_memory)" by blast
  next
    show "ahead_ok
              initial_configuration
              (java_messages state)
              (java_disk state node)
              (java_disk state node)
          \<and> disk_wf (java_disk state node)"
      using ahead_ok_persisted disk_wf_state by blast
  qed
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
             (java_disk state node)
             (java_disk (java_call state (Java_CoordinationState_handleCommit node leader position)) node)
         \<and> disk_wf (java_disk (java_call state (Java_CoordinationState_handleCommit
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
  proof (rule java_put_target[where predicate = "\<lambda>disk. ahead_ok
                                                            initial_configuration
                                                            (java_messages state)
                                                            (java_disk state node)
                                                            disk
                                                        \<and> disk_wf disk"])
    assume started: "java_started state node" and cond: ?accepted
      and master': "node_role ?new_memory = Master_Eligible"
    have disk_eq: "java_disk state node = disk_of ?memory" by (rule master_disk_eq[OF started master])
    have eq: "disk_of ?new_memory = (java_disk state node)\<lparr>disk_committed_configuration := disk_accepted_configuration (java_disk state node)\<rparr>"
      using disk_eq by (simp add: disk_of_def)
    show "ahead_ok
              initial_configuration
              (java_messages state)
              (java_disk state node)
              (disk_of ?new_memory)
          \<and> disk_wf (disk_of ?new_memory)"
    proof (cases "disk_committed_configuration (java_disk state node) = disk_accepted_configuration (java_disk state node)")
      case same: True
      have "disk_of ?new_memory = java_disk state node" using eq same by (cases "java_disk state node") simp
      then show ?thesis using ahead_ok_persisted disk_wf_state by metis
    next
      case different: False
      have acc_nonempty: "disk_accepted_configuration (java_disk state node) \<noteq> {}"
      proof
        assume empty: "disk_accepted_configuration (java_disk state node) = {}"
        then have "last_accepted_configuration ?memory = {}" using disk_eq by (simp add: disk_of_def)
        from node_linkD(5)[OF master_node_link[OF started master] this]
        have "last_committed_configuration ?memory = {}" by blast
        then show False using different empty disk_eq by (simp add: disk_of_def)
      qed
      have acc_nonstale: "disk_accepted_configuration (java_disk state node) \<noteq> stale_config"
      proof
        assume stale: "disk_accepted_configuration (java_disk state node) = stale_config"
        have "disk_wf (java_disk state node)" by (rule disk_wf_state)
        then have "disk_committed_configuration (java_disk state node) = stale_config"
          using stale unfolding disk_wf_def by blast
        then show False using different stale by simp
      qed
      have c1: "position_term position = current_term ?memory" by (rule conjunct1[OF cond])
      have c2: "position = last_accepted_position ?memory" by (rule conjunct2[OF cond])
      let ?base = "(java_disk state node)\<lparr>disk_committed_configuration := disk_accepted_configuration (java_disk state node)\<rparr>"
      have base: "ahead_base initial_configuration (java_messages state) (java_disk state node) ?base"
        unfolding ahead_base_def
        by (rule disjI2, rule disjI2, rule disjI1, rule exI[of _ leader], rule exI[of _ "address_of state node"],
            rule exI[of _ position])
           (use msg c1 c2 disk_eq acc_nonempty acc_nonstale in \<open>simp add: disk_of_def\<close>)
      have "ahead_ok
                initial_configuration
                (java_messages state)
                (java_disk state node)
                (disk_of ?new_memory)"
        unfolding ahead_ok_def eq
        by (rule exI[of _ ?base], rule exI[of _ "disk_term (java_disk state node)"]) (use base in simp)
      moreover have "disk_wf (disk_of ?new_memory)" unfolding eq using disk_wf_state[of node] by (simp add: disk_wf_def)
      ultimately show ?thesis by blast
    qed
  next
    show "ahead_ok
              initial_configuration
              (java_messages state)
              (java_disk state node)
              (java_disk state node)
          \<and> disk_wf (java_disk state node)"
      using ahead_ok_persisted disk_wf_state by blast
  qed
qed

lemma disk_link_of:
  assumes "java_started state node" "node_role (java_memory state node) \<noteq> Master_Eligible"
  shows "disk_link
             initial_configuration
             abstract_state
             node
             (java_memory state node)
             (java_disk state node)"
  by (rule linkedD(8)[OF link started_alive[OF assms(1)] assms(2)])

lemma copies_ok_put_unchanged:
  assumes eq: "new_state = java_put state node cond mem msgs"
  assumes role: "node_role mem = node_role (java_memory state node)"
  assumes disk: "node_role (java_memory state node) = Master_Eligible \<Longrightarrow> disk_of mem = disk_of (java_memory state node)"
  assumes startup: "startup_persisted mem = startup_persisted (java_memory state node)"
  shows "copies_ok initial_configuration new_state"
proof (rule copies_ok_put[OF eq])
  assume started: "java_started state node"
  have "java_disk new_state node = java_disk state node"
    unfolding eq
  proof (rule java_put_target[where predicate = "\<lambda>disk. disk = java_disk state node"])
    assume "java_started state node" "cond" "node_role mem = Master_Eligible"
    then show "disk_of mem = java_disk state node"
      using master_disk_eq role disk by simp
  qed simp
  then show "(java_disk new_state node = java_disk state node
              \<or> disk_step
                    initial_configuration
                    (java_messages state)
                    (java_disk state node)
                    (java_disk new_state node))
             \<and> disk_wf (java_disk new_state node)"
    using disk_wf_state by simp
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
  show "(java_disk (java_call state (Java_CoordinationState_setInitialState
                                         node
                                         initial_position
                                         new_value
                                         initial_accepted
                                         initial_committed)) node
         =
          java_disk state node
         \<or> disk_step
               initial_configuration
               (java_messages state)
               (java_disk state node)
               (java_disk (java_call state (Java_CoordinationState_setInitialState
                                                node
                                                initial_position
                                                new_value
                                                initial_accepted
                                                initial_committed)) node))
        \<and> disk_wf (java_disk (java_call state (Java_CoordinationState_setInitialState
                                                   node
                                                   initial_position
                                                   new_value
                                                   initial_accepted
                                                   initial_committed)) node)"
    using target_set_initial[OF contract] disk_step_ahead_ok by blast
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
  show "(java_disk (java_call state (Java_CoordinationState_handleStartJoin voter candidate new_term)) voter = java_disk state voter
         \<or> disk_step
               initial_configuration
               (java_messages state)
               (java_disk state voter)
               (java_disk (java_call state (Java_CoordinationState_handleStartJoin
                                                voter
                                                candidate
                                                new_term)) voter))
        \<and> disk_wf (java_disk (java_call state (Java_CoordinationState_handleStartJoin
                                                   voter
                                                   candidate
                                                   new_term)) voter)"
    using target_start_join disk_step_ahead_ok by blast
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
    show "(java_disk (java_call state (Java_CoordinationState_handlePublishRequest
                                           node
                                           request
                                           new_value)) node
           =
            java_disk state node
           \<or> disk_step
                 initial_configuration
                 (java_messages state)
                 (java_disk state node)
                 (java_disk (java_call state (Java_CoordinationState_handlePublishRequest
                                                  node
                                                  request
                                                  new_value)) node))
          \<and> disk_wf (java_disk (java_call state (Java_CoordinationState_handlePublishRequest
                                                     node
                                                     request
                                                     new_value)) node)"
      using target_publish_request[OF contract] disk_step_ahead_ok by blast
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
  have put_unchanged_disk:
    "node_role ?memory \<noteq> Master_Eligible \<Longrightarrow>
     copies_ok initial_configuration (java_put state node ?accepted ?new_memory {})"
    by (rule copies_ok_put_unchanged[OF refl]) (simp_all add: disk_of_def)
  show ?thesis
  proof (cases "node_role ?memory = Master_Eligible")
    case master: True
    have call: "java_call state (Java_CoordinationState_handleCommit node leader position) = java_put state node ?accepted ?new_memory {}"
      using master by (cases "startup_persisted ?memory") (auto simp: Let_def split: prod.splits)
    show ?thesis
    proof (rule copies_ok_put[OF call])
      assume "java_started state node"
      show "(java_disk (java_call state (Java_CoordinationState_handleCommit node leader position)) node = java_disk state node
             \<or> disk_step
                   initial_configuration
                   (java_messages state)
                   (java_disk state node)
                   (java_disk (java_call state (Java_CoordinationState_handleCommit
                                                    node
                                                    leader
                                                    position)) node))
            \<and> disk_wf (java_disk (java_call state (Java_CoordinationState_handleCommit
                                                       node
                                                       leader
                                                       position)) node)"
        using target_commit[OF contract master] disk_step_ahead_ok by blast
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
      then show ?thesis using put_unchanged_disk[OF nonmaster] by simp
    next
      case (Some startup)
      then obtain startup_term startup_position where startup: "startup_persisted ?memory = Some (startup_term, startup_position)"
        by (cases startup) simp
      show ?thesis
      proof (cases "node_role ?memory = Coordinating_Only")
        case coordinating: False
        have "java_call state (Java_CoordinationState_handleCommit node leader position) = java_put state node ?accepted ?new_memory {}"
          using startup coordinating by (simp add: Let_def)
        then show ?thesis using put_unchanged_disk[OF nonmaster] by simp
      next
        case coordinating: True
        have call: "java_call state (Java_CoordinationState_handleCommit node leader position)
                    = java_persist state node ?accepted (?new_memory\<lparr>startup_persisted := None\<rparr>)
                        (replaced_disk startup_term startup_position)"
          using startup coordinating by (simp add: Let_def)
        show ?thesis
        proof (rule copies_ok_persist[OF call])
          assume started: "java_started state node" and "?accepted"
          have link_disk: "disk_link initial_configuration abstract_state node ?memory (java_disk state node)"
            by (rule disk_link_of[OF started nonmaster])
          then have bounds: "disk_term (java_disk state node) \<le> startup_term"
            "normalized (disk_position (java_disk state node)) \<le> normalized startup_position"
            "position_term startup_position \<le> disk_term (java_disk state node)"
            using coordinating startup unfolding disk_link_def by simp_all
          have wf_term: "position_term startup_position \<le> startup_term"
            using bounds(3,1) by (rule order_trans)
          have "stale_step (java_disk state node) (replaced_disk startup_term startup_position)"
            unfolding stale_step_def replaced_disk_def using bounds wf_term by simp
          then show "(replaced_disk startup_term startup_position = java_disk state node
                      \<or> disk_step
                            initial_configuration
                            (java_messages state)
                            (java_disk state node)
                            (replaced_disk startup_term startup_position))
                     \<and> disk_wf (replaced_disk startup_term startup_position)"
            using wf_term unfolding disk_step_def disk_wf_def replaced_disk_def by simp
        next
          show "startup_persisted (?new_memory\<lparr>startup_persisted := None\<rparr>) = None
                \<or> startup_persisted (?new_memory\<lparr>startup_persisted := None\<rparr>) = startup_persisted ?memory"
            by simp
        qed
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
  by (rule copies_ok_put_unchanged[OF refl]) (simp_all add: disk_of_def)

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
  by (rule copies_ok_put_unchanged[OF refl]) (simp_all add: disk_of_def)

lemma copies_ok_publish_response:
  "copies_ok initial_configuration (java_call state (Java_CoordinationState_handlePublishResponse
                                                         voter
                                                         voter_role
                                                         leader
                                                         position))"
  unfolding java_call.simps Let_def
  by (rule copies_ok_put_unchanged[OF refl]) (simp_all add: disk_of_def)

lemma copies_ok_claim: "copies_ok initial_configuration (java_call state (Java_AsyncPersistedState_doRun_claim node))"
  unfolding java_call.simps Let_def
  by (rule copies_ok_put_unchanged[OF refl]) (simp_all add: disk_of_def)

lemma copies_ok_persist_term: "copies_ok initial_configuration (java_call state (Java_AsyncPersistedState_doRun_setCurrentTerm node))"
proof -
  let ?memory = "java_memory state node"
  have call: "java_call state (Java_AsyncPersistedState_doRun_setCurrentTerm node)
              = java_persist
                    state
                    node
                    (node_role ?memory = Data_Only \<and> claimed_term ?memory \<noteq> None)
                    (?memory\<lparr>claimed_term := None\<rparr>)
                    ((java_disk state node)\<lparr>disk_term := the (claimed_term ?memory)\<rparr>)"
    by (simp add: Let_def)
  show ?thesis
  proof (rule copies_ok_persist[OF call])
    assume started: "java_started state node" and cond: "node_role ?memory = Data_Only
                                                         \<and> claimed_term ?memory \<noteq> None"
    then obtain claimed where claimed: "claimed_term ?memory = Some claimed" by auto
    have "disk_link initial_configuration abstract_state node ?memory (java_disk state node)"
      by (rule disk_link_of[OF started]) (use cond in simp)
    then have claimed_le: "disk_term (java_disk state node) \<le> claimed"
      using cond claimed unfolding disk_link_def claimed_term_link_def by simp
    have wf_claimed: "disk_wf ((java_disk state node)\<lparr>disk_term := claimed\<rparr>)"
      using disk_wf_state[of node] claimed_le unfolding disk_wf_def by (auto intro: order_trans)
    from claimed_le have "ahead_ok
                              initial_configuration
                              (java_messages state)
                              (java_disk state node)
                              ((java_disk state node)\<lparr>disk_term := claimed\<rparr>)"
      unfolding ahead_ok_def
      by (intro exI[of _ "java_disk state node"] exI[of _ claimed] conjI) (simp_all add: ahead_base_def)
    then show "((java_disk state node)\<lparr>disk_term := the (claimed_term ?memory)\<rparr> = java_disk state node
                \<or> disk_step
                      initial_configuration
                      (java_messages state)
                      (java_disk state node)
                      ((java_disk state node)\<lparr>disk_term := the (claimed_term ?memory)\<rparr>))
               \<and> disk_wf ((java_disk state node)\<lparr>disk_term := the (claimed_term ?memory)\<rparr>)"
      using claimed disk_step_ahead_ok wf_claimed by simp
  next
    show "startup_persisted (?memory\<lparr>claimed_term := None\<rparr>) = None
          \<or> startup_persisted (?memory\<lparr>claimed_term := None\<rparr>) = startup_persisted ?memory"
      by simp
  qed
qed

lemma copies_ok_persist_state: "copies_ok initial_configuration (java_call state (Java_AsyncPersistedState_doRun_setLastAcceptedState node))"
proof -
  let ?memory = "java_memory state node"
  have call: "java_call state (Java_AsyncPersistedState_doRun_setLastAcceptedState node)
              = java_persist
                    state
                    node
                    (node_role ?memory = Data_Only
                     \<and> claimed_term ?memory = None
                     \<and> claimed_state ?memory \<noteq> None)
                    (?memory\<lparr>claimed_state := None\<rparr>)
                    ((java_disk state node)\<lparr>
                      disk_position                := fst (the (claimed_state ?memory)),
                      disk_value                   := snd (the (claimed_state ?memory)),
                      disk_accepted_configuration  := stale_config,
                      disk_committed_configuration := stale_config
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
    have "disk_link initial_configuration abstract_state node ?memory (java_disk state node)"
      by (rule disk_link_of[OF started]) (use cond in simp)
    then have claim_facts: "normalized (disk_position (java_disk state node)) \<le> normalized claimed_position"
      "position_term claimed_position \<le> disk_term (java_disk state node)"
      using cond claimed unfolding disk_link_def claimed_state_link_def by simp_all
    then have "stale_step (java_disk state node)
                 ((java_disk state node)\<lparr>
                   disk_position                := claimed_position,
                   disk_value                   := claimed_value,
                   disk_accepted_configuration  := stale_config,
                   disk_committed_configuration := stale_config
                 \<rparr>)"
      using claim_facts unfolding stale_step_def by simp
    then show "(((java_disk state node)\<lparr>
      disk_position                := fst (the (claimed_state ?memory)),
      disk_value                   := snd (the (claimed_state ?memory)),
      disk_accepted_configuration  := stale_config,
      disk_committed_configuration := stale_config
    \<rparr>) = java_disk state node
                \<or> disk_step
                      initial_configuration
                      (java_messages state)
                      (java_disk state node)
                      ((java_disk state node)\<lparr>
                        disk_position                := fst (the (claimed_state ?memory)),
                        disk_value                   := snd (the (claimed_state ?memory)),
                        disk_accepted_configuration  := stale_config,
                        disk_committed_configuration := stale_config
                      \<rparr>))
               \<and> disk_wf ((java_disk state node)\<lparr>
                 disk_position                := fst (the (claimed_state ?memory)),
                 disk_value                   := snd (the (claimed_state ?memory)),
                 disk_accepted_configuration  := stale_config,
                 disk_committed_configuration := stale_config
               \<rparr>)"
      using claimed claim_facts unfolding disk_step_def disk_wf_def by simp
  next
    show "startup_persisted (?memory\<lparr>claimed_state := None\<rparr>) = None
          \<or> startup_persisted (?memory\<lparr>claimed_state := None\<rparr>) = startup_persisted ?memory"
      by simp
  qed
qed

lemma decommission_simps:
  "java_started (state\<lparr>java_node := (java_node state)(node := Decommissioned)\<rparr>) other
   = (other \<noteq> node \<and> java_started state other)"
  "other \<noteq> node \<Longrightarrow> java_disk (state\<lparr>java_node := (java_node state)(node := Decommissioned)\<rparr>) other = java_disk state other"
  "java_copies (state\<lparr>java_node := (java_node state)(node := Decommissioned)\<rparr>) other
   = (if other = node then (\<lambda>_. None) else java_copies state other)"
  "java_messages (state\<lparr>java_node := (java_node state)(node := Decommissioned)\<rparr>) = java_messages state"
  "other \<noteq> node \<Longrightarrow>
    java_memory (state\<lparr>java_node := (java_node state)(node := Decommissioned)\<rparr>) other = java_memory state other"
  by (simp_all add: java_started_def java_disk_def java_copies_def java_memory_def)

lemma copies_ok_decommission: "copies_ok initial_configuration (java_call state (Java_Decommission node))"
  using copies unfolding copies_ok_def java_call.simps
  by (auto simp: decommission_simps split: if_splits)

lemma start_wf_published:
  assumes contract: "start_target initial_configuration state node disk"
  shows "disk_wf disk" "published_position (java_messages state) (disk_position disk)"
proof -
  show "disk_wf disk"
  proof (cases "java_started state node")
    case True
    from contract True have "ahead_ok
                                 initial_configuration
                                 (java_messages state)
                                 (java_disk state node)
                                 disk"
      unfolding start_target_def by blast
    then show ?thesis using disk_wf_disk_step[OF disk_wf_state disk_step_ahead_ok] by blast
  next
    case False
    with contract have "disk = no_on_disk_state" unfolding start_target_def by blast
    then show ?thesis by (simp add: disk_wf_def no_on_disk_state_def)
  qed
  show "published_position (java_messages state) (disk_position disk)"
  proof (cases "java_started state node")
    case True
    from contract True have "ahead_ok
                                 initial_configuration
                                 (java_messages state)
                                 (java_disk state node)
                                 disk"
      unfolding start_target_def by blast
    moreover have "published_position (java_messages state) (disk_position (java_disk state node))"
      using published True unfolding values_published_def held_pair_def
      by (auto dest: published_pair_position)
    ultimately show ?thesis by (rule ahead_ok_published_position)
  next
    case False
    with contract have "disk = no_on_disk_state" unfolding start_target_def by blast
    then show ?thesis by (simp add: no_on_disk_state_def published_position_def)
  qed
qed

text \<open>
  The state that a start returns in: the node has the disk that it read, and its paths hold what they held, because the
  start itself writes nothing: a start that writes does so in the steps that come before it returns.
\<close>

lemma copies_ok_start:
  assumes contract: "action_contract
                         initial_configuration
                         state
                         (Java_GatewayMetaState_start node new_role paths disk)"
  assumes alive: "\<not> java_decommissioned state node"
  shows "copies_ok initial_configuration (java_start
                                              state
                                              node
                                              (if new_role = Coordinating_Only then java_disk state node else disk)
                                              ((memory_of_disk new_role disk)\<lparr>ephemeral_id := ephemeral\<rparr>)
                                              paths
                                              recorded)"
proof -
  let ?new_memory = "(memory_of_disk new_role disk)\<lparr>ephemeral_id := ephemeral\<rparr>"
  have target: "start_target initial_configuration state node disk" using contract by simp
  have reads: "java_started state node \<Longrightarrow>
      ahead_ok initial_configuration (java_messages state) (java_disk state node) disk"
    using target unfolding start_target_def by blast
  have wf: "disk_wf disk" and published_old: "published_position (java_messages state) (disk_position disk)"
    using start_wf_published[OF target] by simp_all
  have startup_ok: "\<And>startup_term startup_position.
      startup_persisted ?new_memory = Some (startup_term, startup_position) \<Longrightarrow>
      published_position (java_messages state) startup_position"
    using published_old by (auto simp: memory_of_disk_def split: if_splits)
  show ?thesis
  proof (cases "new_role = Coordinating_Only")
    case True
    show ?thesis
      by (rule copies_ok_next[where node = node and next_disk = "java_disk state node"])
         (use disk_wf_state[of node] startup_ok True in \<open>simp_all\<close>)
  next
    case False
    show ?thesis
      by (rule copies_ok_next[where node = node and next_disk = disk])
         (use reads wf disk_step_ahead_ok published_old startup_ok False in \<open>simp_all\<close>)
  qed
qed

lemma copies_ok_restart:
  assumes contract: "action_contract
                         initial_configuration
                         state
                         (Java_GatewayMetaState_start node new_role paths disk)"
  shows "copies_ok initial_configuration (java_call state (Java_GatewayMetaState_start
                                                               node
                                                               new_role
                                                               paths
                                                               disk))"
proof (cases "java_decommissioned state node")
  case True
  then show ?thesis using copies by simp
next
  case alive: False
  then show ?thesis using copies_ok_start[OF contract alive] by simp
qed

lemma copies_ok_complete:
  assumes contract: "action_contract
                         initial_configuration
                         state
                         (Java_GatewayMetaState_start node new_role paths disk)"
  assumes alive: "\<not> java_decommissioned state node"
  shows "copies_ok initial_configuration (java_complete state (Java_GatewayMetaState_start
                                                                   node
                                                                   new_role
                                                                   paths
                                                                   disk))"
  using copies_ok_start[OF contract alive] by (simp add: java_complete_start)

lemma target_commit_any:
  assumes contract: "action_contract
                         initial_configuration
                         state
                         (Java_CoordinationState_handleCommit node leader position)"
  shows "ahead_ok
             initial_configuration
             (java_messages state)
             (java_disk state node)
             (java_disk (java_call state (Java_CoordinationState_handleCommit node leader position)) node)
         \<and> disk_wf (java_disk (java_call state (Java_CoordinationState_handleCommit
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
          (java_disk state node)
          (java_disk call node)
      \<and> disk_wf (java_disk call node)"
  proof -
    fix call assume eq_call: "call = java_put state node ?accepted ?new_memory {}"
    have "java_disk call node = java_disk state node"
      unfolding eq_call
      by (rule java_put_target[where predicate = "\<lambda>disk. disk = java_disk state node"]) (use nonmaster in simp_all)
    then show "ahead_ok
                   initial_configuration
                   (java_messages state)
                   (java_disk state node)
                   (java_disk call node)
               \<and> disk_wf (java_disk call node)"
      using ahead_ok_persisted disk_wf_state by simp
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
                      (replaced_disk startup_term startup_position)"
        using startup coordinating by (simp add: Let_def)
      show ?thesis unfolding call
      proof (rule java_persist_target[where predicate = "\<lambda>disk. ahead_ok
                                                                    initial_configuration
                                                                    (java_messages state)
                                                                    (java_disk state node)
                                                                    disk
                                                                \<and> disk_wf disk"])
        assume started: "java_started state node"
        have link_disk: "disk_link initial_configuration abstract_state node ?memory (java_disk state node)"
          by (rule disk_link_of[OF started nonmaster])
        then have bounds: "disk_term (java_disk state node) \<le> startup_term"
          "normalized (disk_position (java_disk state node)) \<le> normalized startup_position"
          "position_term startup_position \<le> disk_term (java_disk state node)"
          using coordinating startup unfolding disk_link_def by simp_all
        have wf_term: "position_term startup_position \<le> startup_term"
          using bounds(3,1) by (rule order_trans)
        have published_startup: "published_position (java_messages state) startup_position"
          using copies started startup unfolding copies_ok_def by blast
        have claim: "claim_pair (java_messages state) startup_position initial_value"
          using published_startup unfolding claim_pair_def by blast
        let ?base = "(java_disk state node)\<lparr>
          disk_position                := startup_position,
          disk_value                   := initial_value,
          disk_accepted_configuration  := stale_config,
          disk_committed_configuration := stale_config
        \<rparr>"
        have base: "ahead_base initial_configuration (java_messages state) (java_disk state node) ?base"
          unfolding ahead_base_def
          using bounds claim
          by (intro disjI2 exI[of _ startup_position] exI[of _ initial_value]) simp
        have "replaced_disk startup_term startup_position = ?base\<lparr>disk_term := startup_term\<rparr>"
          unfolding replaced_disk_def by (cases "java_disk state node") simp
        then have "ahead_ok
                       initial_configuration
                       (java_messages state)
                       (java_disk state node)
                       (replaced_disk startup_term startup_position)"
          unfolding ahead_ok_def using base bounds(1) by (intro exI[of _ ?base] exI[of _ startup_term]) simp
        moreover have "disk_wf (replaced_disk startup_term startup_position)"
          using wf_term unfolding disk_wf_def replaced_disk_def by simp
        ultimately show "ahead_ok
                             initial_configuration
                             (java_messages state)
                             (java_disk state node)
                             (replaced_disk startup_term startup_position)
                         \<and> disk_wf (replaced_disk startup_term startup_position)" by blast
      next
        show "ahead_ok
                  initial_configuration
                  (java_messages state)
                  (java_disk state node)
                  (java_disk state node)
              \<and> disk_wf (java_disk state node)"
          using ahead_ok_persisted disk_wf_state by blast
      qed
    qed
  qed
qed

lemma target_persist_term:
  shows "ahead_ok
             initial_configuration
             (java_messages state)
             (java_disk state node)
             (java_disk (java_call state (Java_AsyncPersistedState_doRun_setCurrentTerm node)) node)
         \<and> disk_wf (java_disk (java_call state (Java_AsyncPersistedState_doRun_setCurrentTerm node)) node)"
proof -
  let ?memory = "java_memory state node"
  have call: "java_call state (Java_AsyncPersistedState_doRun_setCurrentTerm node)
              = java_persist
                    state
                    node
                    (node_role ?memory = Data_Only \<and> claimed_term ?memory \<noteq> None)
                    (?memory\<lparr>claimed_term := None\<rparr>)
                    ((java_disk state node)\<lparr>disk_term := the (claimed_term ?memory)\<rparr>)"
    by (simp add: Let_def)
  show ?thesis unfolding call
  proof (rule java_persist_target[where predicate = "\<lambda>disk. ahead_ok
                                                                initial_configuration
                                                                (java_messages state)
                                                                (java_disk state node)
                                                                disk
                                                            \<and> disk_wf disk"])
    assume started: "java_started state node" and cond: "node_role ?memory = Data_Only
                                                         \<and> claimed_term ?memory \<noteq> None"
    then obtain claimed where claimed: "claimed_term ?memory = Some claimed" by auto
    have "disk_link initial_configuration abstract_state node ?memory (java_disk state node)"
      by (rule disk_link_of[OF started]) (use cond in simp)
    then have claimed_le: "disk_term (java_disk state node) \<le> claimed"
      using cond claimed unfolding disk_link_def claimed_term_link_def by simp
    have wf_claimed: "disk_wf ((java_disk state node)\<lparr>disk_term := claimed\<rparr>)"
      using disk_wf_state[of node] claimed_le unfolding disk_wf_def by (auto intro: order_trans)
    from claimed_le have "ahead_ok
                              initial_configuration
                              (java_messages state)
                              (java_disk state node)
                              ((java_disk state node)\<lparr>disk_term := claimed\<rparr>)"
      unfolding ahead_ok_def
      by (intro exI[of _ "java_disk state node"] exI[of _ claimed] conjI) (simp_all add: ahead_base_def)
    then show "ahead_ok
                   initial_configuration
                   (java_messages state)
                   (java_disk state node)
                   ((java_disk state node)\<lparr>disk_term := the (claimed_term ?memory)\<rparr>)
               \<and> disk_wf ((java_disk state node)\<lparr>disk_term := the (claimed_term ?memory)\<rparr>)"
      using claimed wf_claimed by simp
  next
    show "ahead_ok
              initial_configuration
              (java_messages state)
              (java_disk state node)
              (java_disk state node)
          \<and> disk_wf (java_disk state node)"
      using ahead_ok_persisted disk_wf_state by blast
  qed
qed

lemma target_persist_state:
  shows "ahead_ok
             initial_configuration
             (java_messages state)
             (java_disk state node)
             (java_disk (java_call state (Java_AsyncPersistedState_doRun_setLastAcceptedState node)) node)
         \<and> disk_wf (java_disk (java_call state (Java_AsyncPersistedState_doRun_setLastAcceptedState node)) node)"
proof -
  let ?memory = "java_memory state node"
  have call: "java_call state (Java_AsyncPersistedState_doRun_setLastAcceptedState node)
              = java_persist
                    state
                    node
                    (node_role ?memory = Data_Only
                     \<and> claimed_term ?memory = None
                     \<and> claimed_state ?memory \<noteq> None)
                    (?memory\<lparr>claimed_state := None\<rparr>)
                    ((java_disk state node)\<lparr>
                      disk_position                := fst (the (claimed_state ?memory)),
                      disk_value                   := snd (the (claimed_state ?memory)),
                      disk_accepted_configuration  := stale_config,
                      disk_committed_configuration := stale_config
                    \<rparr>)"
    by (simp add: Let_def)
  show ?thesis unfolding call
  proof (rule java_persist_target[where predicate = "\<lambda>disk. ahead_ok
                                                                initial_configuration
                                                                (java_messages state)
                                                                (java_disk state node)
                                                                disk
                                                            \<and> disk_wf disk"])
    assume started: "java_started state node"
      and cond: "node_role ?memory = Data_Only
                 \<and> claimed_term ?memory = None
                 \<and> claimed_state ?memory \<noteq> None"
    then obtain claimed_position claimed_value where claimed: "claimed_state ?memory = Some (claimed_position, claimed_value)"
      by auto
    have "disk_link initial_configuration abstract_state node ?memory (java_disk state node)"
      by (rule disk_link_of[OF started]) (use cond in simp)
    then have claim_facts: "normalized (disk_position (java_disk state node)) \<le> normalized claimed_position"
      "position_term claimed_position \<le> disk_term (java_disk state node)"
      using cond claimed unfolding disk_link_def claimed_state_link_def by simp_all
    have claim: "claim_pair (java_messages state) claimed_position claimed_value"
      using published started claimed unfolding values_published_def by blast
    let ?base = "(java_disk state node)\<lparr>
      disk_position                := claimed_position,
      disk_value                   := claimed_value,
      disk_accepted_configuration  := stale_config,
      disk_committed_configuration := stale_config
    \<rparr>"
    have base: "ahead_base initial_configuration (java_messages state) (java_disk state node) ?base"
      unfolding ahead_base_def
      using claim_facts claim by (intro disjI2 exI[of _ claimed_position] exI[of _ claimed_value]) simp
    have "ahead_ok initial_configuration (java_messages state) (java_disk state node) ?base"
      unfolding ahead_ok_def using base by (intro exI[of _ ?base] exI[of _ "disk_term (java_disk state node)"]) simp
    moreover have "disk_wf ?base" using claim_facts unfolding disk_wf_def by simp
    ultimately show "ahead_ok
                         initial_configuration
                         (java_messages state)
                         (java_disk state node)
                         ((java_disk state node)\<lparr>
                           disk_position                := fst (the (claimed_state ?memory)),
                           disk_value                   := snd (the (claimed_state ?memory)),
                           disk_accepted_configuration  := stale_config,
                           disk_committed_configuration := stale_config
                         \<rparr>)
                     \<and> disk_wf ((java_disk state node)\<lparr>
                       disk_position                := fst (the (claimed_state ?memory)),
                       disk_value                   := snd (the (claimed_state ?memory)),
                       disk_accepted_configuration  := stale_config,
                       disk_committed_configuration := stale_config
                     \<rparr>)"
      using claimed by simp
  next
    show "ahead_ok
              initial_configuration
              (java_messages state)
              (java_disk state node)
              (java_disk state node)
          \<and> disk_wf (java_disk state node)"
      using ahead_ok_persisted disk_wf_state by blast
  qed
qed

lemma write_target:
  assumes "write_action a" "action_contract initial_configuration state a" "java_started state (action_node a)"
  shows "ahead_ok
             initial_configuration
             (java_messages state)
             (java_disk state (action_node a))
             (java_disk (java_call state a) (action_node a))
         \<and> disk_wf (java_disk (java_call state a) (action_node a))"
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
  case (Java_GatewayMetaState_start node new_role paths disk)
  then have target: "start_target initial_configuration state node disk" using assms(2) by simp
  have started_node: "java_started state node" using assms(3) Java_GatewayMetaState_start by simp
  then have alive: "\<not> java_decommissioned state node" by simp
  have not_coordinating: "new_role \<noteq> Coordinating_Only" using assms(1) Java_GatewayMetaState_start by simp
  have written: "java_disk (java_call state a) node = disk"
    using Java_GatewayMetaState_start alive not_coordinating by simp
  from target started_node have "ahead_ok
                                     initial_configuration
                                     (java_messages state)
                                     (java_disk state node)
                                     disk"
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
  case (Java_GatewayMetaState_start node new_role paths disk)
  then show ?thesis using copies_ok_restart assms(2) by simp
qed (use assms(1) in simp_all)

text \<open>
  The first step of the start of a node makes it start up again: the process restarts, and the node has no in-memory state. Its
  placeholder memory is that of a coordinating-only node that has read the disk that the node persisted, which the paths
  do not contradict.
\<close>

lemma copies_ok_to_starting:
  assumes started: "java_started state node"
  shows "copies_ok initial_configuration (java_to_starting state node action remaining)"
proof -
  have memory: "java_memory (java_to_starting state node action remaining) node
                = (memory_of_disk Coordinating_Only (java_disk state node))\<lparr>ephemeral_id := Suc (ephemeral_id (java_memory state node))\<rparr>"
    using java_to_starting_same[OF started, of action remaining] by simp
  have published_persisted: "published_position (java_messages state) (disk_position (java_disk state node))"
    using published started unfolding values_published_def held_pair_def
    by (auto dest: published_pair_position)
  show ?thesis unfolding copies_ok_def
  proof (rule conjI)
    show "\<forall>other. java_started (java_to_starting state node action remaining) other \<longrightarrow>
            disk_wf (java_disk (java_to_starting state node action remaining) other)
            \<and> (\<forall>startup_term startup_position.
                  startup_persisted (java_memory (java_to_starting state node action remaining) other)
                  = Some (startup_term, startup_position) \<longrightarrow>
                  published_position (java_messages (java_to_starting state node action remaining)) startup_position)"
    proof (intro allI impI)
      fix other
      assume other_started: "java_started (java_to_starting state node action remaining) other"
      show "disk_wf (java_disk (java_to_starting state node action remaining) other)
            \<and> (\<forall>startup_term startup_position.
                  startup_persisted (java_memory (java_to_starting state node action remaining) other)
                  = Some (startup_term, startup_position) \<longrightarrow>
                  published_position (java_messages (java_to_starting state node action remaining)) startup_position)"
      proof (cases "other = node")
        case True
        then show ?thesis
          using memory published_persisted disk_wf_state by (simp add: memory_of_disk_def)
      next
        case False
        with other_started have "java_started state other" by simp
        then show ?thesis using copies False unfolding copies_ok_def by simp
      qed
    qed
  next
    show "\<forall>other path copy.
            java_copies (java_to_starting state node action remaining) other path = Some copy \<longrightarrow>
            on_disk_state_order copy < on_disk_state_order (java_disk (java_to_starting
                                                                           state
                                                                           node
                                                                           action
                                                                           remaining) other)
            \<or> ahead_any
                  initial_configuration
                  (java_messages (java_to_starting state node action remaining))
                  (java_disk (java_to_starting state node action remaining) other)
                  copy"
      using copies unfolding copies_ok_def by simp
  qed
qed

lemma java_set_started_iff[simp]:
  "java_started (java_set state node disk memory) other = (other = node \<or> java_started state other)"
  by (cases "other = node") simp_all

lemma java_call_write_started:
  assumes "write_action a" "java_started state node"
  shows "java_started (java_call state a) node"
  using assms
proof (cases a)
  case (Java_GatewayMetaState_start start_node new_role paths disk)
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
  then obtain start_node new_role paths disk where a_def: "a = Java_GatewayMetaState_start
                                                                   start_node
                                                                   new_role
                                                                   paths
                                                                   disk"
    by (cases a) simp_all
  show ?thesis using assms a_def by (cases "node = start_node") (simp_all add: java_complete_start)
qed

lemma write_target_complete:
  assumes "write_action a" "action_contract initial_configuration state a" "java_started state (action_node a)"
  shows "ahead_ok
             initial_configuration
             (java_messages state)
             (java_disk state (action_node a))
             (java_disk (java_complete state a) (action_node a))
         \<and> disk_wf (java_disk (java_complete state a) (action_node a))"
proof (cases "is_start a")
  case False
  then show ?thesis using write_target[OF assms] by (simp add: java_complete_nonstart)
next
  case True
  then obtain node new_role paths disk where a_def: "a = Java_GatewayMetaState_start
                                                             node
                                                             new_role
                                                             paths
                                                             disk"
    by (cases a) simp_all
  then have target: "start_target initial_configuration state node disk" using assms(2) by simp
  have started_node: "java_started state node" using assms(3) a_def by simp
  have not_coordinating: "new_role \<noteq> Coordinating_Only" using assms(1) a_def by simp
  from target started_node have "ahead_ok
                                     initial_configuration
                                     (java_messages state)
                                     (java_disk state node)
                                     disk"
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
  then obtain node new_role paths disk where a_def: "a = Java_GatewayMetaState_start
                                                             node
                                                             new_role
                                                             paths
                                                             disk"
    by (cases a) simp_all
  have alive: "\<not> java_decommissioned state node" using assms(3) a_def by simp
  show ?thesis using copies_ok_complete[OF assms(2)[unfolded a_def] alive] a_def by simp
qed

lemma copies_ok_write_path:
  assumes "write_action action" "action_contract initial_configuration state action"
  shows "copies_ok initial_configuration (java_call state (Java_Writer_completeCommit action path))"
proof -
  let ?node = "action_node action"
  let ?target = "java_disk (java_complete state action) ?node"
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
                        (java_with_copies ?returned ?node ((java_copies ?returned ?node)(path := Some (java_disk ?returned ?node))))
                        ?node
                        recorded"
        using complete_commit_last[OF writer pending nf pa last] by simp
      have "copies_ok initial_configuration ?returned"
        using copies_ok_write_complete[OF assms(1,2) started] by simp
      moreover have "java_started ?returned ?node"
        using java_complete_write_started[OF assms(1) started started] by simp
      ultimately show ?thesis unfolding call copies_ok_with_recorded by (rule copies_ok_patch_persisted)
    next
      case more: False
      have target: "ahead_ok initial_configuration (java_messages state) (java_disk state ?node) ?target"
        using write_target_complete[OF assms(1,2) started] by blast
      have call: "java_call state (Java_Writer_completeCommit action path)
                  = java_with_write
                      (java_with_copies state ?node ((java_copies state ?node)(path := Some ?target)))
                      ?node (Some (action, ?target)) (java_remaining state ?node - {path}) False"
        using complete_commit_more[OF writer pending nf pa more] by simp
      show ?thesis unfolding call using copies_ok_write_one[OF copies started target] by simp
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
      case (Java_GatewayMetaState_start node new_role paths disk)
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
  \<^bold>\<open>The recorded paths are preserved by every call.\<close> A call that is not a step of a write or a start leaves the disk that
  the node persisted as it was: the calls that write are made in the steps of a write, so a direct call of one is a call that
  does not change the disk (the caller contract says so), and the other calls do not change what \<open>disk_of\<close> says.
\<close>

lemma put_disk_unchanged:
  assumes role: "node_role mem = node_role (java_memory state node)"
  assumes disk: "node_role (java_memory state node) = Master_Eligible \<Longrightarrow> disk_of mem = disk_of (java_memory state node)"
  shows "java_disk (java_put state node cond mem msgs) node = java_disk state node"
proof (rule java_put_target[where predicate = "\<lambda>disk. disk = java_disk state node"])
  assume "java_started state node" "cond" "node_role mem = Master_Eligible"
  then show "disk_of mem = java_disk state node" using master_disk_eq role disk by simp
qed simp

lemma recorded_ok_plain_call:
  assumes nonstep: "\<not> write_step action" "\<not> is_start action" "\<And>node. action \<noteq> Java_Decommission node"
  assumes disk: "java_disk (java_call state action) (action_node action) = java_disk state (action_node action)"
  shows "recorded_ok (java_call state action)"
  by (rule recorded_ok_plain[OF recorded plain_shape_call[OF nonstep] disk])

lemma recorded_ok_direct_write:
  assumes wa: "write_action action"
  assumes contract: "caller_contract initial_configuration state action"
  assumes nonstep: "\<not> write_step action" "\<not> is_start action"
  shows "recorded_ok (java_call state action)"
proof -
  have not_decommission: "\<And>node. action \<noteq> Java_Decommission node" using wa by auto
  have "\<not> (write_action action
           \<and> (node_role (java_memory (java_call state action) (action_node action)) = Master_Eligible
              \<or> java_disk (java_call state action) (action_node action) \<noteq> java_disk state (action_node action)))"
    using contract nonstep by (cases action) (simp_all del: java_call.simps)
  then have "java_disk (java_call state action) (action_node action) = java_disk state (action_node action)"
    using wa by blast
  then show ?thesis by (rule recorded_ok_plain_call[OF nonstep(1,2) not_decommission])
qed

lemma java_complete_other:
  assumes wa: "write_action a" and other: "other \<noteq> action_node a"
  shows "java_node (java_complete state a) other = java_node state other"
proof (cases "is_start a")
  case True
  then obtain node new_role paths disk where a_def: "a = Java_GatewayMetaState_start
                                                             node
                                                             new_role
                                                             paths
                                                             disk"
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
  then obtain node new_role paths disk where a_def: "a = Java_GatewayMetaState_start
                                                             node
                                                             new_role
                                                             paths
                                                             disk"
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
  let ?target = "java_disk (java_complete state action) ?node"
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
    have target: "ahead_ok initial_configuration (java_messages state) (java_disk state ?node) ?target"
      using write_target_complete[OF wa(1,2) started] by blast
    note rank_target = ahead_ok_rank_term(1)[OF target]
    note term_target = ahead_ok_rank_term(2)[OF target]
    have old_active: "java_active state ?node \<noteq> {}"
      and old_holds: "recorded_holds
                          (java_copies state ?node)
                          (java_recorded state ?node)
                          (java_disk state ?node)"
      and old_disk_above: "\<not> on_disk_state_order (java_disk state ?node) < on_disk_state_order no_on_disk_state"
      and old_copies_above: "\<And>other_path copy. java_copies state ?node other_path = Some copy \<Longrightarrow>
                               \<not> on_disk_state_order copy < on_disk_state_order no_on_disk_state"
      using recorded started unfolding recorded_ok_def by blast+
    have target_above: "\<not> on_disk_state_order ?target < on_disk_state_order no_on_disk_state"
      using old_disk_above rank_target by auto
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
        using writer pending stored nf unfolding writer_target_ok_def writer_target_at_def by blast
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
                    (java_disk (java_with_recorded
                                    (java_with_copies (java_with_write ?completed ?node None {} False) ?node new_copies)
                                    ?node
                                    written) other)
              \<and> \<not> on_disk_state_order (java_disk (java_with_recorded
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
                               \<and> disk_term ?target \<le> disk_term copy)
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
                  = java_with_write
                      (java_with_copies state ?node ?new_copies)
                      ?node (Some (action, ?target)) (java_remaining state ?node - {path}) False"
        using complete_commit_more[OF writer pending nf pa more] by simp
      show ?thesis unfolding call recorded_ok_def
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
                    (java_disk (java_with_write (java_with_copies state ?node ?new_copies)
                                    ?node (Some (action, ?target)) (java_remaining state ?node - {path}) False) other)
              \<and> \<not> on_disk_state_order (java_disk (java_with_write (java_with_copies state ?node ?new_copies)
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
          have "recorded_holds ?new_copies (java_recorded state ?node) (java_disk state ?node)"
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
          ultimately show ?thesis using True started old_active old_disk_above by simp
        next
          case False
          then show ?thesis using recorded other_started_before unfolding recorded_ok_def by simp
        qed
      qed
    qed
  qed
qed

lemma put_unchanged_ok:
  assumes eq: "new_state = java_put state node cond mem msgs"
  assumes role: "node_role mem = node_role (java_memory state node)"
  assumes disk: "node_role (java_memory state node) = Master_Eligible \<Longrightarrow> disk_of mem = disk_of (java_memory state node)"
  shows "recorded_ok new_state"
proof (rule recorded_ok_plain[OF recorded _ _, of _ node])
  show "plain_shape state new_state node" unfolding eq by (rule plain_shape_put)
  show "java_disk new_state node = java_disk state node"
    unfolding eq by (rule put_disk_unchanged[OF role disk])
qed

lemma recorded_ok_join:
  "recorded_ok (java_call state (Java_CoordinationState_handleJoin
                                     voter
                                     voter_role
                                     candidate
                                     join_term
                                     voter_position))"
  unfolding java_call.simps Let_def
  by (rule put_unchanged_ok[OF refl]) (simp_all add: disk_of_def)

lemma recorded_ok_client_value:
  "recorded_ok (java_call state (Java_CoordinationState_handleClientValue
                                     leader
                                     new_term
                                     version
                                     new_value
                                     new_config
                                     previous_config))"
  unfolding java_call.simps Let_def
  by (rule put_unchanged_ok[OF refl]) (simp_all add: disk_of_def)

lemma recorded_ok_publish_response:
  "recorded_ok (java_call state (Java_CoordinationState_handlePublishResponse
                                     voter
                                     voter_role
                                     leader
                                     position))"
  unfolding java_call.simps Let_def
  by (rule put_unchanged_ok[OF refl]) (simp_all add: disk_of_def)

lemma recorded_ok_claim: "recorded_ok (java_call state (Java_AsyncPersistedState_doRun_claim node))"
  unfolding java_call.simps Let_def
  by (rule put_unchanged_ok[OF refl]) (simp_all add: disk_of_def)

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
      case (Java_GatewayMetaState_start node new_role paths disk)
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
                                                              disk"
          and paths: "paths \<noteq> {}" by simp_all
        have unstarted_read: "\<not> java_started state node \<Longrightarrow> disk = no_on_disk_state"
          using target unfolding start_target_def by blast
        show ?thesis
          using recorded_ok_start[OF recorded paths unstarted_read role] alive Java_GatewayMetaState_start by simp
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
        show ?thesis unfolding call by (rule recorded_ok_to_starting[OF recorded started_node])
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
  \<^bold>\<open>The target of a write is the disk that the call returns, in every reachable state.\<close> A call that does not write, which the
  contract allows only on a node that is not making a write, or on a worker that is writing, does not change the disk that the
  node persisted (\<open>plain_call_disk\<close>). A write of a master-eligible node is made in the steps, and the node does nothing else,
  so what the call computes does not change until it returns. A worker writes what it has claimed, which no other call
  of the node changes (\<open>worker_plain_conflict\<close>, \<open>plain_call_fields\<close>). The steps store the target in the
  first step and keep it.
\<close>

lemma plain_call_disk:
  assumes contract: "java_call state action \<noteq> state \<longrightarrow> caller_contract
                                                          initial_configuration
                                                          state
                                                          action"
  assumes nonstep: "\<not> write_step action" "\<not> is_start action" "\<And>node. action \<noteq> Java_Decommission node"
  shows "java_disk (java_call state action) (action_node action) = java_disk state (action_node action)"
proof (cases "java_call state action = state")
  case True
  then show ?thesis by simp
next
  case False
  with contract have cc: "caller_contract initial_configuration state action" by simp
  show ?thesis
  proof (cases "write_action action")
    case True
    have "\<not> (write_action action
             \<and> (node_role (java_memory (java_call state action) (action_node action)) = Master_Eligible
                \<or> java_disk (java_call state action) (action_node action) \<noteq> java_disk state (action_node action)))"
      using cc nonstep by (cases action) (simp_all del: java_call.simps)
    then show ?thesis using True by blast
  next
    case nonwrite: False
    show ?thesis
    proof (cases action)
      case (Java_CoordinationState_handleJoin voter voter_role candidate join_term voter_position)
      show ?thesis
        unfolding Java_CoordinationState_handleJoin java_call.simps action_node.simps Let_def
        by (rule put_disk_unchanged) (simp_all add: disk_of_def)
    next
      case (Java_CoordinationState_handleClientValue leader new_term version new_value new_config previous_config)
      show ?thesis
        unfolding Java_CoordinationState_handleClientValue java_call.simps action_node.simps Let_def
        by (rule put_disk_unchanged) (simp_all add: disk_of_def)
    next
      case (Java_CoordinationState_handlePublishResponse voter voter_role leader position)
      show ?thesis
        unfolding Java_CoordinationState_handlePublishResponse java_call.simps action_node.simps Let_def
        by (rule put_disk_unchanged) (simp_all add: disk_of_def)
    next
      case (Java_AsyncPersistedState_doRun_claim node)
      show ?thesis
        unfolding Java_AsyncPersistedState_doRun_claim java_call.simps action_node.simps Let_def
        by (rule put_disk_unchanged) (simp_all add: disk_of_def)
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
                   target = java_disk (java_complete (java_call state action) pending_action) node
                   \<and> (worker_action pending_action \<longrightarrow> target \<noteq> java_disk (java_call state action) node))"
        proof (intro impI)
          assume pend: "java_pending (java_call state action) node = Some pending_action
                        \<and> java_target (java_call state action) node = Some target"
          show "write_action pending_action
                \<and> action_node pending_action = node
                \<and> (\<not> java_failed (java_call state action) node \<longrightarrow>
                     target = java_disk (java_complete (java_call state action) pending_action) node
                     \<and> (worker_action pending_action \<longrightarrow> target \<noteq> java_disk (java_call state action) node))"
          proof (cases "write_step action")
            case nonstep: False
            show ?thesis
            proof (cases "is_start action")
              case True
              then obtain start_node new_role paths disk where act: "action = Java_GatewayMetaState_start
                                                                                  start_node
                                                                                  new_role
                                                                                  paths
                                                                                  disk"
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
                then obtain new_disk new_memory new_messages
                  where run: "java_running state node"
                    and eq: "java_call state action = (java_set state node new_disk new_memory)\<lparr>java_messages := new_messages\<rparr>"
                  using changed same unfolding plain_shape_def by blast
                have s_pend: "java_pending state node = Some pending_action
                              \<and> java_target state node = Some target"
                  using pend eq by simp
                have failed_eq: "java_failed (java_call state action) node = java_failed state node"
                  using eq by simp
                from old s_pend have old_write: "write_action pending_action" "action_node pending_action = node"
                  and old_target: "\<not> java_failed state node \<Longrightarrow>
                                     target = java_disk (java_complete state pending_action) node
                                     \<and> (worker_action pending_action \<longrightarrow> target \<noteq> java_disk state node)"
                  unfolding writer_target_at_def by blast+
                have last: "\<not> java_failed (java_call state action) node \<Longrightarrow>
                              target = java_disk (java_complete (java_call state action) pending_action) node
                              \<and> (worker_action pending_action \<longrightarrow> target \<noteq> java_disk (java_call state action) node)"
                proof -
                  assume nf': "\<not> java_failed (java_call state action) node"
                  then have nf: "\<not> java_failed state node" using failed_eq by simp
                  have worker: "worker_action pending_action"
                    using caller_contract_plain[OF nonstep nonstart cc] s_pend nf same by auto
                  have not_start: "\<not> is_start pending_action" using worker by (cases pending_action) simp_all
                  have t_eq: "target = java_disk (java_complete state pending_action) node"
                    using old_target[OF nf] by blast
                  have t_ne: "target \<noteq> java_disk state node" using old_target[OF nf] worker by blast
                  have t_call: "target = java_disk (java_call state pending_action) node"
                    using t_eq not_start by (simp add: java_complete_nonstart)
                  have disk_same: "java_disk (java_call state action) node = java_disk state node"
                    using plain_call_disk[OF contract nonstep nonstart not_decommission] same by simp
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
                  have "java_disk (java_call state pending_action) node
                        = java_disk (java_call (java_call state action) pending_action) node"
                    by (rule java_call_worker_disk_local[OF worker old_write(2) running])
                       (use fields disk_same in simp_all)
                  then have "target = java_disk (java_complete (java_call state action) pending_action) node"
                    using t_call not_start by (simp add: java_complete_nonstart)
                  then show "target = java_disk (java_complete (java_call state action) pending_action) node
                             \<and> (worker_action pending_action \<longrightarrow> target \<noteq> java_disk (java_call state action) node)"
                    using t_ne disk_same by simp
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
                assume ns: "\<not> is_start inner" and wa: "write_action inner"
                  and started: "java_started state (action_node inner)"
                  and guard: "node_role (java_memory (java_call state inner) (action_node inner)) \<noteq> Master_Eligible
                              \<longrightarrow> java_disk (java_call state inner) (action_node inner) \<noteq> java_disk state (action_node inner)"
                  and callne: "java_call state inner \<noteq> state"
                  and call_eq: "java_call state (Java_Writer_prepareCommit inner)
                                = java_with_write
                                      state
                                      (action_node inner)
                                      (Some (inner, java_disk (java_call state inner) (action_node inner)))
                                      (writer_paths state inner)
                                      False"
                have call_eq': "java_call state action
                                = java_with_write
                                      state
                                      node
                                      (Some (inner, java_disk (java_call state inner) node))
                                      (writer_paths state inner)
                                      False"
                  using call_eq n_eq Java_Writer_prepareCommit by simp
                have started': "java_started state node" using started n_eq by simp
                have P: "java_pending (java_call state action) node = Some inner
                         \<and> java_target (java_call state action) node = Some (java_disk (java_call state inner) node)"
                  using call_eq' started' by simp
                have pa: "pending_action = inner" using pend P by simp
                have tg: "target = java_disk (java_call state inner) node" using pend P by (metis option.inject)
                have local: "java_disk (java_complete state inner) node
                             = java_disk (java_complete (java_call state action) inner) node"
                  by (rule java_complete_disk_local[OF wa n_eq[symmetric]])
                     (use call_eq' started' in simp_all)
                have disk_same: "java_disk (java_call state action) node = java_disk state node"
                  using call_eq' by simp
                have nf: "\<not> java_failed (java_call state action) node \<Longrightarrow>
                            target = java_disk (java_complete (java_call state action) pending_action) node
                            \<and> (worker_action pending_action \<longrightarrow> target \<noteq> java_disk (java_call state action) node)"
                proof -
                  have eq1: "target = java_disk (java_complete (java_call state action) pending_action) node"
                    using local tg pa ns by (simp add: java_complete_nonstart)
                  have "worker_action pending_action \<longrightarrow> target \<noteq> java_disk (java_call state action) node"
                  proof
                    assume worker: "worker_action pending_action"
                    have "node_role (java_memory (java_call state inner) (action_node inner)) \<noteq> Master_Eligible"
                      by (rule worker_call_not_master[OF _ callne]) (use worker pa in simp)
                    with guard have "java_disk (java_call state inner) (action_node inner)
                                     \<noteq> java_disk state (action_node inner)" by blast
                    then show "target \<noteq> java_disk (java_call state action) node"
                      using tg disk_same n_eq by simp
                  qed
                  with eq1 show "target = java_disk (java_complete (java_call state action) pending_action) node
                                 \<and> (worker_action pending_action \<longrightarrow> target \<noteq> java_disk (java_call state action) node)"
                    by blast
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
                  "java_target (java_call state action) node = Some (start_disk inner)"
                  "java_failed (java_call state action) node = False"
                  using java_to_starting_same[OF started', of inner "writer_paths state inner"] call_eq' by simp_all
                have pa: "pending_action = inner" using pend same_fields by simp
                have tg: "target = start_disk inner" using pend same_fields by (metis option.inject)
                obtain start_node new_role paths disk where inner_def: "inner = Java_GatewayMetaState_start
                                                                                    start_node
                                                                                    new_role
                                                                                    paths
                                                                                    disk"
                  using st by (cases inner) simp_all
                have not_coordinating: "new_role \<noteq> Coordinating_Only" using wa inner_def by simp
                have "java_disk (java_complete (java_call state action) inner) node = disk"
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
                  and old_target: "stored = java_disk (java_complete state inner) (action_node inner)"
                  and old_worker: "worker_action inner \<longrightarrow> stored \<noteq> java_disk state (action_node inner)"
                  unfolding writer_target_at_def by blast+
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
                                 = java_with_write
                                       (java_with_copies
                                            state
                                            (action_node inner)
                                            ((java_copies state (action_node inner))
                                             (path \<mapsto> java_disk (java_complete state inner) (action_node inner))))
                                       (action_node inner)
                                       (Some (inner, java_disk (java_complete state inner) (action_node inner)))
                                       (java_remaining state (action_node inner) - {path})
                                       False"
                    using complete_commit_more[OF writer pending nf path_in not_last] Java_Writer_completeCommit by simp
                  have started: "java_started state (action_node inner)"
                    by (rule java_pending_started) (simp add: pending)
                  have P: "java_pending (java_call state action) node = Some inner
                           \<and> java_target (java_call state action) node
                             = Some (java_disk (java_complete state inner) node)"
                    using call_eq started n_eq by simp
                  have pa: "pending_action = inner" using pend P by simp
                  have tg: "target = java_disk (java_complete state inner) node" using pend P by (metis option.inject)
                  have local: "java_disk (java_complete state inner) node
                               = java_disk (java_complete (java_call state action) inner) node"
                    by (rule java_complete_disk_local[OF old_write n_eq[symmetric]])
                       (use call_eq n_eq started in simp_all)
                  have disk_same: "java_disk (java_call state action) node = java_disk state node"
                    using call_eq by simp
                  have stored_eq: "stored = target" using tg old_target n_eq by simp
                  show ?thesis
                    using pa tg local old_write old_worker disk_same n_eq stored_eq by auto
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
              then obtain start_node new_role paths disk where act: "action = Java_GatewayMetaState_start
                                                                                  start_node
                                                                                  new_role
                                                                                  paths
                                                                                  disk"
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
                then obtain new_disk new_memory new_messages
                  where eq: "java_call state action = (java_set state node new_disk new_memory)\<lparr>java_messages := new_messages\<rparr>"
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
                assume ns: "\<not> is_start inner" and wa: "write_action inner"
                  and started: "java_started state (action_node inner)"
                  and call_eq: "java_call state (Java_Writer_prepareCommit inner)
                                = java_with_write
                                      state
                                      (action_node inner)
                                      (Some (inner, java_disk (java_call state inner) (action_node inner)))
                                      (writer_paths state inner)
                                      False"
                have call_eq': "java_call state action
                                = java_with_write
                                      state
                                      node
                                      (Some (inner, java_disk (java_call state inner) node))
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
                have stored_eq: "stored = java_disk (java_complete state inner) (action_node inner)"
                  using writer pending stored nf unfolding writer_target_ok_def writer_target_at_def by blast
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
                                 = java_with_write
                                       (java_with_copies
                                            state
                                            (action_node inner)
                                            ((java_copies state (action_node inner))
                                             (path \<mapsto> java_disk (java_complete state inner) (action_node inner))))
                                       (action_node inner)
                                       (Some (inner, java_disk (java_complete state inner) (action_node inner)))
                                       (java_remaining state (action_node inner) - {path})
                                       False"
                    using complete_commit_more[OF writer pending nf path_in not_last] Java_Writer_completeCommit by simp
                  have started: "java_started state (action_node inner)"
                    by (rule java_pending_started) (simp add: pending)
                  have P: "java_pending (java_call state action) node = Some inner
                           \<and> java_target (java_call state action) node
                             = Some (java_disk (java_complete state inner) node)"
                    using call_eq started n_eq by simp
                  have pa: "pending_action = inner" using pend P by simp
                  have tg: "target = java_disk (java_complete state inner) node" using pend P by (metis option.inject)
                  have paths: "writer_paths (java_call state action) inner = writer_paths state inner"
                    by (rule writer_paths_same) (use call_eq n_eq in simp)
                  have fields: "java_remaining (java_call state action) node = java_remaining state node - {path}"
                    "java_copies (java_call state action) node
                     = (java_copies state node)(path \<mapsto> java_disk (java_complete state inner) node)"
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
  then obtain node new_role paths disk where a_def: "a = Java_GatewayMetaState_start
                                                             node
                                                             new_role
                                                             paths
                                                             disk"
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
        plain_call_disk[OF contract nonstep] plain_call_role[OF nonstep]])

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
      show ?thesis
        using complete_commit_more[OF writer pending nf pa more] derived_ok_write_more[OF derived pending pa more]
        by simp
    next
      case last: True
      let ?completed = "java_complete state action"
      let ?target = "java_disk ?completed ?node"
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
        using writer pending stored nf unfolding writer_target_ok_def writer_target_at_def by blast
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
      have holds: "\<And>other_path. other_path \<in> written \<Longrightarrow> path_disk new_copies other_path = ?target"
      proof -
        fix other_path
        assume in_written: "other_path \<in> written"
        show "path_disk new_copies other_path = ?target"
        proof (cases "other_path = path")
          case True
          then show ?thesis by (simp add: new_copies_def path_disk_def)
        next
          case False
          then have "other_path \<notin> java_remaining state ?node" using last by simp
          from prog_hold[OF in_written[unfolded written_def] this] False
          show ?thesis by (simp add: new_copies_def completed_copies path_disk_def)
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
      then obtain node new_role paths disk where action_def:
        "action = Java_GatewayMetaState_start node new_role paths disk"
        by (cases action) simp_all
      show ?thesis
      proof (cases "java_decommissioned state node")
        case True
        then show ?thesis using action_def derived by simp
      next
        case alive: False
        from cc action_def have role: "new_role = Coordinating_Only \<or> \<not> java_started state node"
          by (simp del: java_call.simps)
        from ac action_def have target: "start_target initial_configuration state node disk"
          and paths: "paths \<noteq> {}" by simp_all
        have unstarted_read: "\<not> java_started state node \<Longrightarrow> disk = no_on_disk_state"
          using target unfolding start_target_def by blast
        have call: "java_call state action
                    = java_start
                          state
                          node
                          (if new_role = Coordinating_Only then java_disk state node else disk)
                          ((memory_of_disk new_role disk)\<lparr>ephemeral_id := Suc (java_ephemeral_id state node)\<rparr>)
                          paths
                          (if new_role = Coordinating_Only then java_recorded state node else paths)"
          using alive action_def by simp
        show ?thesis
          unfolding call
        proof (rule derived_ok_java_start[OF derived])
          assume "node_role ((memory_of_disk new_role disk)\<lparr>ephemeral_id := Suc (java_ephemeral_id state node)\<rparr>)
                  \<noteq> Coordinating_Only"
          then have "new_role \<noteq> Coordinating_Only" by (simp add: memory_of_disk_def)
          with role have unstarted: "\<not> java_started state node" by simp
          show "(if new_role = Coordinating_Only then java_recorded state node else paths) = paths
                \<and> paths \<noteq> {}
                \<and> \<not> java_started state node
                \<and> (if new_role = Coordinating_Only then java_disk state node else disk) = no_on_disk_state"
            using \<open>new_role \<noteq> Coordinating_Only\<close> paths unstarted unstarted_read[OF unstarted] by simp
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
  let ?target = "java_disk (java_complete state action) ?node"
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
    have target: "ahead_ok initial_configuration (java_messages state) (java_disk state ?node) ?target"
      and target_wf: "disk_wf ?target"
      using write_target_complete[OF wa(1,2) started] by blast+
    have target_ok: "stale_copy_ok (java_messages state) ?target"
      unfolding stale_copy_ok_def
    proof (intro impI conjI)
      assume stale_target: "disk_accepted_configuration ?target = stale_config"
      show "claim_pair (java_messages state) (disk_position ?target) (disk_value ?target)"
        by (rule ahead_any_stale_claim[OF nonstale ahead_ok_ahead_any[OF target] stale_target held[OF started]])
      show "disk_wf ?target" by (rule target_wf)
    qed
    have messages_mono: "java_messages state \<subseteq> java_messages (java_call state (Java_Writer_completeCommit action path))"
      by (rule call_messages_mono)
    show ?thesis
    proof (cases "java_remaining state ?node = {path}")
      case more: False
      have call: "java_call state (Java_Writer_completeCommit action path)
                  = java_with_write
                      (java_with_copies state ?node ((java_copies state ?node)(path := Some ?target)))
                      ?node (Some (action, ?target)) (java_remaining state ?node - {path}) False"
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
                        (java_with_copies ?returned ?node ((java_copies ?returned ?node)(path := Some (java_disk ?returned ?node))))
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

end

end
