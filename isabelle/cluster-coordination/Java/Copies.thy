theory Copies
  imports Link "../Client/Values"
begin

section \<open>Every path holds a legitimate copy\<close>

text \<open>
  \<open>copies_ok\<close> (see \<open>Model\<close>) says that every copy on a path of a node is strictly earlier than the disk that the
  node acknowledged, or ahead of it in a way that a write of the node could have left. This theory shows that it is
  preserved by every call that respects the caller contract, given the link to the abstract state, and that the values
  of the nodes are published. A call changes the disk that a node acknowledges only by a legitimate step
  (\<open>disk_step\<close>), and then every copy that was legitimate is still legitimate (\<open>ahead_trans\<close>). The copies that a call
  writes to the paths are the new disk, or for the steps of a write the disk that the write is making, which is a
  legitimate step from the acknowledged disk.
\<close>

lemma ahead_base_mono:
  assumes "ahead_base initial_configuration messages acked base" "messages \<subseteq> more_messages"
  shows "ahead_base initial_configuration more_messages acked base"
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
  case (stale_tie other_position other_value)
  have mem: "claim_pair more_messages other_position other_value" using stale_tie(4) assms(2) by (rule claim_pair_mono)
  show ?thesis unfolding ahead_base_def
    by (rule disjI2, rule disjI2, rule disjI2, rule disjI2)
       (use stale_tie mem in \<open>auto intro!: exI[where x = other_position] exI[where x = other_value]\<close>)
qed

lemma ahead_any_mono:
  assumes "ahead_any initial_configuration messages acked copy" "messages \<subseteq> more_messages"
  shows "ahead_any initial_configuration more_messages acked copy"
  using assms unfolding ahead_any_def by (blast intro: ahead_base_mono)

lemma ahead_ok_mono:
  assumes "ahead_ok initial_configuration messages acked copy" "messages \<subseteq> more_messages"
  shows "ahead_ok initial_configuration more_messages acked copy"
  using assms unfolding ahead_ok_def by (blast intro: ahead_base_mono)

lemma disk_step_mono:
  assumes "disk_step initial_configuration messages acked next_disk" "messages \<subseteq> more_messages"
  shows "disk_step initial_configuration more_messages acked next_disk"
  using assms unfolding disk_step_def by (blast intro: ahead_ok_mono)

lemma ahead_ok_ahead_any:
  assumes "ahead_ok initial_configuration messages acked copy"
  shows "ahead_any initial_configuration messages acked copy"
  using assms unfolding ahead_ok_def ahead_any_def by blast

lemma disk_wf_term[simp]: "disk_wf (disk\<lparr>disk_term := new_term\<rparr>) = disk_wf disk"
  by (simp add: disk_wf_def)

lemma disk_wf_ahead_base:
  assumes "disk_wf acked" "ahead_base initial_configuration messages acked base"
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
  then show ?thesis unfolding disk_wf_def by simp
next
  case bootstrap
  then show ?thesis unfolding disk_wf_def by simp
next
  case (stale_tie other_position other_value)
  then show ?thesis using assms(1) unfolding disk_wf_def by simp
qed

lemma disk_wf_disk_step:
  assumes "disk_wf acked" "disk_step initial_configuration messages acked next_disk"
  shows "disk_wf next_disk"
proof -
  from assms(2) show ?thesis unfolding disk_step_def
  proof
    assume "ahead_ok initial_configuration messages acked next_disk"
    then obtain base later where "ahead_base initial_configuration messages acked base"
      and "next_disk = base\<lparr>disk_term := later\<rparr>" unfolding ahead_ok_def by blast
    with assms(1) show ?thesis by (auto dest: disk_wf_ahead_base)
  next
    assume "stale_step acked next_disk"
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

lemma copies_ok_patch_acked:
  assumes "copies_ok initial_configuration state"
  shows "copies_ok initial_configuration
           (java_with_copies
                state
                node
                ((java_copies state node)(path := Some (java_disk state node))))"
proof (cases "java_started state node")
  case started: True
  show ?thesis using assms unfolding copies_ok_def
  proof (intro conjI allI impI)
    fix other assume "java_started
                        (java_with_copies
                             state
                             node
                             ((java_copies state node)(path := Some (java_disk state node)))) other"
    then show "disk_wf (java_disk (java_with_copies
                                       state
                                       node
                                       ((java_copies state node)(path := Some (java_disk state node)))) other)"
      using assms unfolding copies_ok_def by auto
  next
    fix other other_path copy
    assume old: "(\<forall>n. java_started state n \<longrightarrow> disk_wf (java_disk state n))
                 \<and> (\<forall>n p c. java_copies state n p = Some c \<longrightarrow>
                       disk_rank c < disk_rank (java_disk state n)
                       \<or> ahead_any initial_configuration (java_messages state) (java_disk state n) c)"
      and copy: "java_copies
                     (java_with_copies
                          state
                          node
                          ((java_copies state node)(path := Some (java_disk state node))))
                     other
                     other_path
                 =
                  Some copy"
    show "disk_rank copy < disk_rank (java_disk (java_with_copies
                                                     state
                                                     node
                                                     ((java_copies state node)(path := Some (java_disk state node)))) other)
          \<or> ahead_any
                initial_configuration
                (java_messages (java_with_copies
                                    state
                                    node
                                    ((java_copies state node)(path := Some (java_disk state node)))))
                (java_disk (java_with_copies
                                state
                                node
                                ((java_copies state node)(path := Some (java_disk state node)))) other)
                copy"
    proof (cases "other = node \<and> other_path = path")
      case True
      then have "copy = java_disk state node" using copy started by simp
      then show ?thesis using True by (auto intro: ahead_any_same[where later = "disk_term (java_disk state node)"])
    next
      case False
      then show ?thesis
      proof (cases "other = node")
        case other: True
        with False have "other_path \<noteq> path" by simp
        then show ?thesis using copy other started old by simp
      next
        case other: False
        then show ?thesis using copy old by simp
      qed
    qed
  qed
next
  case False
  then have "java_with_copies
                 state
                 node
                 ((java_copies state node)(path := Some (java_disk state node)))
             =
              state"
    by (cases "java_node state node")
       (auto simp: java_with_copies_def java_started_def java_copies_def fun_upd_idem_iff)
  then show ?thesis using assms by simp
qed

lemma unstarted_copies: "\<not> java_started state node \<Longrightarrow> java_copies state node path = None"
  by (cases "java_node state node") (simp_all add: java_copies_def java_started_def)

locale copies_state = simulation +
  assumes copies: "copies_ok initial_configuration state"
  assumes published: "values_published state"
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
  shows "disk_rank copy < disk_rank (java_disk state node)
         \<or> ahead_any initial_configuration (java_messages state) (java_disk state node) copy"
  using copies assms unfolding copies_ok_def by blast

text \<open>
  The state after a call in which one node acknowledges a new disk, and the paths of the node in \<open>active\<close> are written with
  it. Everything else is as it was, except that there may be more messages.
\<close>

lemma copies_ok_next:
  assumes messages: "java_messages state \<subseteq> java_messages next_state"
  assumes others: "\<And>other. other \<noteq> node \<Longrightarrow>
      java_copies next_state other = java_copies state other
      \<and> java_disk next_state other = java_disk state other
      \<and> java_started next_state other = java_started state other"
  assumes started_next: "java_started next_state node"
  assumes disk_next: "java_disk next_state node = next_disk"
  assumes copies_next: "java_copies next_state node
                        = write_paths (java_copies state node) active next_disk"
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
  fix other path copy
  assume copy: "java_copies next_state other path = Some copy"
  show "disk_rank copy < disk_rank (java_disk next_state other)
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
    show ?thesis
    proof (cases "path \<in> active")
      case True
      then have "copy = next_disk" using copy copies_next node_eq by (simp add: write_paths_def)
      then have "ahead_any initial_configuration (java_messages next_state) next_disk copy"
        by (intro ahead_any_same[where later = "disk_term next_disk"]) simp
      then show ?thesis using disk_next node_eq by simp
    next
      case False
      then have old: "java_copies state node path = Some copy"
        using copy copies_next node_eq by (simp add: write_paths_def)
      then have started: "java_started state node" using unstarted_copies by fastforce
      from copy_legit[OF old] have legit:
        "disk_rank copy < disk_rank (java_disk state node)
         \<or> ahead_any initial_configuration (java_messages state) (java_disk state node) copy" .
      from step[OF started] show ?thesis
      proof
        assume "next_disk = java_disk state node"
        with legit show ?thesis using disk_next node_eq ahead_any_mono[OF _ messages] by auto
      next
        assume "disk_step
                    initial_configuration
                    (java_messages state)
                    (java_disk state node)
                    next_disk"
        from ahead_trans[OF unique boot nonstale held[OF started] this legit]
        show ?thesis using disk_next node_eq ahead_any_mono[OF _ messages] by auto
      qed
    qed
  qed
qed


text \<open>
  Calls that change the state of one node, and so possibly the disk that it acknowledges, leave the paths of the node as
  \<open>copies_ok_next\<close> says.
\<close>

lemma write_paths_empty[simp]: "write_paths store {} disk = store"
  by (rule ext) (simp add: write_paths_def)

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
  unfolding disk_step_def by (blast intro: ahead_ok_acked)

lemma disk_step_ahead_ok: "ahead_ok initial_configuration messages acked next_disk \<Longrightarrow>
    disk_step initial_configuration messages acked next_disk"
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
  shows "copies_ok initial_configuration new_state"
proof (cases "java_started state node \<and> cond")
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
  show ?thesis using step[OF started] unfolding next_disk_def[symmetric] put
    by (intro copies_ok_next[where node = node and next_disk = next_disk
                               and active = "if next_disk = java_disk state node then {} else java_active state node"])
       (auto split: if_splits)
qed

lemma copies_ok_persist:
  assumes eq: "new_state = java_persist state node cond mem next_disk"
  assumes step: "java_started state node \<Longrightarrow> cond \<Longrightarrow>
    (next_disk = java_disk state node
     \<or> disk_step initial_configuration (java_messages state) (java_disk state node) next_disk)
    \<and> disk_wf next_disk"
  shows "copies_ok initial_configuration new_state"
proof (cases "java_started state node \<and> cond")
  case False
  have "java_persist state node cond mem next_disk = state" using False by (auto simp: java_persist_def)
  with eq have "new_state = state" by simp
  then show ?thesis using copies by simp
next
  case True
  then have started: "java_started state node" and cond: cond by simp_all
  have persist: "new_state = java_set state node next_disk mem"
    using True eq by (simp add: java_persist_def)
  show ?thesis using step[OF started cond] unfolding persist
    by (intro copies_ok_next[where node = node and next_disk = next_disk
                               and active = "if next_disk = java_disk state node then {} else java_active state node"])
       (auto split: if_splits)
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
  acknowledged disk, whatever the role of the node.
\<close>

lemma target_set_initial:
  assumes contract: "action_contract
                         initial_configuration
                         state
                         (Java_Set_Initial_State
                              node
                              initial_position
                              new_value
                              initial_accepted
                              initial_committed)"
  shows "ahead_ok
             initial_configuration
             (java_messages state)
             (java_disk state node)
             (java_disk (java_call state (Java_Set_Initial_State
                                              node
                                              initial_position
                                              new_value
                                              initial_accepted
                                              initial_committed)) node)
         \<and> disk_wf (java_disk (java_call state (Java_Set_Initial_State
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
  have call: "java_call state (Java_Set_Initial_State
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
    moreover have "disk_wf (disk_of ?new_memory)" using facts(4,5) by (simp add: disk_wf_def disk_of_def)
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
      using ahead_ok_acked disk_wf_state by blast
  qed
qed

lemma target_start_join:
  shows "ahead_ok
             initial_configuration
             (java_messages state)
             (java_disk state voter)
             (java_disk (java_call state (Java_Handle_Start_Join voter candidate new_term)) voter)
         \<and> disk_wf (java_disk (java_call state (Java_Handle_Start_Join voter candidate new_term)) voter)"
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
  have "\<exists>messages. java_call state (Java_Handle_Start_Join voter candidate new_term)
                   = java_put state voter (current_term ?voter_state < new_term) ?new_memory messages"
    by (auto simp: Let_def)
  then obtain messages where call: "java_call state (Java_Handle_Start_Join voter candidate new_term)
                                    = java_put state voter (current_term ?voter_state < new_term) ?new_memory messages" by blast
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
    moreover have "disk_wf (disk_of ?new_memory)" using eq disk_wf_state by simp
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
      using ahead_ok_acked disk_wf_state by blast
  qed
qed

lemma target_publish_request:
  assumes contract: "action_contract
                         initial_configuration
                         state
                         (Java_Handle_Publish_Request node request new_value)"
  shows "ahead_ok
             initial_configuration
             (java_messages state)
             (java_disk state node)
             (java_disk (java_call state (Java_Handle_Publish_Request node request new_value)) node)
         \<and> disk_wf (java_disk (java_call state (Java_Handle_Publish_Request node request new_value)) node)"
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
  have "\<exists>messages. java_call state (Java_Handle_Publish_Request node request new_value)
          = java_put state node ?guard ?new_memory messages"
    by (auto simp: Let_def)
  then obtain messages where call: "java_call state (Java_Handle_Publish_Request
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
    have "ahead_ok
              initial_configuration
              (java_messages state)
              (java_disk state node)
              (disk_of ?new_memory)"
      unfolding ahead_ok_def eq
      by (rule exI[of _ ?base], rule exI[of _ "disk_term (java_disk state node)"]) (use base in simp)
    moreover have "disk_wf (disk_of ?new_memory)" using nonstale by (simp add: disk_wf_def disk_of_def)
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
      using ahead_ok_acked disk_wf_state by blast
  qed
qed

lemma target_commit:
  assumes contract: "action_contract
                         initial_configuration
                         state
                         (Java_Handle_Commit node leader position)"
  assumes master: "node_role (java_memory state node) = Master_Eligible"
  shows "ahead_ok
             initial_configuration
             (java_messages state)
             (java_disk state node)
             (java_disk (java_call state (Java_Handle_Commit node leader position)) node)
         \<and> disk_wf (java_disk (java_call state (Java_Handle_Commit node leader position)) node)"
proof -
  let ?memory = "java_memory state node"
  let ?new_memory = "queue_state (?memory\<lparr>last_committed_configuration := last_accepted_configuration ?memory\<rparr>)"
  let ?accepted = "position_term position = current_term ?memory
                   \<and> position = last_accepted_position ?memory"
  from contract have msg: "Commit_Msg leader (address_of state node) position \<in> java_messages state"
    unfolding action_contract.simps Let_def by blast
  have call: "java_call state (Java_Handle_Commit node leader position) = java_put state node ?accepted ?new_memory {}"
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
      then show ?thesis using ahead_ok_acked disk_wf_state by metis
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
      moreover have "disk_wf (disk_of ?new_memory)" unfolding eq by (simp add: disk_wf_def)
      ultimately show ?thesis by blast
    qed
  next
    show "ahead_ok
              initial_configuration
              (java_messages state)
              (java_disk state node)
              (java_disk state node)
          \<and> disk_wf (java_disk state node)"
      using ahead_ok_acked disk_wf_state by blast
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
qed

lemma copies_ok_set_initial:
  assumes contract: "action_contract
                         initial_configuration
                         state
                         (Java_Set_Initial_State
                              node
                              initial_position
                              new_value
                              initial_accepted
                              initial_committed)"
  shows "copies_ok initial_configuration
           (java_call state (Java_Set_Initial_State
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
  show "java_call state (Java_Set_Initial_State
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
  show "(java_disk (java_call state (Java_Set_Initial_State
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
               (java_disk (java_call state (Java_Set_Initial_State
                                                node
                                                initial_position
                                                new_value
                                                initial_accepted
                                                initial_committed)) node))
        \<and> disk_wf (java_disk (java_call state (Java_Set_Initial_State
                                                   node
                                                   initial_position
                                                   new_value
                                                   initial_accepted
                                                   initial_committed)) node)"
    using target_set_initial[OF contract] disk_step_ahead_ok by blast
qed

lemma copies_ok_start_join:
  shows "copies_ok initial_configuration (java_call state (Java_Handle_Start_Join
                                                               voter
                                                               candidate
                                                               new_term))"
proof (rule copies_ok_put[where node = voter])
  show "java_call state (Java_Handle_Start_Join voter candidate new_term)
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
  show "(java_disk (java_call state (Java_Handle_Start_Join voter candidate new_term)) voter = java_disk state voter
         \<or> disk_step
               initial_configuration
               (java_messages state)
               (java_disk state voter)
               (java_disk (java_call state (Java_Handle_Start_Join voter candidate new_term)) voter))
        \<and> disk_wf (java_disk (java_call state (Java_Handle_Start_Join voter candidate new_term)) voter)"
    using target_start_join disk_step_ahead_ok by blast
qed

lemma copies_ok_publish_request:
  assumes contract: "action_contract
                         initial_configuration
                         state
                         (Java_Handle_Publish_Request node request new_value)"
  shows "copies_ok initial_configuration (java_call state (Java_Handle_Publish_Request
                                                               node
                                                               request
                                                               new_value))"
proof -
  have "\<exists>guard memory messages.
          java_call state (Java_Handle_Publish_Request node request new_value)
          = java_put state node guard memory messages"
    by (auto simp: Let_def)
  then obtain guard memory messages where call:
    "java_call state (Java_Handle_Publish_Request node request new_value)
     = java_put state node guard memory messages"
    by blast
  show ?thesis
  proof (rule copies_ok_put[OF call])
    assume "java_started state node"
    show "(java_disk (java_call state (Java_Handle_Publish_Request node request new_value)) node = java_disk state node
           \<or> disk_step
                 initial_configuration
                 (java_messages state)
                 (java_disk state node)
                 (java_disk (java_call state (Java_Handle_Publish_Request node request new_value)) node))
          \<and> disk_wf (java_disk (java_call state (Java_Handle_Publish_Request node request new_value)) node)"
      using target_publish_request[OF contract] disk_step_ahead_ok by blast
  qed
qed

lemma copies_ok_commit:
  assumes contract: "action_contract
                         initial_configuration
                         state
                         (Java_Handle_Commit node leader position)"
  shows "copies_ok initial_configuration (java_call state (Java_Handle_Commit node leader position))"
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
    have call: "java_call state (Java_Handle_Commit node leader position) = java_put state node ?accepted ?new_memory {}"
      using master by (cases "startup_persisted ?memory") (auto simp: Let_def split: prod.splits)
    show ?thesis
    proof (rule copies_ok_put[OF call])
      assume "java_started state node"
      show "(java_disk (java_call state (Java_Handle_Commit node leader position)) node = java_disk state node
             \<or> disk_step
                   initial_configuration
                   (java_messages state)
                   (java_disk state node)
                   (java_disk (java_call state (Java_Handle_Commit node leader position)) node))
            \<and> disk_wf (java_disk (java_call state (Java_Handle_Commit node leader position)) node)"
        using target_commit[OF contract master] disk_step_ahead_ok by blast
    qed
  next
    case nonmaster: False
    show ?thesis
    proof (cases "startup_persisted ?memory")
      case None
      then have "java_call state (Java_Handle_Commit node leader position) = java_put state node ?accepted ?new_memory {}"
        by (simp add: Let_def)
      then show ?thesis using put_unchanged_disk[OF nonmaster] by simp
    next
      case (Some startup)
      then obtain startup_term startup_position where startup: "startup_persisted ?memory = Some (startup_term, startup_position)"
        by (cases startup) simp
      show ?thesis
      proof (cases "node_role ?memory = Coordinating_Only")
        case coordinating: False
        have "java_call state (Java_Handle_Commit node leader position) = java_put state node ?accepted ?new_memory {}"
          using startup coordinating by (simp add: Let_def)
        then show ?thesis using put_unchanged_disk[OF nonmaster] by simp
      next
        case coordinating: True
        have call: "java_call state (Java_Handle_Commit node leader position)
                    = java_persist state node ?accepted (?new_memory\<lparr>startup_persisted := None\<rparr>)
                        (replaced_disk startup_term startup_position)"
          using startup coordinating by (simp add: Let_def)
        show ?thesis
        proof (rule copies_ok_persist[OF call])
          assume started: "java_started state node" and "?accepted"
          have link_disk: "disk_link initial_configuration abstract_state node ?memory (java_disk state node)"
            by (rule disk_link_of[OF started nonmaster])
          then have eq: "startup_term = disk_term (java_disk state node)"
            "startup_position = disk_position (java_disk state node)"
            using coordinating startup unfolding disk_link_def by simp_all
          have "stale_step (java_disk state node) (replaced_disk startup_term startup_position)"
            unfolding stale_step_def replaced_disk_def using eq by simp
          then show "(replaced_disk startup_term startup_position = java_disk state node
                      \<or> disk_step
                            initial_configuration
                            (java_messages state)
                            (java_disk state node)
                            (replaced_disk startup_term startup_position))
                     \<and> disk_wf (replaced_disk startup_term startup_position)"
            unfolding disk_step_def disk_wf_def replaced_disk_def by simp
        qed
      qed
    qed
  qed
qed

lemma copies_ok_join:
  "copies_ok initial_configuration (java_call state (Java_Handle_Join
                                                         voter
                                                         voter_role
                                                         candidate
                                                         join_term
                                                         voter_position))"
  unfolding java_call.simps Let_def
  by (rule copies_ok_put_unchanged[OF refl]) (simp_all add: disk_of_def)

lemma copies_ok_client_value:
  "copies_ok initial_configuration
     (java_call state (Java_Handle_Client_Value
                           leader
                           new_term
                           version
                           new_value
                           new_config
                           previous_config))"
  unfolding java_call.simps Let_def
  by (rule copies_ok_put_unchanged[OF refl]) (simp_all add: disk_of_def)

lemma copies_ok_publish_response:
  "copies_ok initial_configuration (java_call state (Java_Handle_Publish_Response
                                                         voter
                                                         voter_role
                                                         leader
                                                         position))"
  unfolding java_call.simps Let_def
  by (rule copies_ok_put_unchanged[OF refl]) (simp_all add: disk_of_def)

lemma copies_ok_claim: "copies_ok initial_configuration (java_call state (Java_Claim_Persist node))"
  unfolding java_call.simps Let_def
  by (rule copies_ok_put_unchanged[OF refl]) (simp_all add: disk_of_def)

lemma copies_ok_persist_term: "copies_ok initial_configuration (java_call state (Java_Persist_Term node))"
proof -
  let ?memory = "java_memory state node"
  have call: "java_call state (Java_Persist_Term node)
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
    then have "disk_term (java_disk state node) \<le> claimed"
      using cond claimed unfolding disk_link_def claimed_term_link_def by simp
    then have "ahead_ok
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
      using claimed disk_step_ahead_ok disk_wf_state by simp
  qed
qed

lemma copies_ok_persist_state: "copies_ok initial_configuration (java_call state (Java_Persist_State node))"
proof -
  let ?memory = "java_memory state node"
  have call: "java_call state (Java_Persist_State node)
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
    then have "normalized (disk_position (java_disk state node)) \<le> normalized claimed_position"
      using cond claimed unfolding disk_link_def claimed_state_link_def by simp
    then have "stale_step (java_disk state node)
                 ((java_disk state node)\<lparr>
                   disk_position                := claimed_position,
                   disk_value                   := claimed_value,
                   disk_accepted_configuration  := stale_config,
                   disk_committed_configuration := stale_config
                 \<rparr>)"
      unfolding stale_step_def by simp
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
      using claimed unfolding disk_step_def disk_wf_def by simp
  qed
qed

lemma decommission_simps:
  "java_started (state\<lparr>java_node := (java_node state)(node := Decommissioned)\<rparr>) other
   = (other \<noteq> node \<and> java_started state other)"
  "other \<noteq> node \<Longrightarrow> java_disk (state\<lparr>java_node := (java_node state)(node := Decommissioned)\<rparr>) other = java_disk state other"
  "java_copies (state\<lparr>java_node := (java_node state)(node := Decommissioned)\<rparr>) other
   = (if other = node then (\<lambda>_. None) else java_copies state other)"
  "java_messages (state\<lparr>java_node := (java_node state)(node := Decommissioned)\<rparr>) = java_messages state"
  by (simp_all add: java_started_def java_disk_def java_copies_def)

lemma copies_ok_decommission: "copies_ok initial_configuration (java_call state (Java_Decommission node))"
  using copies unfolding copies_ok_def java_call.simps
  by (auto simp: decommission_simps split: if_splits)

lemma copies_ok_restart:
  assumes contract: "action_contract initial_configuration state (Java_Restart node new_role paths)"
  shows "copies_ok initial_configuration (java_call state (Java_Restart node new_role paths))"
  unfolding java_call.simps
proof (cases "java_decommissioned state node
              \<or> \<not> (\<exists>disk. restart_read (java_copies state node) paths disk)")
  case True
  show "copies_ok initial_configuration (java_restart state node new_role paths)"
    using True copies by (simp add: java_restart_def)
next
  case readable: False
  then have alive: "\<not> java_decommissioned state node"
    and readable_disk: "\<exists>disk. restart_read (java_copies state node) paths disk" by simp_all
  let ?old_disk = "read_disk (java_copies state node) paths"
  let ?new_memory = "(memory_of_disk new_role ?old_disk)\<lparr>ephemeral_id := Suc (ephemeral_id (java_memory state node))\<rparr>"
  have eq: "java_restart state node new_role paths = java_start state node ?old_disk ?new_memory paths"
    using alive readable_disk by (simp add: java_restart_def Let_def)
  have ok: "java_started state node \<longrightarrow> restart_paths_ok
                                          (java_copies state node)
                                          paths
                                          (java_disk state node)"
    using contract by simp
  have reads: "java_started state node \<longrightarrow> (\<exists>disk. restart_read (java_copies state node) paths disk) \<longrightarrow>
      ahead_ok initial_configuration (java_messages state) (java_disk state node) ?old_disk"
    by (rule restart_paths_ok_reads[OF ok copies])
  have wf: "disk_wf ?old_disk"
  proof (cases "java_started state node")
    case True
    from reads True readable_disk have "ahead_ok
                                            initial_configuration
                                            (java_messages state)
                                            (java_disk state node) ?old_disk"
      by simp
    then show ?thesis using disk_wf_disk_step[OF disk_wf_state disk_step_ahead_ok] by blast
  next
    case False
    then have "?old_disk = empty_disk" by (rule read_disk_unstarted[OF _ alive])
    then show ?thesis by (simp add: disk_wf_def empty_disk_def)
  qed
  show "copies_ok initial_configuration (java_restart state node new_role paths)" unfolding eq
    by (rule copies_ok_next[where node = node and next_disk = ?old_disk and active = paths])
       (use reads readable_disk wf disk_step_ahead_ok in \<open>simp_all\<close>)
qed

lemma write_target:
  assumes "write_action a" "action_contract initial_configuration state a"
    "node_role (java_memory state (action_node a)) = Master_Eligible"
  shows "ahead_ok
             initial_configuration
             (java_messages state)
             (java_disk state (action_node a))
             (java_disk (java_call state a) (action_node a))
         \<and> disk_wf (java_disk (java_call state a) (action_node a))"
  using assms(1)
proof (cases a)
  case (Java_Set_Initial_State node initial_position new_value initial_accepted initial_committed)
  then show ?thesis using target_set_initial assms(2) by simp
next
  case (Java_Handle_Start_Join voter candidate new_term)
  then show ?thesis using target_start_join by simp
next
  case (Java_Handle_Publish_Request node request new_value)
  then show ?thesis using target_publish_request assms(2) by simp
next
  case (Java_Handle_Commit node leader position)
  then show ?thesis using target_commit assms(2,3) by simp
qed (use assms(1) in simp_all)

lemma copies_ok_write_action:
  assumes "write_action a" "action_contract initial_configuration state a"
  shows "copies_ok initial_configuration (java_call state a)"
  using assms(1)
proof (cases a)
  case (Java_Set_Initial_State node initial_position new_value initial_accepted initial_committed)
  then show ?thesis using copies_ok_set_initial assms(2) by simp
next
  case (Java_Handle_Start_Join voter candidate new_term)
  then show ?thesis using copies_ok_start_join by simp
next
  case (Java_Handle_Publish_Request node request new_value)
  then show ?thesis using copies_ok_publish_request assms(2) by simp
next
  case (Java_Handle_Commit node leader position)
  then show ?thesis using copies_ok_commit assms(2) by simp
qed (use assms(1) in simp_all)

lemma copies_ok_write_one:
  assumes started: "java_started state node"
  assumes target: "ahead_ok
                       initial_configuration
                       (java_messages state)
                       (java_disk state node)
                       target"
  shows "copies_ok initial_configuration (java_with_copies
                                              state
                                              node
                                              ((java_copies state node)(path := Some target)))"
  unfolding copies_ok_def
proof (intro conjI allI impI)
  fix other assume "java_started (java_with_copies
                                      state
                                      node
                                      ((java_copies state node)(path := Some target))) other"
  then show "disk_wf (java_disk (java_with_copies
                                     state
                                     node
                                     ((java_copies state node)(path := Some target))) other)"
    using disk_wf_state by simp
next
  fix other other_path copy
  assume copy: "java_copies
                    (java_with_copies state node ((java_copies state node)(path := Some target)))
                    other
                    other_path
                =
                 Some copy"
  show "disk_rank copy
        < disk_rank (java_disk (java_with_copies
                                    state
                                    node
                                    ((java_copies state node)(path := Some target))) other)
        \<or> ahead_any
              initial_configuration
              (java_messages (java_with_copies
                                  state
                                  node
                                  ((java_copies state node)(path := Some target))))
              (java_disk (java_with_copies
                              state
                              node
                              ((java_copies state node)(path := Some target))) other)
              copy"
  proof (cases "other = node")
    case False
    then show ?thesis using copy copy_legit by simp
  next
    case True
    show ?thesis
    proof (cases "other_path = path")
      case same_path: True
      then have "copy = target" using copy True started by simp
      then show ?thesis using target True ahead_ok_ahead_any by simp
    next
      case False
      then show ?thesis using copy True started copy_legit by simp
    qed
  qed
qed

lemma copies_ok_write_path:
  assumes "write_action action" "action_contract initial_configuration state action"
    "node_role (java_memory state (action_node action)) = Master_Eligible"
  shows "copies_ok initial_configuration (java_call state (Java_Write_Path action path))"
proof -
  let ?node = "action_node action"
  let ?target = "java_disk (java_call state action) ?node"
  show ?thesis
  proof (cases "java_pending state ?node = Some action
                \<and> \<not> java_failed state ?node
                \<and> path \<in> java_remaining state ?node")
    case False
    then have "java_call state (Java_Write_Path action path) = state" by (auto simp: Let_def)
    then show ?thesis using copies by simp
  next
    case True
    then have pending: "java_pending state ?node = Some action" by simp
    have started: "java_started state ?node" by (rule java_pending_started) (simp add: pending)
    show ?thesis
    proof (cases "java_remaining state ?node = {path}")
      case last: True
      let ?returned = "java_with_write (java_call state action) ?node None {} False"
      have call: "java_call state (Java_Write_Path action path)
                  = java_with_copies ?returned ?node ((java_copies ?returned ?node)(path := Some (java_disk ?returned ?node)))"
        using True last by (simp add: Let_def)
      have "copies_ok initial_configuration ?returned"
        using copies_ok_write_action[OF assms(1,2)] by simp
      then show ?thesis unfolding call by (rule copies_ok_patch_acked)
    next
      case more: False
      have target: "ahead_ok initial_configuration (java_messages state) (java_disk state ?node) ?target"
        using write_target[OF assms] by blast
      have call: "java_call state (Java_Write_Path action path)
                  = java_with_write
                      (java_with_copies state ?node ((java_copies state ?node)(path := Some ?target)))
                      ?node (Some action) (java_remaining state ?node - {path}) False"
        using True more by (simp add: Let_def)
      show ?thesis unfolding call using copies_ok_write_one[OF started target] by simp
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
    have ac: "action_contract initial_configuration state action" by (rule caller_contract_action[OF False cc])
    show ?thesis
    proof (cases action)
      case (Java_Set_Initial_State node initial_position new_value initial_accepted initial_committed)
      then show ?thesis using copies_ok_set_initial ac by simp
    next
      case (Java_Handle_Start_Join voter candidate new_term)
      then show ?thesis using copies_ok_start_join by simp
    next
      case (Java_Handle_Join voter voter_role candidate join_term voter_position)
      then show ?thesis using copies_ok_join by simp
    next
      case (Java_Handle_Client_Value leader new_term version new_value new_config previous_config)
      then show ?thesis using copies_ok_client_value by simp
    next
      case (Java_Handle_Publish_Request node request new_value)
      then show ?thesis using copies_ok_publish_request ac by simp
    next
      case (Java_Handle_Publish_Response voter voter_role leader position)
      then show ?thesis using copies_ok_publish_response by simp
    next
      case (Java_Handle_Commit node leader position)
      then show ?thesis using copies_ok_commit ac by simp
    next
      case (Java_Restart node new_role paths)
      then show ?thesis using copies_ok_restart ac by simp
    next
      case (Java_Prepare_Write inner)
      then show ?thesis using False by simp
    next
      case (Java_Write_Path inner path)
      then show ?thesis using False by simp
    next
      case (Java_Fail_Write inner)
      then show ?thesis using False by simp
    next
      case (Java_Decommission node)
      then show ?thesis using copies_ok_decommission by simp
    next
      case (Java_Claim_Persist node)
      then show ?thesis using copies_ok_claim by simp
    next
      case (Java_Persist_Term node)
      then show ?thesis using copies_ok_persist_term by simp
    next
      case (Java_Persist_State node)
      then show ?thesis using copies_ok_persist_state by simp
    qed
  next
    case True
    then show ?thesis
    proof (cases rule: write_step_cases)
      case (Java_Prepare_Write inner)
      then have wa: "write_action inner" and ac: "action_contract initial_configuration state inner"
        using cc by simp_all
      have returned: "copies_ok initial_configuration (java_with_write
                                                           (java_call state inner)
                                                           (action_node inner)
                                                           None
                                                           {}
                                                           False)"
        using copies_ok_write_action[OF wa ac] by simp
      have "java_call state action = state
            \<or> java_call state action
              = java_with_write
                    state
                    (action_node inner)
                    (Some inner)
                    (java_active state (action_node inner))
                    False
            \<or> java_call state action
              = java_with_write (java_call state inner) (action_node inner) None {} False"
        using Java_Prepare_Write by (auto simp: Let_def split: if_splits)
      then show ?thesis using copies returned by auto
    next
      case (Java_Write_Path inner path)
      then have wa: "write_action inner" and ac: "action_contract initial_configuration state inner"
        and mr: "node_role (java_memory state (action_node inner)) = Master_Eligible"
        using cc by simp_all
      show ?thesis unfolding Java_Write_Path by (rule copies_ok_write_path[OF wa ac mr])
    next
      case (Java_Fail_Write inner)
      then show ?thesis using copies by (simp add: Let_def split: if_splits)
    qed
  qed
qed

end

end
