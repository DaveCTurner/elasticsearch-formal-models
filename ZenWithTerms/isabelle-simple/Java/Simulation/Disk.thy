theory Disk
  imports "../Link"
begin

context simulation
begin

lemma simulate_set_initial_state:
  assumes contract: "caller_contract
                         initial_configuration
                         initial_value
                         state
                         (Java_Set_Initial_State
                              node
                              initial_position
                              new_value
                              initial_accepted_config
                              initial_committed_config)"
  shows "\<exists>next_abstract_state. (next_abstract_state = abstract_state
                                \<or> abstract_model.transition
                                      initial_configuration
                                      abstract_state
                                      next_abstract_state)
                               \<and> linked
                                     initial_configuration
                                     (java_call state (Java_Set_Initial_State
                                                           node
                                                           initial_position
                                                           new_value
                                                           initial_accepted_config
                                                           initial_committed_config))
                                     next_abstract_state
                               \<and> publications_sent next_abstract_state = publications_sent abstract_state"
proof (cases "last_accepted_configuration (java_memory state node) = {}")
  case False
  then have "java_call state (Java_Set_Initial_State
                                  node
                                  initial_position
                                  new_value
                                  initial_accepted_config
                                  initial_committed_config)
             =
              state" by (simp add: java_put_def)
  then show ?thesis using link by (intro exI[of _ abstract_state]) simp
next
  case cfg: True
  let ?node_state = "java_memory state node"
  let ?new_node_state = "?node_state\<lparr>
    last_accepted_position       := initial_position,
    last_accepted_value          := new_value,
    last_accepted_configuration  := initial_accepted_config,
    last_committed_configuration := initial_committed_config
  \<rparr>"
  from contract have master: "node_role ?node_state = Master_Eligible" and votes: "publish_votes ?node_state = {}"
    and off: "\<not> election_won ?node_state" and args: "initial_position = last_accepted_position ?node_state" "initial_accepted_config = initial_configuration"
    "initial_committed_config = initial_configuration" "new_value = initial_value"
    by (simp_all add: Let_def)
  have call_result: "java_call state (Java_Set_Initial_State
                                          node
                                          initial_position
                                          new_value
                                          initial_accepted_config
                                          initial_committed_config)
                     =
      state\<lparr>
        java_memory   := (java_memory state)(node := ?new_node_state),
        java_disk     := (java_disk state)(node := disk_of ?new_node_state),
        java_messages := java_messages state
      \<rparr>"
    using cfg master by (simp add: java_put_def)
  have view: "disk_view state node = ?node_state" by (rule disk_view_master[OF master])
  have node_linked: "node_link initial_configuration abstract_state node ?node_state" using linkedD(1)[OF link, of node] view by simp
  have empty: "publications_accepted abstract_state node = []" "last_committed_configuration ?node_state = {}"
    using node_linkD(5)[OF node_linked cfg] by simp_all
  have "node_link initial_configuration abstract_state node ?new_node_state"
  proof -
    have node: "node_link initial_configuration abstract_state node ?node_state" by (rule node_linked)
    have "transient_link initial_configuration abstract_state node ?new_node_state"
      using node off unfolding node_link_def transient_link_def by simp
    moreover have "persisted_link initial_configuration abstract_state node ?new_node_state"
      using node boot cfg empty args unfolding node_link_def persisted_link_def by (simp add: stale_config_def)
    ultimately show ?thesis unfolding node_link_def by blast
  qed
  then have "linked
                 initial_configuration
                 (java_call state (Java_Set_Initial_State
                                       node
                                       initial_position
                                       new_value
                                       initial_accepted_config
                                       initial_committed_config))
                 abstract_state"
    unfolding call_result
    by (intro link_update[OF link grows_refl, where node = node]) (use master votes linkedD(4)[OF link] linkedD(8)[OF link, of node] in \<open>auto simp: disk_view_def\<close>)
  then show ?thesis by (intro exI[of _ abstract_state]) simp
qed

text \<open>
  A node that is restarted, or that reads its state back from disk, has the role that it was
  started with. This is a proof aid with no Java counterpart.
\<close>

lemma memory_of_disk_role[simp]: "node_role (memory_of_disk role node_disk_state) = role"
  by (simp add: memory_of_disk_def)

text \<open>
  \<open>persisted_link\<close> only looks at the fields that are persisted, so it cannot tell apart two
  node states that have the same disk state. This is a proof aid with no Java counterpart.
\<close>

lemma persisted_link_depends_on_disk:
  assumes "disk_of first_state = disk_of second_state"
  shows "persisted_link initial_configuration abstract_state node first_state
         = persisted_link initial_configuration abstract_state node second_state"
proof -
  have "current_term first_state = current_term second_state" "last_accepted_position first_state = last_accepted_position second_state"
    "last_accepted_configuration first_state = last_accepted_configuration second_state"
    "last_committed_configuration first_state = last_committed_configuration second_state"
    using assms unfolding disk_of_def by (simp_all add: fun_eq_iff)
  then show ?thesis unfolding persisted_link_def by simp
qed

lemma simulate_restart_node:
  assumes contract: "caller_contract
                         initial_configuration
                         initial_value
                         state
                         (Java_Restart node new_role new_value)"
  shows "\<exists>next_abstract_state. (next_abstract_state = abstract_state
                                \<or> abstract_model.transition
                                      initial_configuration
                                      abstract_state
                                      next_abstract_state)
                               \<and> linked
                                     initial_configuration
                                     (java_call state (Java_Restart node new_role new_value))
                                     next_abstract_state
                               \<and> publications_sent next_abstract_state = publications_sent abstract_state"
proof -
  let ?node_state = "disk_view state node"
  let ?disk_node_state = "memory_of_disk new_role (java_disk state node)"
  obtain new_state where new_state_def: "new_state = java_call state (Java_Restart
                                                                          node
                                                                          new_role
                                                                          new_value)" by simp
  have new_state_eq: "new_state = state\<lparr>java_memory := (java_memory state)(node := ?disk_node_state)\<rparr>"
    using new_state_def by simp
  have nl: "node_link initial_configuration abstract_state node ?node_state" by (rule linkedD(1)[OF link])
  have disk_of_node_state: "disk_of ?node_state = java_disk state node" by (rule linked_disk_view_disk[OF link])
  have messages_ok_fact: "single_state.messages_ok initial_configuration abstract_state"
    using abstract_model.dynamic_invariants[OF reach] by auto
  have disk: "node_link initial_configuration abstract_state node ?disk_node_state"
  proof -
    have node_persisted_link: "persisted_link initial_configuration abstract_state node ?node_state" using nl unfolding node_link_def by blast
    have persisted: "persisted_link initial_configuration abstract_state node ?disk_node_state"
      using persisted_link_depends_on_disk[of ?disk_node_state ?node_state] node_persisted_link disk_of_node_state by simp
    have transient: "transient_link initial_configuration abstract_state node ?disk_node_state"
      by (cases new_role) (simp_all add: transient_link_def memory_of_disk_def
          abstract_model.active_leader_def abstract_model.fresh_votes_def)
    show ?thesis using persisted transient unfolding node_link_def by simp
  qed
  have view: "disk_view new_state node = ?disk_node_state"
    by (simp add: new_state_eq disk_view_def)
  have memory_link_holds: "new_role \<noteq> Master_Eligible \<Longrightarrow> memory_link abstract_state ?disk_node_state ?disk_node_state"
  proof -
    assume new_role: "new_role \<noteq> Master_Eligible"
    have key: "normalized (last_accepted_position ?disk_node_state) = position_of_tip_of (publications_accepted abstract_state node)"
      using node_linkD(4)[OF disk] by simp
    have "position_term (last_accepted_position ?disk_node_state) = 0
          \<or> (\<exists>publication_history\<in>publications_sent abstract_state. position_of_tip_of publication_history = last_accepted_position ?disk_node_state)"
    proof (cases "position_term (last_accepted_position ?disk_node_state) = 0")
      case True
      then show ?thesis by simp
    next
      case False
      then have "normalized (last_accepted_position ?disk_node_state) = last_accepted_position ?disk_node_state"
        by (simp add: normalized_def)
      with key have "position_of_tip_of (publications_accepted abstract_state node) = last_accepted_position ?disk_node_state" by simp
      moreover have "publications_accepted abstract_state node \<noteq> []"
        using False key by (auto simp: normalized_def split: if_splits)
      ultimately show ?thesis using single_state.accepted_history_published[OF single_state.messages_ok_accepted_history_published[OF messages_ok_fact], of node] by auto
    qed
    moreover have "position_term (last_accepted_position ?disk_node_state) \<le> current_term ?disk_node_state"
    proof -
      have "position_term (last_accepted_position ?disk_node_state) = term_of_tip_of (publications_accepted abstract_state node)"
        using arg_cong[where f = position_term, OF key] by simp
      then show ?thesis
        using single_state.accepted_term_current[OF single_state.messages_ok_accepted_term_current[OF messages_ok_fact], of node] node_linkD(1)[OF disk] by auto
    qed
    ultimately show "memory_link abstract_state ?disk_node_state ?disk_node_state" using new_role unfolding memory_link_def
      by (simp add: memory_of_disk_def)
  qed
  have "linked initial_configuration new_state abstract_state"
  proof (rule link_update[OF link grows_refl, where node = node])
    show "\<And>other_node. other_node \<noteq> node \<Longrightarrow> java_memory new_state other_node = java_memory state other_node
                                           \<and> java_disk new_state other_node = java_disk state other_node" by (simp add: new_state_eq)
    show "node_link initial_configuration abstract_state node (disk_view new_state node)"
      using disk view by simp
    show "\<And>other_node. other_node \<noteq> node \<Longrightarrow> node_frame abstract_state abstract_state other_node" by simp
    show "node_role (java_memory new_state node) = Master_Eligible \<Longrightarrow>
        java_disk new_state node = disk_of (java_memory new_state node)"
      by (simp add: new_state_eq)
    show "\<forall>voter\<in>publish_votes (disk_view new_state node).
        Response_Msg voter Master_Eligible node (last_published_position (disk_view new_state node))
          \<in> java_messages new_state"
      using view by (simp add: memory_of_disk_def)
    show "node_role (java_memory new_state node) \<noteq> Master_Eligible \<Longrightarrow>
        memory_link abstract_state (disk_view new_state node) (java_memory new_state node)"
      using memory_link_holds view by (simp add: new_state_eq)
    show "node_role (java_memory new_state node) \<noteq> Master_Eligible \<Longrightarrow>
        \<not> election_won (java_memory new_state node)"
      by (simp add: new_state_eq memory_of_disk_def)
    show "java_messages state \<subseteq> java_messages new_state" by (simp add: new_state_eq)
    show "\<And>message. message \<in> java_messages new_state \<Longrightarrow> message \<notin> java_messages state \<Longrightarrow> wire_link abstract_state message"
      by (simp add: new_state_eq)
    show "wire_unique (java_messages new_state)"
      using linkedD(4)[OF link] by (simp add: new_state_eq)
    show "node_role (java_memory new_state node) = Master_Eligible \<Longrightarrow>
        startup_persisted (java_memory new_state node) = None"
      by (simp add: new_state_eq memory_of_disk_def)
  qed
  then show ?thesis unfolding new_state_def by (intro exI[of _ abstract_state]) simp
qed

end

end
