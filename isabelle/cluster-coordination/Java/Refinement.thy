theory Refinement
  imports "Simulation/Disk" "Simulation/Election" "Simulation/Client_Value" "Simulation/Publish_Request" "Simulation/Publish_Response_Commit"
begin


section \<open>Every call is simulated\<close>

text \<open>
  A Java call that respects the caller contract is simulated by at most one transition of the
  abstract model, or by a chain of silent transitions (\<open>abstract_moves\<close>). A call that changes the
  persisted state of a master-eligible node, or that publishes or commits, is a transition. A call
  that the class rejects, or that only changes the transient state of a node, is a stutter: the
  abstract state does not change. A restart of a node is a chain of up to three silent transitions:
  it catches up the abstract node, which does not follow what the worker of a node that is not
  master-eligible writes to disk, with what is on its disk (\<open>simulate_restart_node\<close>).
\<close>

context simulation
begin

lemma simulate_plain_call:
  assumes contract: "action_contract initial_configuration state action"
  assumes plain: "\<not> write_step action"
  shows "\<exists>next_abstract_state.
           abstract_moves initial_configuration abstract_state next_abstract_state
           \<and> linked initial_configuration (java_call state action) next_abstract_state
           \<and> ((\<forall>leader new_term version new_value new_config previous_config.
                 action = Java_Handle_Client_Value
                              leader
                              new_term
                              version
                              new_value
                              new_config
                              previous_config \<longrightarrow>
                 java_call state action = state) \<longrightarrow>
               publications_sent next_abstract_state = publications_sent abstract_state)"
proof (cases action)
  case (Java_Set_Initial_State node initial_position new_value initial_accepted_config initial_committed_config)
  then have contract_for_case:
    "action_contract
         initial_configuration
         state
         (Java_Set_Initial_State
              node
              initial_position
              new_value
              initial_accepted_config
              initial_committed_config)"
    using contract by simp
  then show ?thesis using simulate_set_initial_state[OF contract_for_case] Java_Set_Initial_State by (auto simp: abstract_moves_def)
next
  case (Java_Handle_Start_Join voter candidate new_term)
  then have contract_for_case:
    "action_contract initial_configuration state (Java_Handle_Start_Join voter candidate new_term)"
    using contract by simp
  then show ?thesis using simulate_handle_start_join[OF contract_for_case] Java_Handle_Start_Join by (auto simp: abstract_moves_def)
next
  case (Java_Handle_Join voter voter_role candidate join_term voter_position)
  then have contract_for_case:
    "action_contract
         initial_configuration
         state
         (Java_Handle_Join voter voter_role candidate join_term voter_position)"
    using contract by simp
  then show ?thesis using simulate_handle_join[OF contract_for_case] Java_Handle_Join by (auto simp: abstract_moves_def)
next
  case (Java_Handle_Client_Value leader new_term version new_value new_config previous_config)
  then have contract_for_case:
    "action_contract
         initial_configuration
         state
         (Java_Handle_Client_Value leader new_term version new_value new_config previous_config)"
    using contract by simp
  from simulate_handle_client_value[OF contract_for_case]
  obtain next_abstract_state where
    all: "(next_abstract_state = abstract_state
           \<or> abstract_model.transition initial_configuration abstract_state next_abstract_state)
          \<and> linked
                initial_configuration
                (java_call state (Java_Handle_Client_Value
                                      leader
                                      new_term
                                      version
                                      new_value
                                      new_config
                                      previous_config))
                next_abstract_state
          \<and> (java_call state (Java_Handle_Client_Value
                                  leader
                                  new_term
                                  version
                                  new_value
                                  new_config
                                  previous_config)
               \<noteq> state \<longrightarrow>
              (\<exists>new_history. new_history \<notin> publications_sent abstract_state
                             \<and> publications_sent next_abstract_state = insert new_history (publications_sent abstract_state)
                             \<and> position_of_tip_of new_history = \<lparr>
                               position_term    = new_term,
                               position_version = version
                             \<rparr>
                             \<and> tl new_history = publications_accepted abstract_state leader))
          \<and> (java_call state (Java_Handle_Client_Value
                                  leader
                                  new_term
                                  version
                                  new_value
                                  new_config
                                  previous_config)
             =
              state \<longrightarrow>
              publications_sent next_abstract_state = publications_sent abstract_state)"
    by (rule exE)
  have moves: "abstract_moves initial_configuration abstract_state next_abstract_state"
    using conjunct1[OF all] by (auto simp: abstract_moves_def)
  have linked_part:
    "linked initial_configuration (java_call state action) next_abstract_state"
    unfolding Java_Handle_Client_Value using all by (rule conjunct2[THEN conjunct1])
  have stutter_part:
    "java_call state action = state \<longrightarrow>
     publications_sent next_abstract_state = publications_sent abstract_state"
    unfolding Java_Handle_Client_Value using all
    by (rule conjunct2[THEN conjunct2, THEN conjunct2])
  show ?thesis
  proof (rule exI[of _ next_abstract_state], intro conjI impI)
    show "abstract_moves initial_configuration abstract_state next_abstract_state" by (rule moves)
    show "linked initial_configuration (java_call state action) next_abstract_state"
      by (rule linked_part)
  next
    assume "\<forall>leader new_term version new_value new_config previous_config.
              action = Java_Handle_Client_Value
                           leader
                           new_term
                           version
                           new_value
                           new_config
                           previous_config
              \<longrightarrow> java_call state action = state"
    then have "java_call state action = state" using Java_Handle_Client_Value by blast
    then show "publications_sent next_abstract_state = publications_sent abstract_state"
      using stutter_part by (rule mp[rotated])
  qed
next
  case (Java_Handle_Publish_Request node request new_value)
  then have contract_for_case:
    "action_contract
         initial_configuration
         state
         (Java_Handle_Publish_Request node request new_value)"
    using contract by simp
  then show ?thesis using simulate_handle_publish_request[OF contract_for_case] Java_Handle_Publish_Request by (auto simp: abstract_moves_def)
next
  case (Java_Handle_Publish_Response voter voter_role leader position)
  then have contract_for_case:
    "action_contract
         initial_configuration
         state
         (Java_Handle_Publish_Response voter voter_role leader position)"
    using contract by simp
  then show ?thesis using simulate_handle_publish_response[OF contract_for_case] Java_Handle_Publish_Response by (auto simp: abstract_moves_def)
next
  case (Java_Handle_Commit node leader position)
  then have contract_for_case:
    "action_contract initial_configuration state (Java_Handle_Commit node leader position)"
    using contract by simp
  then show ?thesis using simulate_handle_commit[OF contract_for_case] Java_Handle_Commit by (auto simp: abstract_moves_def)
next
  case (Java_Restart node new_role paths)
  then have contract_for_case:
    "action_contract initial_configuration state (Java_Restart node new_role paths)"
    using contract by simp
  then show ?thesis using simulate_restart_node[OF contract_for_case] Java_Restart by (auto simp: abstract_moves_def)
next
  case (Java_Prepare_Write inner)
  then show ?thesis using plain by simp
next
  case (Java_Write_Path inner path)
  then show ?thesis using plain by simp
next
  case (Java_Fail_Write inner)
  then show ?thesis using plain by simp
next
  case (Java_Finish_Write inner)
  then show ?thesis using plain by simp
next
  case (Java_Restart_In_Write inner new_role paths)
  then show ?thesis using plain by simp
next
  case (Java_Decommission node)
  show ?thesis
  proof (rule exI[of _ abstract_state])
    have "linked initial_configuration (java_call state (Java_Decommission node)) abstract_state"
      using link unfolding linked_def Java_Decommission
      by (auto simp: java_decommissioned_def java_memory_def java_disk_def split: if_splits)
    then show "abstract_moves initial_configuration abstract_state abstract_state
               \<and> linked initial_configuration (java_call state action) abstract_state
               \<and> ((\<forall>leader new_term version new_value new_config previous_config.
                     action = Java_Handle_Client_Value
                                  leader
                                  new_term
                                  version
                                  new_value
                                  new_config
                                  previous_config \<longrightarrow>
                     java_call state action = state) \<longrightarrow> publications_sent abstract_state = publications_sent abstract_state)"
      using Java_Decommission by (simp add: abstract_moves_def)
  qed
next
  case (Java_Claim_Persist node)
  then have contract_for_case:
    "action_contract initial_configuration state (Java_Claim_Persist node)"
    using contract by simp
  then show ?thesis using simulate_claim_persist[OF contract_for_case] Java_Claim_Persist by (auto simp: abstract_moves_def)
next
  case (Java_Persist_Term node)
  then have contract_for_case:
    "action_contract initial_configuration state (Java_Persist_Term node)"
    using contract by simp
  then show ?thesis using simulate_persist_term[OF contract_for_case] Java_Persist_Term by (auto simp: abstract_moves_def)
next
  case (Java_Persist_State node)
  then have contract_for_case:
    "action_contract initial_configuration state (Java_Persist_State node)"
    using contract by simp
  then show ?thesis using simulate_persist_state[OF contract_for_case] Java_Persist_State by (auto simp: abstract_moves_def)
qed

text \<open>
  A step of a write other than the last one changes only what the paths of the node hold, and which call it is
  writing, neither of which the link describes, so it is a stutter. The last step, which returns the call, is
  simulated as the call is. A halt in the middle of a write, followed by the restart of the node
  (\<open>Java_Restart_In_Write\<close>), is simulated in one of two ways, which depend on what the restart reads. If it reads the
  disk that the call was writing then the node is where it would be if the call had completed, and the call is
  simulated as usual. The restart then catches nothing up, because the in-memory state of a master-eligible node is
  the abstract node. Otherwise it reads the disk that the node had acknowledged, the call is lost, and the restart
  is simulated as a restart.
\<close>

theorem simulate_call:
  assumes contract: "caller_contract initial_configuration state action"
  shows "\<exists>next_abstract_state.
           abstract_moves initial_configuration abstract_state next_abstract_state
           \<and> linked initial_configuration (java_call state action) next_abstract_state
           \<and> ((\<forall>leader new_term version new_value new_config previous_config.
                 action = Java_Handle_Client_Value
                              leader
                              new_term
                              version
                              new_value
                              new_config
                              previous_config \<longrightarrow>
                 java_call state action = state) \<longrightarrow>
               publications_sent next_abstract_state = publications_sent abstract_state)"
proof (cases "write_step action")
  case False
  have contract_action: "action_contract initial_configuration state action"
    by (rule caller_contract_action[OF False contract])
  show ?thesis by (rule simulate_plain_call[OF contract_action False])
next
  case step: True
  show ?thesis
    using step
  proof (cases rule: write_step_cases)
    case (Java_Prepare_Write inner)
    have linked_now: "linked initial_configuration (java_call state action) abstract_state"
      using link unfolding Java_Prepare_Write java_call.simps Let_def by (simp split: if_splits)
    show ?thesis
      by (rule exI[of _ abstract_state])
         (use linked_now Java_Prepare_Write in \<open>simp add: abstract_moves_def\<close>)
  next
    case (Java_Write_Path inner path)
    have linked_now: "linked initial_configuration (java_call state action) abstract_state"
      using link unfolding Java_Write_Path java_call.simps Let_def by (simp split: if_splits)
    show ?thesis
      by (rule exI[of _ abstract_state])
         (use linked_now Java_Write_Path in \<open>simp add: abstract_moves_def\<close>)
  next
    case (Java_Fail_Write inner)
    have linked_now: "linked initial_configuration (java_call state action) abstract_state"
      using link unfolding Java_Fail_Write java_call.simps Let_def by (simp split: if_splits)
    show ?thesis
      by (rule exI[of _ abstract_state])
         (use linked_now Java_Fail_Write in \<open>simp add: abstract_moves_def\<close>)
  next
    case (Java_Finish_Write inner)
    from contract have inner_write: "write_action inner"
      and inner_contract: "action_contract initial_configuration state inner"
      using Java_Finish_Write by simp_all
    have plain_inner: "\<not> write_step inner" using inner_write by (cases inner) simp_all
    have not_publish: "\<forall>leader new_term version new_value new_config previous_config.
                         inner = Java_Handle_Client_Value
                                     leader
                                     new_term
                                     version
                                     new_value
                                     new_config
                                     previous_config \<longrightarrow>
                         java_call state inner = state"
      using inner_write by (cases inner) simp_all
    from simulate_plain_call[OF inner_contract plain_inner]
    obtain abstract_after where after_all:
      "abstract_moves initial_configuration abstract_state abstract_after
       \<and> linked initial_configuration (java_call state inner) abstract_after
       \<and> ((\<forall>leader new_term version new_value new_config previous_config.
             inner
             = Java_Handle_Client_Value leader new_term version new_value new_config previous_config \<longrightarrow>
             java_call state inner = state) \<longrightarrow>
           publications_sent abstract_after = publications_sent abstract_state)"
      by (rule exE)
    then have moves_after: "abstract_moves initial_configuration abstract_state abstract_after"
      and linked_after: "linked initial_configuration (java_call state inner) abstract_after"
      and sent_after: "publications_sent abstract_after = publications_sent abstract_state"
      using not_publish by blast+
    show ?thesis
    proof (cases "java_pending state (action_node inner) = Some inner
                  \<and> \<not> java_failed state (action_node inner)
                  \<and> (\<forall>path\<in>java_active state (action_node inner).
                       java_copies state (action_node inner) path
                       = Some (java_disk (java_call state inner) (action_node inner)))")
      case True
      then have "java_call state action
                 = java_with_write (java_call state inner) (action_node inner) None False"
        unfolding Java_Finish_Write java_call.simps Let_def by (rule if_P)
      then show ?thesis
        by (intro exI[of _ abstract_after])
           (use moves_after linked_after sent_after Java_Finish_Write in simp)
    next
      case False
      then have "java_call state action = state"
        unfolding Java_Finish_Write java_call.simps Let_def by (rule if_not_P)
      then show ?thesis using link by (intro exI[of _ abstract_state]) (simp add: abstract_moves_def)
    qed
  next
    case (Java_Restart_In_Write inner new_role paths)
    let ?node = "action_node inner"
    let ?after = "java_call state inner"
    let ?written = "java_disk ?after ?node"
    let ?crashed = "java_copies state ?node"
    from contract have pending: "java_pending state ?node = Some inner"
      and inner_write: "write_action inner"
      and master_after: "node_role (java_memory ?after ?node) = Master_Eligible"
      and inner_contract: "action_contract initial_configuration state inner"
      and crash_ok: "crash_paths_ok ?crashed paths (java_disk state ?node) ?written"
      using Java_Restart_In_Write by simp_all
    have started: "java_started state ?node" by (rule java_pending_started) (simp add: pending)
    have plain_inner: "\<not> write_step inner" using inner_write by (cases inner) simp_all
    have not_publish: "\<forall>leader new_term version new_value new_config previous_config.
                         inner = Java_Handle_Client_Value
                                     leader
                                     new_term
                                     version
                                     new_value
                                     new_config
                                     previous_config \<longrightarrow>
                         java_call state inner = state"
      using inner_write by (cases inner) simp_all
    from simulate_plain_call[OF inner_contract plain_inner]
    obtain abstract_after where after_all:
      "abstract_moves initial_configuration abstract_state abstract_after
       \<and> linked initial_configuration ?after abstract_after
       \<and> ((\<forall>leader new_term version new_value new_config previous_config.
             inner
             = Java_Handle_Client_Value leader new_term version new_value new_config previous_config \<longrightarrow>
             java_call state inner = state) \<longrightarrow>
           publications_sent abstract_after = publications_sent abstract_state)"
      by (rule exE)
    then have moves_after: "abstract_moves initial_configuration abstract_state abstract_after"
      and linked_after: "linked initial_configuration ?after abstract_after"
      and sent_after: "publications_sent abstract_after = publications_sent abstract_state"
      using not_publish by blast+
    show ?thesis
    proof (cases "\<exists>disk. restart_read ?crashed paths disk")
      case False
      then have unreadable: "\<not> (\<exists>disk. restart_read ?crashed paths disk)" by blast
      have "java_call state action = state"
        unfolding Java_Restart_In_Write java_call.simps Let_def by (rule if_not_P) (use unreadable in blast)
      then show ?thesis using link by (intro exI[of _ abstract_state]) (simp add: abstract_moves_def)
    next
      case readable: True
      have reads: "restart_read ?crashed paths (read_disk ?crashed paths)"
        using readable unfolding read_disk_def by (rule someI_ex)
      have read_choice: "read_disk ?crashed paths = java_disk state ?node
                         \<or> read_disk ?crashed paths = ?written"
        by (rule crash_paths_ok_read[OF crash_ok reads])
      show ?thesis
      proof (cases "read_disk ?crashed paths = ?written")
        case wrote: True
        let ?copied = "java_with_copies ?after ?node ?crashed"
        have result: "java_call state action = java_restart ?copied ?node new_role paths"
          using Java_Restart_In_Write pending readable wrote by (simp add: Let_def)
        have started_after: "java_started ?after ?node" by (rule java_started_of_role) (simp add: master_after)
        have alive_after: "\<not> java_decommissioned ?after ?node" using started_after by simp
        have reach_after: "abstract_model.abstract_reachable initial_configuration abstract_after"
          using reach moves_after by (rule abstract_moves_reachable)
        have linked_copied: "linked initial_configuration ?copied abstract_after" using linked_after by simp
        interpret after: simulation initial_configuration ?copied abstract_after
          by (unfold_locales) (use boot reach_after linked_copied in auto)
        have picks: "java_started ?copied ?node \<longrightarrow> read_disk (java_copies ?copied ?node) paths = java_disk ?copied ?node"
          using started_after wrote by simp
        from after.simulate_restart_picks[OF picks, of new_role]
        obtain restarted where restart_all:
          "(silent_transition initial_configuration)\<^sup>*\<^sup>* abstract_after restarted
           \<and> linked initial_configuration (java_restart ?copied ?node new_role paths) restarted
           \<and> publications_sent restarted = publications_sent abstract_after
           \<and> (normalized (disk_position (read_disk (java_copies ?copied ?node) paths))
                = position_of_tip_of (publications_accepted abstract_after ?node)
              \<and> disk_term (read_disk (java_copies ?copied ?node) paths) \<le> current_term_of abstract_after ?node
              \<longrightarrow> restarted = abstract_after)"
          by (rule exE)
        have node_linked: "node_link initial_configuration abstract_after ?node (java_memory ?after ?node)"
          by (rule linkedD(1)[OF linked_after alive_after master_after])
        have disk_eq: "?written = disk_of (java_memory ?after ?node)"
          by (rule linkedD(5)[OF linked_after alive_after master_after])
        have same_tip: "normalized (disk_position (read_disk (java_copies ?copied ?node) paths))
                          = position_of_tip_of (publications_accepted abstract_after ?node)
                        \<and> disk_term (read_disk (java_copies ?copied ?node) paths) \<le> current_term_of abstract_after ?node"
          using node_linked wrote started_after disk_eq
          unfolding node_link_def persisted_link_def by (simp add: disk_of_def)
        with restart_all have restarted_eq: "restarted = abstract_after" by blast
        with restart_all have linked_restarted: "linked
                                                     initial_configuration
                                                     (java_restart ?copied ?node new_role paths)
                                                     abstract_after"
          by simp
        show ?thesis
          unfolding result
          by (rule exI[of _ abstract_after])
             (use moves_after linked_restarted sent_after Java_Restart_In_Write in simp)
      next
        case lost: False
        with read_choice have acked: "read_disk ?crashed paths = java_disk state ?node" by blast
        have result: "java_call state action = java_restart state ?node new_role paths"
          using Java_Restart_In_Write pending readable lost by (simp add: Let_def)
        have picks: "java_started state ?node \<longrightarrow> read_disk (java_copies state ?node) paths = java_disk state ?node"
          using started acked by simp
        from simulate_restart_picks[OF picks, of new_role]
        obtain restarted where restart_all:
          "(silent_transition initial_configuration)\<^sup>*\<^sup>* abstract_state restarted
           \<and> linked initial_configuration (java_restart state ?node new_role paths) restarted
           \<and> publications_sent restarted = publications_sent abstract_state
           \<and> (normalized (disk_position (read_disk (java_copies state ?node) paths))
                = position_of_tip_of (publications_accepted abstract_state ?node)
              \<and> disk_term (read_disk (java_copies state ?node) paths) \<le> current_term_of abstract_state ?node
              \<longrightarrow> restarted = abstract_state)"
          by (rule exE)
        show ?thesis
          unfolding result
          by (rule exI[of _ restarted])
             (use restart_all Java_Restart_In_Write in \<open>auto simp: abstract_moves_def\<close>)
      qed
    qed
  qed
qed

end

theorem java_refinement:
  assumes reach: "java_reachable initial_configuration state"
  shows "\<exists>abstract_state. abstract_model.abstract_reachable initial_configuration abstract_state
                          \<and> linked initial_configuration state abstract_state"
  using reach
proof (induction rule: java_reachable.induct)
  case init
  show ?case by (intro exI[of _ "abstract_model.bootstrapped initial_configuration"] conjI)
      (rule abstract_model.abstract_reachable.boot[OF init.hyps(2)], rule linked_initial)
next
  case (advance state action)
  then obtain abstract_state where abstract_state:
    "abstract_model.abstract_reachable initial_configuration abstract_state"
    "linked initial_configuration state abstract_state" by blast
  show ?case
  proof (cases "java_call state action = state")
    case True
    with abstract_state show ?thesis by (intro exI[of _ abstract_state]) simp
  next
    case False
    have nonempty: "initial_configuration \<noteq> {}"
      using abstract_state(1) abstract_model.abstract_reachable_nonempty by blast
    interpret simulation initial_configuration state abstract_state by (unfold_locales; fact)
    from simulate_call[OF advance.hyps(2)[rule_format, OF False]]
    obtain next_abstract_state where
      step: "abstract_moves initial_configuration abstract_state next_abstract_state"
      and link: "linked initial_configuration (java_call state action) next_abstract_state" by blast
    have "abstract_model.abstract_reachable initial_configuration next_abstract_state"
      using abstract_state(1) step by (rule abstract_moves_reachable)
    with link show ?thesis by blast
  qed
qed

end
