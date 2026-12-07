theory Refinement
  imports "Simulation/Disk" "Simulation/Election" "Simulation/Client_Value" "Simulation/Publish_Request" "Simulation/Publish_Response_Commit" Copies
begin


section \<open>Every call is simulated\<close>

text \<open>
  A Java call that respects the caller contract is simulated by at most one transition of the
  abstract model, or by a chain of silent transitions (\<open>abstract_moves\<close>). A call that changes the
  persisted state of a master-eligible node, or that publishes or commits, is a transition. A call
  that the class rejects, or that only changes the transient state of a node, is a stutter: the
  abstract state does not change. A restart of a node is a chain of up to three silent transitions:
  it catches up the abstract node, which does not follow what the worker of a node that is not
  master-eligible writes to disk, with what is on its persisted state (\<open>simulate_restart_node\<close>).
\<close>

context simulation
begin

lemma simulate_plain_call:
  assumes contract: "action_contract initial_configuration state action"
  assumes plain: "\<not> write_step action"
  assumes copies: "copies_ok initial_configuration state"
  assumes finite_copies: "copies_finite state"
  assumes start_facts: "\<And>node new_role paths read_state. action = Java_GatewayMetaState_start
                                                                      node
                                                                      new_role
                                                                      paths
                                                                      read_state \<Longrightarrow>
    restart_contract state node paths read_state \<and> guarantee_ahead_ok initial_configuration state"
  shows "\<exists>next_abstract_state.
           abstract_moves initial_configuration abstract_state next_abstract_state
           \<and> linked initial_configuration (java_call state action) next_abstract_state
           \<and> ((\<forall>leader new_term version new_value new_config previous_config.
                 action = Java_CoordinationState_handleClientValue
                              leader
                              new_term
                              version
                              new_value
                              new_config
                              previous_config \<longrightarrow>
                 java_call state action = state) \<longrightarrow>
               publications_sent next_abstract_state = publications_sent abstract_state)"
proof (cases action)
  case (Java_CoordinationState_setInitialState node initial_position new_value initial_accepted_config initial_committed_config)
  then have contract_for_case:
    "action_contract
         initial_configuration
         state
         (Java_CoordinationState_setInitialState
              node
              initial_position
              new_value
              initial_accepted_config
              initial_committed_config)"
    using contract by simp
  then show ?thesis using simulate_set_initial_state[OF contract_for_case] Java_CoordinationState_setInitialState by (auto simp: abstract_moves_def)
next
  case (Java_CoordinationState_handleStartJoin voter candidate new_term)
  then have contract_for_case:
    "action_contract
         initial_configuration
         state
         (Java_CoordinationState_handleStartJoin voter candidate new_term)"
    using contract by simp
  then show ?thesis using simulate_handle_start_join[OF contract_for_case] Java_CoordinationState_handleStartJoin by (auto simp: abstract_moves_def)
next
  case (Java_CoordinationState_handleJoin voter voter_role candidate join_term voter_position)
  then have contract_for_case:
    "action_contract
         initial_configuration
         state
         (Java_CoordinationState_handleJoin voter voter_role candidate join_term voter_position)"
    using contract by simp
  then show ?thesis using simulate_handle_join[OF contract_for_case] Java_CoordinationState_handleJoin by (auto simp: abstract_moves_def)
next
  case (Java_CoordinationState_handleClientValue leader new_term version new_value new_config previous_config)
  then have contract_for_case:
    "action_contract
         initial_configuration
         state
         (Java_CoordinationState_handleClientValue
              leader
              new_term
              version
              new_value
              new_config
              previous_config)"
    using contract by simp
  from simulate_handle_client_value[OF contract_for_case]
  obtain next_abstract_state where
    all: "(next_abstract_state = abstract_state
           \<or> abstract_model.transition initial_configuration abstract_state next_abstract_state)
          \<and> linked
                initial_configuration
                (java_call state (Java_CoordinationState_handleClientValue
                                      leader
                                      new_term
                                      version
                                      new_value
                                      new_config
                                      previous_config))
                next_abstract_state
          \<and> (java_call state (Java_CoordinationState_handleClientValue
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
          \<and> (java_call state (Java_CoordinationState_handleClientValue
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
    unfolding Java_CoordinationState_handleClientValue using all by (rule conjunct2[THEN conjunct1])
  have stutter_part:
    "java_call state action = state \<longrightarrow>
     publications_sent next_abstract_state = publications_sent abstract_state"
    unfolding Java_CoordinationState_handleClientValue using all
    by (rule conjunct2[THEN conjunct2, THEN conjunct2])
  show ?thesis
  proof (rule exI[of _ next_abstract_state], intro conjI impI)
    show "abstract_moves initial_configuration abstract_state next_abstract_state" by (rule moves)
    show "linked initial_configuration (java_call state action) next_abstract_state"
      by (rule linked_part)
  next
    assume "\<forall>leader new_term version new_value new_config previous_config.
              action = Java_CoordinationState_handleClientValue
                           leader
                           new_term
                           version
                           new_value
                           new_config
                           previous_config
              \<longrightarrow> java_call state action = state"
    then have "java_call state action = state" using Java_CoordinationState_handleClientValue by blast
    then show "publications_sent next_abstract_state = publications_sent abstract_state"
      using stutter_part by (rule mp[rotated])
  qed
next
  case (Java_CoordinationState_handlePublishRequest node request new_value)
  then have contract_for_case:
    "action_contract
         initial_configuration
         state
         (Java_CoordinationState_handlePublishRequest node request new_value)"
    using contract by simp
  then show ?thesis using simulate_handle_publish_request[OF contract_for_case] Java_CoordinationState_handlePublishRequest by (auto simp: abstract_moves_def)
next
  case (Java_CoordinationState_handlePublishResponse voter voter_role leader position)
  then have contract_for_case:
    "action_contract
         initial_configuration
         state
         (Java_CoordinationState_handlePublishResponse voter voter_role leader position)"
    using contract by simp
  then show ?thesis using simulate_handle_publish_response[OF contract_for_case] Java_CoordinationState_handlePublishResponse by (auto simp: abstract_moves_def)
next
  case (Java_CoordinationState_handleCommit node leader position)
  then have contract_for_case:
    "action_contract
         initial_configuration
         state
         (Java_CoordinationState_handleCommit node leader position)"
    using contract by simp
  have startup_published: "\<And>startup_term startup_position.
      startup_persisted (java_memory state node) = Some (startup_term, startup_position) \<Longrightarrow>
      published_position (java_messages state) startup_position"
  proof -
    fix startup_term startup_position
    assume some: "startup_persisted (java_memory state node) = Some (startup_term, startup_position)"
    have "java_started state node"
    proof (rule ccontr)
      assume "\<not> java_started state node"
      then have "java_memory state node = unstarted_memory"
        by (cases "java_node state node") (simp_all add: java_memory_def java_started_def)
      with some show False by (simp add: unstarted_memory_def)
    qed
    then show "published_position (java_messages state) startup_position"
      using copies some unfolding copies_ok_def by blast
  qed
  then show ?thesis
    using simulate_handle_commit[OF contract_for_case startup_published] Java_CoordinationState_handleCommit
    by (auto simp: abstract_moves_def)
next
  case (Java_GatewayMetaState_start node new_role paths read_state)
  then have contract_for_case:
    "action_contract
         initial_configuration
         state
         (Java_GatewayMetaState_start node new_role paths read_state)"
    using contract by simp
  then show ?thesis
    using simulate_restart_node[OF contract_for_case start_facts[OF Java_GatewayMetaState_start, THEN conjunct1]
                                   start_facts[OF Java_GatewayMetaState_start, THEN conjunct2]]
          Java_GatewayMetaState_start
    by (auto simp: abstract_moves_def)
next
  case (Java_Writer_prepareCommit inner)
  then show ?thesis using plain by simp
next
  case (Java_Writer_completeCommit inner path)
  then show ?thesis using plain by simp
next
  case (Java_Writer_completeCommit_fails inner)
  then show ?thesis using plain by simp
next
  case (Java_Decommission node)
  show ?thesis
  proof (rule exI[of _ abstract_state])
    have "linked initial_configuration (java_call state (Java_Decommission node)) abstract_state"
      using link unfolding linked_def Java_Decommission
      by (auto simp: java_decommissioned_def java_memory_def java_persisted_state_def split: if_splits)
    then show "abstract_moves initial_configuration abstract_state abstract_state
               \<and> linked initial_configuration (java_call state action) abstract_state
               \<and> ((\<forall>leader new_term version new_value new_config previous_config.
                     action = Java_CoordinationState_handleClientValue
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
  case (Java_AsyncPersistedState_doRun_claim node)
  then have contract_for_case:
    "action_contract initial_configuration state (Java_AsyncPersistedState_doRun_claim node)"
    using contract by simp
  then show ?thesis using simulate_claim_persist[OF contract_for_case] Java_AsyncPersistedState_doRun_claim by (auto simp: abstract_moves_def)
next
  case (Java_AsyncPersistedState_doRun_setCurrentTerm node)
  then have contract_for_case:
    "action_contract
         initial_configuration
         state
         (Java_AsyncPersistedState_doRun_setCurrentTerm node)"
    using contract by simp
  then show ?thesis using simulate_persist_term[OF contract_for_case] Java_AsyncPersistedState_doRun_setCurrentTerm by (auto simp: abstract_moves_def)
next
  case (Java_AsyncPersistedState_doRun_setLastAcceptedState node)
  then have contract_for_case:
    "action_contract
         initial_configuration
         state
         (Java_AsyncPersistedState_doRun_setLastAcceptedState node)"
    using contract by simp
  then show ?thesis using simulate_persist_state[OF contract_for_case] Java_AsyncPersistedState_doRun_setLastAcceptedState by (auto simp: abstract_moves_def)
qed

text \<open>
  The call that a node was writing returns, after the last path has been written: it is simulated as the call is.
\<close>

lemma simulate_return:
  assumes inner_write: "write_action inner"
  assumes nonstart: "\<not> is_start inner"
  assumes inner_contract: "action_contract initial_configuration state inner"
  assumes copies: "copies_ok initial_configuration state"
  assumes finite_copies: "copies_finite state"
  shows "\<exists>next_abstract_state.
           abstract_moves initial_configuration abstract_state next_abstract_state
           \<and> linked
                 initial_configuration
                 (java_with_write (java_call state inner) node None {} False)
                 next_abstract_state
           \<and> publications_sent next_abstract_state = publications_sent abstract_state"
proof -
  have plain_inner: "\<not> write_step inner" using inner_write by (cases inner) simp_all
  have not_publish: "\<forall>leader new_term version new_value new_config previous_config.
                       inner = Java_CoordinationState_handleClientValue
                                   leader
                                   new_term
                                   version
                                   new_value
                                   new_config
                                   previous_config \<longrightarrow>
                       java_call state inner = state"
    using inner_write by (cases inner) simp_all
  have no_start: "\<And>node new_role paths read_state. inner = Java_GatewayMetaState_start
                                                               node
                                                               new_role
                                                               paths
                                                               read_state \<Longrightarrow>
    restart_contract state node paths read_state \<and> guarantee_ahead_ok initial_configuration state"
    using nonstart by simp
  from simulate_plain_call[OF inner_contract plain_inner copies finite_copies no_start]
  obtain abstract_after where after_all:
    "abstract_moves initial_configuration abstract_state abstract_after
     \<and> linked initial_configuration (java_call state inner) abstract_after
     \<and> ((\<forall>leader new_term version new_value new_config previous_config.
           inner
           = Java_CoordinationState_handleClientValue
                 leader
                 new_term
                 version
                 new_value
                 new_config
                 previous_config \<longrightarrow>
           java_call state inner = state) \<longrightarrow>
         publications_sent abstract_after = publications_sent abstract_state)"
    by (rule exE)
  then have moves_after: "abstract_moves initial_configuration abstract_state abstract_after"
    and linked_after: "linked initial_configuration (java_call state inner) abstract_after"
    and sent_after: "publications_sent abstract_after = publications_sent abstract_state"
    using not_publish by blast+
  show ?thesis by (rule exI[of _ abstract_after]) (use moves_after linked_after sent_after in simp)
qed

text \<open>
  The last step of a write returns the call, except that a start, which has been starting up since its first step, only finishes
  starting (\<open>java_complete\<close>). The abstract node catches up with the on-disk state that the start read, as it does for a restart.
\<close>

lemma simulate_complete:
  assumes inner_write: "write_action inner"
  assumes inner_contract: "action_contract initial_configuration state inner"
  assumes started: "java_started state (action_node inner)"
  assumes copies: "copies_ok initial_configuration state"
  assumes finite_copies: "copies_finite state"
  shows "\<exists>next_abstract_state.
           abstract_moves initial_configuration abstract_state next_abstract_state
           \<and> linked
                 initial_configuration
                 (java_with_write (java_complete state inner) node None {} False)
                 next_abstract_state
           \<and> publications_sent next_abstract_state = publications_sent abstract_state"
proof (cases "is_start inner")
  case False
  then have "java_complete state inner = java_call state inner" by (rule java_complete_nonstart)
  then show ?thesis using simulate_return[OF inner_write False inner_contract copies finite_copies, of node] by simp
next
  case True
  then obtain start_node new_role paths read_state where inner_def:
    "inner = Java_GatewayMetaState_start start_node new_role paths read_state" by (cases inner) simp_all
  have alive: "\<not> java_decommissioned state start_node" using started inner_def by simp
  have noncoordinating: "new_role \<noteq> Coordinating_Only" using inner_write inner_def by simp
  from simulate_restart_complete[OF inner_contract[unfolded inner_def] alive noncoordinating]
  obtain next_abstract_state
    where silent: "(silent_transition initial_configuration)\<^sup>*\<^sup>* abstract_state next_abstract_state"
      and next_link: "linked initial_configuration (java_complete state inner) next_abstract_state"
      and sent: "publications_sent next_abstract_state = publications_sent abstract_state"
    unfolding inner_def by blast
  show ?thesis
    by (rule exI[of _ next_abstract_state]) (use silent next_link sent in \<open>auto simp: abstract_moves_def\<close>)
qed

text \<open>
  A step of a write that does not return the call changes only what the paths of the node hold, which path the write
  has still to reach, and whether it has failed, none of which the link describes, so it is a stutter. The step that
  writes the last path, or the preparation of a write on a node with no active path, returns the call, and is
  simulated as the call is. A restart of the node, at any time, is simulated as a restart, whatever write the node was
  making: the abstract node catches up with the on-disk state that the restart reads (\<open>simulate_restart_node\<close>).
\<close>

theorem simulate_call:
  assumes contract: "caller_contract initial_configuration state action"
  assumes copies: "copies_ok initial_configuration state"
  assumes recorded: "recorded_ok state"
  assumes writer: "writer_target_ok state"
  assumes finite_copies: "copies_finite state"
  assumes rise: "\<And>inner path. action = Java_Writer_completeCommit inner path \<Longrightarrow>
    write_action inner \<Longrightarrow> action_contract initial_configuration state inner \<Longrightarrow>
    java_pending state (action_node inner) = Some inner
    \<and> \<not> java_failed state (action_node inner)
    \<and> path \<in> java_remaining state (action_node inner) \<Longrightarrow>
    java_remaining state (action_node inner) \<noteq> {path} \<Longrightarrow>
    stored_node state (action_node inner) \<longrightarrow> more_rise_bounds initial_configuration state inner path"
  assumes rise_last: "\<And>inner path. action = Java_Writer_completeCommit inner path \<Longrightarrow>
    write_action inner \<Longrightarrow> action_contract initial_configuration state inner \<Longrightarrow>
    java_pending state (action_node inner) = Some inner
    \<and> \<not> java_failed state (action_node inner)
    \<and> path \<in> java_remaining state (action_node inner) \<Longrightarrow>
    java_remaining state (action_node inner) = {path} \<Longrightarrow>
    last_rise initial_configuration state inner path"
  assumes start_rise: "guarantee_ahead_ok initial_configuration state"
  shows "\<exists>next_abstract_state.
           abstract_moves initial_configuration abstract_state next_abstract_state
           \<and> linked initial_configuration (java_call state action) next_abstract_state
           \<and> ((\<forall>leader new_term version new_value new_config previous_config.
                 action = Java_CoordinationState_handleClientValue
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
    by (rule caller_contract_action[OF False contract copies recorded])
  have start_facts: "\<And>node new_role paths read_state. action = Java_GatewayMetaState_start
                                                                   node
                                                                   new_role
                                                                   paths
                                                                   read_state \<Longrightarrow>
    restart_contract state node paths read_state \<and> guarantee_ahead_ok initial_configuration state"
    using contract start_rise by simp
  show ?thesis by (rule simulate_plain_call[OF contract_action False copies finite_copies start_facts])
next
  case step: True
  have stutter: "java_call state action = state
                 \<or> (\<exists>node pending remaining failed.
                      java_call state action = java_with_write state node pending remaining failed)
                 \<Longrightarrow> ?thesis"
  proof -
    assume "java_call state action = state
            \<or> (\<exists>node pending remaining failed.
                 java_call state action = java_with_write state node pending remaining failed)"
    then have "linked initial_configuration (java_call state action) abstract_state" using link by auto
    then show ?thesis by (intro exI[of _ abstract_state]) (simp add: abstract_moves_def)
  qed
  show ?thesis
    using step
  proof (cases rule: write_step_cases)
    case (Java_Writer_prepareCommit inner)
    from contract have prepare_contract: "caller_contract
                                              initial_configuration
                                              state
                                              (Java_Writer_prepareCommit inner)"
      using Java_Writer_prepareCommit by simp
    from caller_contract_prepare[OF prepare_contract copies recorded]
    have inner_write: "write_action inner"
      and inner_contract: "action_contract initial_configuration state inner" by simp_all
    have result: "java_call state action = state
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
    from result show ?thesis
    proof (elim disjE)
      assume "java_call state action = state"
      then show ?thesis by (intro stutter) simp
    next
      assume "\<exists>target. java_call state action
              = java_with_write
                    state
                    (action_node inner)
                    (Some (inner, target))
                    (writer_paths state inner)
                    False"
      then show ?thesis by (intro stutter) blast
    next
      assume starting: "is_start inner
                        \<and> java_started state (action_node inner)
                        \<and> java_call state action
                          = java_to_starting
                                state
                                (action_node inner)
                                inner
                                (writer_paths state inner)"
      then obtain node new_role paths read_state where inner_def: "inner = Java_GatewayMetaState_start
                                                                               node
                                                                               new_role
                                                                               paths
                                                                               read_state"
        by (cases inner) simp_all
      show ?thesis
      proof -
        have started: "java_started state node" using starting inner_def by simp
        have alive: "\<not> java_decommissioned state node" using started by simp
        have target: "start_target initial_configuration state node read_state"
          using inner_contract inner_def by simp
        have restart: "restart_contract state node paths read_state"
          using prepare_contract inner_def by (simp del: java_call.simps)
        have read_start: "start_on_disk_state inner = read_state" using inner_def by simp
        have rise_g: "java_started state node \<Longrightarrow>
            ahead_ok
                initial_configuration
                (java_messages state)
                (java_persisted_state state node)
                (node_guarantee_state state node)"
          using start_rise unfolding guarantee_ahead_ok_def by blast
        have read_rise: "java_started state node \<Longrightarrow>
            ahead_ok
                initial_configuration
                (java_messages state)
                (node_guarantee_state state node)
                read_state"
          using start_rise restart unfolding guarantee_ahead_ok_def by blast
        from simulate_restart_reads_coordinating[OF target alive refl rise_g read_rise,
                                                  where ephemeral = "Suc (ephemeral_id (java_memory state node))" and paths = paths]
        obtain next_abstract where silent: "(silent_transition initial_configuration)\<^sup>*\<^sup>* abstract_state next_abstract"
          and start_link: "linked
                               initial_configuration
                               (java_start
                                    state
                                    node
                                    ((memory_of_persisted_state Coordinating_Only read_state)
                                     \<lparr>ephemeral_id := Suc (ephemeral_id (java_memory state node))\<rparr>)
                                    paths
                                    (java_recorded state node))
                               next_abstract"
          and sent: "publications_sent next_abstract = publications_sent abstract_state" by blast
        have starting_link: "linked
                                 initial_configuration
                                 (java_to_starting state node inner (writer_paths state inner))
                                 next_abstract"
          by (rule linked_to_starting[OF started read_start refl start_link])
        have call_eq: "java_call state action
                       = java_to_starting state node inner (writer_paths state inner)"
          using starting inner_def by simp
        have "linked initial_configuration (java_call state action) next_abstract" using starting_link call_eq by simp
        then show ?thesis
          by (intro exI[of _ next_abstract]) (use silent sent in \<open>auto simp: abstract_moves_def\<close>)
      qed
    qed
  next
    case (Java_Writer_completeCommit inner path)
    from contract have inner_write: "write_action inner"
      and inner_contract: "action_contract initial_configuration state inner"
      and pending: "java_pending state (action_node inner) = Some inner"
      using Java_Writer_completeCommit by simp_all
    have started: "java_started state (action_node inner)" by (rule java_pending_started) (simp add: pending)
    have alive: "\<not> java_decommissioned state (action_node inner)" using started by simp
    show ?thesis
    proof (cases "java_pending state (action_node inner) = Some inner
                  \<and> \<not> java_failed state (action_node inner)
                  \<and> path \<in> java_remaining state (action_node inner)")
      case False
      then have "java_call state (Java_Writer_completeCommit inner path) = state" by (auto simp: Let_def)
      then show ?thesis using Java_Writer_completeCommit by (intro stutter) simp
    next
      case guard: True
      then have nf: "\<not> java_failed state (action_node inner)"
        and pa: "path \<in> java_remaining state (action_node inner)" by simp_all
      show ?thesis
      proof (cases "java_remaining state (action_node inner) = {path}")
        case not_last: False
        have eq: "java_call state action
                  = java_with_write
                        (java_with_copies
                             state
                             (action_node inner)
                             ((java_copies state (action_node inner))
                              (path \<mapsto> complete_target state inner)))
                        (action_node inner)
                        (Some (inner, complete_target state inner))
                        (java_remaining state (action_node inner) - {path})
                        False"
          using complete_commit_more[OF writer pending nf pa not_last] Java_Writer_completeCommit by simp
        show ?thesis
        proof (cases "stored_node state (action_node inner)")
          case not_stored: False
          have "linked initial_configuration (java_call state action) abstract_state"
            using link not_stored by (simp add: eq linked_with_copies)
          then show ?thesis by (intro exI[of _ abstract_state]) (simp add: abstract_moves_def)
        next
          case stored: True
          have bounds_all: "more_rise_bounds initial_configuration state inner path"
            using rise[OF Java_Writer_completeCommit inner_write inner_contract guard not_last] stored by blast
          let ?guarantee = "guarantee_state
                              ((java_copies state (action_node inner))
                               (path \<mapsto> complete_target state inner))
                              (java_recorded state (action_node inner))"
          have ahead: "ahead_ok
                           initial_configuration
                           (java_messages state)
                           (java_persisted_state state (action_node inner)) ?guarantee"
            using bounds_all unfolding more_rise_bounds_def more_rise_def by blast
          have bounds: "java_running state (action_node inner) \<Longrightarrow> \<exists>startup_term startup_position.
                          startup_persisted (java_memory state (action_node inner)) = Some (startup_term, startup_position)
                          \<and> on_disk_term ?guarantee \<le> startup_term
                          \<and> on_disk_position ?guarantee \<le> startup_position"
            using bounds_all stored_node_running[OF _ stored] unfolding more_rise_bounds_def by blast
          have bounds_starting: "java_starting state (action_node inner) \<Longrightarrow>
                          on_disk_term ?guarantee \<le> current_term (java_memory state (action_node inner))
                          \<and> on_disk_position ?guarantee \<le> last_accepted_position (java_memory state (action_node inner))"
            using bounds_all unfolding more_rise_bounds_def by blast
          have msgs: "java_messages (java_call state action) = java_messages state" by (simp add: eq)
          have others: "\<And>other. other \<noteq> action_node inner \<Longrightarrow> java_node (java_call state action) other = java_node state other"
            by (simp add: eq java_node_with_write java_node_with_copies)
          have alive_new: "\<not> java_decommissioned (java_call state action) (action_node inner)" using started by (simp add: eq)
          have memory: "java_memory (java_call state action) (action_node inner) = java_memory state (action_node inner)"
            by (simp add: eq)
          have pers: "java_persisted_state (java_call state action) (action_node inner) = ?guarantee"
            using stored by (simp add: eq)
          from simulate_persisted_rise[OF started stored ahead bounds bounds_starting msgs others alive_new memory pers]
          obtain next_state where silent: "(silent_transition initial_configuration)\<^sup>*\<^sup>* abstract_state next_state"
            and next_link: "linked initial_configuration (java_call state action) next_state"
            and sent: "publications_sent next_state = publications_sent abstract_state" by blast
          show ?thesis by (intro exI[of _ next_state]) (use silent next_link sent in \<open>auto simp: abstract_moves_def\<close>)
        qed
      next
        case last: True
        let ?completed = "java_complete state inner"
        have eq_last: "java_call state action
                       = java_with_recorded
                             (java_with_copies
                                  (java_with_write ?completed (action_node inner) None {} False)
                                  (action_node inner)
                                  ((java_copies ?completed (action_node inner))
                                   (path \<mapsto> complete_target state inner)))
                             (action_node inner)
                             (writer_paths state inner)"
          using complete_commit_last[OF writer pending nf pa last] Java_Writer_completeCommit by simp
        from simulate_complete[OF inner_write inner_contract started copies finite_copies, of "action_node inner"]
        obtain abstract_after where moves_after: "abstract_moves
                                                      initial_configuration
                                                      abstract_state
                                                      abstract_after"
          and linked_after: "linked
                                 initial_configuration
                                 (java_with_write ?completed (action_node inner) None {} False)
                                 abstract_after"
          and sent_after: "publications_sent abstract_after = publications_sent abstract_state" by blast
        show ?thesis
        proof (cases "stored_node ?completed (action_node inner)")
          case not_stored: False
          have "linked initial_configuration (java_call state action) abstract_after"
            using linked_after not_stored by (simp add: eq_last linked_with_recorded linked_with_copies)
          then show ?thesis
            by (intro exI[of _ abstract_after]) (use moves_after sent_after Java_Writer_completeCommit in simp)
        next
          case stored: True
          have nonstart: "\<not> is_start inner"
          proof
            assume "is_start inner"
            then obtain start_node new_role paths read_state where inner_def:
              "inner = Java_GatewayMetaState_start start_node new_role paths read_state" by (cases inner) simp_all
            have "new_role \<noteq> Coordinating_Only" using inner_write inner_def by simp
            then show False using stored inner_def
              by (simp add: java_complete_start stored_node_def java_running_def java_starting_def java_start_def java_memory_def)
          qed
          have comp_eq: "?completed = java_call state inner" using nonstart by (rule java_complete_nonstart)
          have role_C: "node_role (java_memory ?completed (action_node inner)) = Coordinating_Only"
          proof (cases "java_running ?completed (action_node inner)")
            case True
            then show ?thesis using stored_node_running[OF True stored] by simp
          next
            case False
            with stored have "java_starting ?completed (action_node inner)" unfolding stored_node_def by blast
            then obtain paths loaded ephemeral where "java_node ?completed (action_node inner)
                                                      = Starting paths loaded ephemeral"
              unfolding java_starting_def by blast
            then show ?thesis by (simp add: java_memory_def)
          qed
          have role_state: "node_role (java_memory state (action_node inner)) = Coordinating_Only"
            using role_C write_call_role[OF inner_write nonstart, of state] comp_eq by simp
          obtain stored_target where target_stored: "java_target state (action_node inner) = Some stored_target"
            using java_pending_target[OF pending] by blast
          have target_some: "java_call_target state inner = Some stored_target"
            by (rule writer_target_call[OF writer pending target_stored nf nonstart])
          from coord_call_cases[OF role_state inner_write nonstart] target_some
          obtain leader position startup_term startup_position where
            inner_eq: "inner
                       = Java_CoordinationState_handleCommit (action_node inner) leader position"
            and startup: "startup_persisted (java_memory state (action_node inner)) = Some (startup_term, startup_position)"
            and replaced: "java_call_target state inner = Some (replaced_on_disk_state startup_term startup_position)"
            by auto
          have complete_eq: "complete_target state inner = replaced_on_disk_state startup_term startup_position"
            using replaced nonstart by (simp add: complete_target_def)
          have call_ne: "java_call state (Java_CoordinationState_handleCommit
                                              (action_node inner)
                                              leader
                                              position) \<noteq> state"
          proof
            assume eq_state: "java_call state (Java_CoordinationState_handleCommit
                                                   (action_node inner)
                                                   leader
                                                   position)
                              =
                               state"
            then have "java_call state inner = state" using inner_eq by simp
            then have "java_call_target state inner = None" by (simp add: java_write_target_def role_state startup)
            then show False using target_some by simp
          qed
          note fc = coord_commit_fields[OF role_state startup call_ne]
          have fc': "current_term (java_memory ?completed (action_node inner)) = current_term (java_memory state (action_node inner))"
            "last_accepted_position (java_memory ?completed (action_node inner)) = last_accepted_position (java_memory state (action_node inner))"
            "election_won (java_memory ?completed (action_node inner)) = election_won (java_memory state (action_node inner))"
            "join_votes (java_memory ?completed (action_node inner)) = join_votes (java_memory state (action_node inner))"
            "publish_votes (java_memory ?completed (action_node inner)) = publish_votes (java_memory state (action_node inner))"
            "startup_persisted (java_memory ?completed (action_node inner)) = None"
            "java_messages (java_call state inner) = java_messages state"
            using fc comp_eq inner_eq by (simp_all del: java_call.simps)
          have old_link: "persisted_state_link
                              initial_configuration
                              abstract_state
                              (action_node inner)
                              (java_memory state (action_node inner))
                              (java_persisted_state state (action_node inner))"
            using linkedD(8)[OF link alive] role_state by simp
          have old_facts:
            "position_term (last_accepted_position (java_memory state (action_node inner))) \<le> current_term (java_memory state (action_node inner))"
            "startup_term \<le> current_term (java_memory state (action_node inner))"
            "startup_position \<le> last_accepted_position (java_memory state (action_node inner))"
            using old_link role_state startup unfolding persisted_state_link_def by simp_all
          have no_votes: "\<not> election_won (java_memory state (action_node inner))"
            "join_votes (java_memory state (action_node inner)) = {}"
            "publish_votes (java_memory state (action_node inner)) = {}"
            using linkedD(7)[OF link alive] linkedD(9)[OF link alive] linkedD(10)[OF link alive] role_state by simp_all
          have lr: "last_rise initial_configuration state inner path"
            by (rule rise_last[OF Java_Writer_completeCommit inner_write inner_contract guard last])
          have last_eq: "last_state state inner path = java_call state action"
            using eq_last by (simp add: last_state_def)
          have ahead: "ahead_ok
                           initial_configuration
                           (java_messages state)
                           (java_persisted_state state (action_node inner))
                           (complete_target state inner)"
            and pers: "java_persisted_state (java_call state action) (action_node inner) = complete_target state inner"
            and started_final: "java_started (java_call state action) (action_node inner)"
            using lr unfolding last_rise_def last_eq by blast+
          have mem_final: "java_memory (java_call state action) (action_node inner) = java_memory ?completed (action_node inner)"
            by (simp add: eq_last)
          have msgs: "java_messages (java_call state action) = java_messages state"
            using fc'(7) by (simp add: eq_last)
          have others: "\<And>other. other \<noteq> action_node inner \<Longrightarrow> java_node (java_call state action) other = java_node state other"
            using Java_Writer_completeCommit by (intro java_call_other_node) simp
          have alive_new: "\<not> java_decommissioned (java_call state action) (action_node inner)" using started_final by simp
          have mem_term: "current_term (java_memory (java_call state action) (action_node inner))
                          = current_term (java_memory state (action_node inner))"
            "last_accepted_position (java_memory (java_call state action) (action_node inner))
             = last_accepted_position (java_memory state (action_node inner))"
            using mem_final fc'(1,2) by simp_all
          have role_final: "node_role (java_memory (java_call state action) (action_node inner)) = Coordinating_Only"
            using mem_final role_C by simp
          have won_final: "\<not> election_won (java_memory (java_call state action) (action_node inner))"
            "join_votes (java_memory (java_call state action) (action_node inner)) = {}"
            "publish_votes (java_memory (java_call state action) (action_node inner)) = {}"
            using mem_final fc'(3,4,5) no_votes by simp_all
          have startup_final: "startup_persisted (java_memory (java_call state action) (action_node inner)) = None"
            using mem_final fc'(6) by simp
          have mem1: "position_term (last_accepted_position (java_memory (java_call state action) (action_node inner)))
                      \<le> current_term (java_memory (java_call state action) (action_node inner))"
            using mem_term old_facts(1) by simp
          have mem2: "on_disk_term (complete_target state inner) \<le> current_term (java_memory (java_call state action) (action_node inner))"
            "on_disk_position (complete_target state inner)
             \<le> last_accepted_position (java_memory (java_call state action) (action_node inner))"
            using mem_term old_facts(2,3) complete_eq by (simp_all add: replaced_on_disk_state_def)
          have mem3: "\<And>startup_term startup_position.
              startup_persisted (java_memory (java_call state action) (action_node inner)) = Some (startup_term, startup_position) \<Longrightarrow>
              on_disk_term (complete_target state inner) \<le> startup_term
              \<and> on_disk_position (complete_target state inner) \<le> startup_position
              \<and> position_term startup_position \<le> on_disk_term (complete_target state inner)
              \<and> startup_term \<le> current_term (java_memory (java_call state action) (action_node inner))
              \<and> startup_position \<le> last_accepted_position (java_memory (java_call state action) (action_node inner))"
            using startup_final by simp
          from simulate_new_state[OF started ahead msgs others alive_new pers role_final won_final(1) won_final(2) won_final(3)
                                     mem1 mem2(1) mem2(2) mem3]
          obtain next_state where silent: "(silent_transition initial_configuration)\<^sup>*\<^sup>* abstract_state next_state"
            and next_link: "linked initial_configuration (java_call state action) next_state"
            and sent: "publications_sent next_state = publications_sent abstract_state" by blast
          show ?thesis by (intro exI[of _ next_state]) (use silent next_link sent in \<open>auto simp: abstract_moves_def\<close>)
        qed
      qed
    qed
  next
    case (Java_Writer_completeCommit_fails inner)
    show ?thesis by (rule stutter) (use Java_Writer_completeCommit_fails in \<open>auto simp: Let_def split: if_splits\<close>)
  qed
qed

end

lemma java_reachable_config:
  assumes "java_reachable initial_configuration state"
  shows "initial_configuration \<subseteq> range ConfigNode"
  using assms by induction simp_all

lemma copies_finite_java_initial: "copies_finite java_initial" by (rule copies_finite_initial)

lemma recorded_ok_java_initial: "recorded_ok java_initial" by (rule recorded_ok_initial)

lemma stale_copies_ok_java_initial: "stale_copies_ok java_initial"
  by (simp add: stale_copies_ok_def java_initial_def java_copies_def)

lemma copies_ok_initial: "copies_ok initial_configuration java_initial"
  by (simp add: copies_ok_def java_initial_def java_started_def java_copies_def)

text \<open>
  What holds of every reachable state of the Java model. The state is linked to a reachable abstract state; the
  values that the nodes hold are published (\<open>Values\<close>); and the paths of every node hold nothing but legitimate copies
  (\<open>copies_ok\<close>), which is what lets a restart read any paths that hold the persisted state, and finitely many
  different copies (\<open>copies_finite\<close>), which is what lets a restart read any paths at all. They are
  proved together, because a restart is simulated from \<open>copies_ok\<close>, and \<open>copies_ok\<close> is preserved from the link and the
  values.
\<close>

theorem java_invariants:
  assumes reach: "java_reachable initial_configuration state"
  shows "copies_ok initial_configuration state
         \<and> recorded_ok state
         \<and> writer_target_ok state
         \<and> writer_progress_ok state
         \<and> values_published state
         \<and> (\<exists>abstract_state. abstract_model.abstract_reachable initial_configuration abstract_state
                             \<and> linked initial_configuration state abstract_state)
         \<and> copies_finite state
         \<and> derived_ok state
         \<and> stale_copies_ok state
         \<and> completed_ok state
         \<and> nonstale_agree_ok state
         \<and> messages_bounded_ok state
         \<and> recorded_meets_ok state
         \<and> copies_bounded_ok state
         \<and> pending_shape_ok state"
  using reach
proof (induction rule: java_reachable.induct)
  case init
  show ?case
    by (intro conjI copies_ok_initial recorded_ok_java_initial writer_target_ok_initial writer_progress_ok_initial
              values_published_initial
              copies_finite_java_initial derived_ok_initial stale_copies_ok_java_initial completed_ok_initial
              nonstale_agree_ok_java_initial messages_bounded_ok_java_initial
              recorded_meets_ok_initial copies_bounded_ok_initial pending_shape_ok_initial
              exI[of _ "abstract_model.bootstrapped initial_configuration"])
       (rule abstract_model.abstract_reachable.boot[OF init.hyps(2)], rule linked_initial)
next
  case (advance state action)
  then obtain abstract_state where inv: "copies_ok initial_configuration state" "recorded_ok state" "writer_target_ok state"
    "writer_progress_ok state" "values_published state"
    and abstract_state: "abstract_model.abstract_reachable initial_configuration abstract_state"
    "linked initial_configuration state abstract_state"
    and finite_inv: "copies_finite state" and derived_inv: "derived_ok state" and stale_inv: "stale_copies_ok state"
    and completed_inv: "completed_ok state" and agree_inv: "nonstale_agree_ok state"
    and bounded_inv: "messages_bounded_ok state"
    and meets_inv: "recorded_meets_ok state" and copies_bounded_inv: "copies_bounded_ok state"
    and pending_inv: "pending_shape_ok state" by blast
  have contract: "java_call state action \<noteq> state \<longrightarrow> caller_contract
                                                       initial_configuration
                                                       state
                                                       action"
    using advance.hyps(2) .
  have config: "initial_configuration \<subseteq> range ConfigNode" by (rule java_reachable_config[OF advance.hyps(1)])
  have nonempty: "initial_configuration \<noteq> {}"
    using abstract_state(1) abstract_model.abstract_reachable_nonempty by blast
  have nonstale: "initial_configuration \<noteq> stale_config" using config by (auto simp: stale_config_def)
  interpret simulation initial_configuration state abstract_state by (unfold_locales; fact)
  interpret copies_state initial_configuration state abstract_state
    by (unfold_locales) (use inv finite_inv derived_inv stale_inv completed_inv agree_inv pending_inv nonstale in simp_all)
  interpret copies_state_bounds initial_configuration state abstract_state
    by (unfold_locales) (use meets_inv copies_bounded_inv in simp_all)
  have rise_bounds: "\<And>inner path. action = Java_Writer_completeCommit inner path \<Longrightarrow>
      write_action inner \<Longrightarrow> action_contract initial_configuration state inner \<Longrightarrow>
      java_pending state (action_node inner) = Some inner
      \<and> \<not> java_failed state (action_node inner)
      \<and> path \<in> java_remaining state (action_node inner) \<Longrightarrow>
      java_remaining state (action_node inner) \<noteq> {path} \<Longrightarrow>
      stored_node state (action_node inner) \<longrightarrow> more_rise_bounds
                                                  initial_configuration
                                                  state
                                                  inner
                                                  path"
    using more_rise_bounds_holds by blast
  have rise_values: "\<And>inner path. action = Java_Writer_completeCommit inner path \<Longrightarrow>
      write_action inner \<Longrightarrow> action_contract initial_configuration state inner \<Longrightarrow>
      java_pending state (action_node inner) = Some inner
      \<and> \<not> java_failed state (action_node inner)
      \<and> path \<in> java_remaining state (action_node inner) \<Longrightarrow>
      java_remaining state (action_node inner) \<noteq> {path} \<Longrightarrow>
      stored_node state (action_node inner) \<longrightarrow> more_rise initial_configuration state inner path"
    using more_rise_bounds_holds unfolding more_rise_bounds_def by blast
  have rise_last: "\<And>inner path. action = Java_Writer_completeCommit inner path \<Longrightarrow>
      write_action inner \<Longrightarrow> action_contract initial_configuration state inner \<Longrightarrow>
      java_pending state (action_node inner) = Some inner
      \<and> \<not> java_failed state (action_node inner)
      \<and> path \<in> java_remaining state (action_node inner) \<Longrightarrow>
      java_remaining state (action_node inner) = {path} \<Longrightarrow>
      last_rise initial_configuration state inner path"
    using last_rise_holds by blast
  have finite_next: "copies_finite (java_call state action)" by (rule copies_finite_call[OF finite_inv])
  have copies_next: "copies_ok initial_configuration (java_call state action)"
    by (rule copies_ok_call[OF contract])
  have recorded_next: "recorded_ok (java_call state action)"
    by (rule recorded_ok_call[OF contract])
  have writer_next: "writer_target_ok (java_call state action)"
    by (rule writer_target_ok_call[OF contract])
  have progress_next: "writer_progress_ok (java_call state action)"
    by (rule writer_progress_ok_call[OF contract])
  have derived_next: "derived_ok (java_call state action)"
    by (rule derived_ok_call[OF contract])
  have stale_next: "stale_copies_ok (java_call state action)"
    by (rule stale_copies_ok_call[OF contract])
  have completed_next: "completed_ok (java_call state action)"
    by (rule completed_ok_call[OF contract])
  have agree_next: "nonstale_agree_ok (java_call state action)"
    by (rule nonstale_agree_ok_call[OF contract])
  have bounded_next: "messages_bounded_ok (java_call state action)"
    by (rule messages_bounded_ok_call[OF bounded_inv contract])
  have meets_next: "recorded_meets_ok (java_call state action)"
    by (rule recorded_meets_ok_call[OF contract])
  have copies_bounded_next: "copies_bounded_ok (java_call state action)"
    by (rule copies_bounded_ok_call[OF contract])
  have values_next: "values_published (java_call state action)"
    by (rule values_published_call[OF inv(5) contract inv(1) inv(2) inv(3) finite_inv rise_values rise_last guarantee_ahead_holds])
  have pending_next: "pending_shape_ok (java_call state action)"
    by (rule pending_shape_ok_call[OF contract])
  show ?case
  proof (cases "java_call state action = state")
    case True
    then show ?thesis
      using inv abstract_state finite_inv derived_inv stale_inv completed_inv agree_inv bounded_inv meets_inv copies_bounded_inv pending_inv
      by (intro conjI) (simp_all, blast)
  next
    case False
    from simulate_call[OF contract[rule_format, OF False] inv(1) inv(2) inv(3) finite_inv rise_bounds rise_last guarantee_ahead_holds]
    obtain next_abstract_state where
      step: "abstract_moves initial_configuration abstract_state next_abstract_state"
      and link: "linked initial_configuration (java_call state action) next_abstract_state" by blast
    have "abstract_model.abstract_reachable initial_configuration next_abstract_state"
      using abstract_state(1) step by (rule abstract_moves_reachable)
    with link show ?thesis using copies_next recorded_next writer_next progress_next values_next finite_next derived_next stale_next completed_next agree_next bounded_next meets_next copies_bounded_next pending_next by blast
  qed
qed

theorem java_refinement:
  assumes reach: "java_reachable initial_configuration state"
  shows "\<exists>abstract_state. abstract_model.abstract_reachable initial_configuration abstract_state
                          \<and> linked initial_configuration state abstract_state"
  using java_invariants[OF reach] by blast

theorem java_copies_ok:
  assumes reach: "java_reachable initial_configuration state"
  shows "copies_ok initial_configuration state"
  using java_invariants[OF reach] by blast

theorem java_recorded_ok:
  assumes reach: "java_reachable initial_configuration state"
  shows "recorded_ok state"
  using java_invariants[OF reach] by blast

theorem java_copies_finite:
  assumes reach: "java_reachable initial_configuration state"
  shows "copies_finite state"
  using java_invariants[OF reach] by blast

theorem java_writer_target_ok:
  assumes reach: "java_reachable initial_configuration state"
  shows "writer_target_ok state"
  using java_invariants[OF reach] by blast

theorem java_writer_progress_ok:
  assumes reach: "java_reachable initial_configuration state"
  shows "writer_progress_ok state"
  using java_invariants[OF reach] by blast

theorem java_values_published:
  assumes reach: "java_reachable initial_configuration state"
  shows "values_published state"
  using java_invariants[OF reach] by blast

theorem java_derived_ok:
  assumes reach: "java_reachable initial_configuration state"
  shows "derived_ok state"
  using java_invariants[OF reach] by blast

theorem java_stale_copies_ok:
  assumes reach: "java_reachable initial_configuration state"
  shows "stale_copies_ok state"
  using java_invariants[OF reach] by blast

theorem java_completed_ok:
  assumes reach: "java_reachable initial_configuration state"
  shows "completed_ok state"
  using java_invariants[OF reach] by blast

text \<open>
  Non-stale copies on the paths of one node that have the same rank (\<open>on_disk_state_order\<close>: position, whether the accepted configuration is empty,
  whether the state is committed, whether it is stale) and the same term have the same value, accepted configuration and
  committed configuration (\<open>copies_agree\<close>). The same holds between the persisted state of a started node and any copy on its paths.
\<close>

theorem java_nonstale_agree_ok:
  assumes reach: "java_reachable initial_configuration state"
  shows "nonstale_agree_ok state"
  using java_invariants[OF reach] by blast

text \<open>
  What a node emitted under a master role is bounded by what it has persisted (\<open>messages_bounded_ok\<close>): every vote (\<open>Join_Msg\<close>) and
  every response to a publish request (\<open>Response_Msg\<close>) in the message soup that a node sent with the role \<open>Master_Eligible\<close>
  carries a term and a position that are at most the term and the position of \<open>java_persisted_state\<close> of the node, for as long as the
  node has not been decommissioned, whatever role it has been restarted into. Publish requests and commits are not bounded.
\<close>

theorem java_messages_bounded_ok:
  assumes reach: "java_reachable initial_configuration state"
  shows "messages_bounded_ok state"
  using java_invariants[OF reach] by blast

text \<open>
  The recorded paths of a node that has started are empty or meet its active paths, and while it has a write pending they meet the paths of the
  write (\<open>recorded_meets_ok\<close>). The copies on the paths of a pending write are at most its target, and the copies on the active paths of a running
  coordinating-only node are at most the term and position that it read when it started (\<open>copies_bounded_ok\<close>).
\<close>

theorem java_recorded_meets_ok:
  assumes reach: "java_reachable initial_configuration state"
  shows "recorded_meets_ok state"
  using java_invariants[OF reach] by blast

theorem java_copies_bounded_ok:
  assumes reach: "java_reachable initial_configuration state"
  shows "copies_bounded_ok state"
  using java_invariants[OF reach] by blast

theorem java_persisted_state_copy_agree:
  assumes reach: "java_reachable initial_configuration state"
  assumes copy: "java_copies state node path = Some copy"
  shows "copies_agree (java_persisted_state state node) copy"
proof -
  from java_invariants[OF reach] obtain abstract_state where
    inv: "copies_ok initial_configuration state"
    and link: "linked initial_configuration state abstract_state"
    and reach_abstract: "abstract_model.abstract_reachable initial_configuration abstract_state"
    by blast
  have boot: "initial_configuration \<noteq> {}" using reach_abstract abstract_model.abstract_reachable_nonempty by blast
  show ?thesis
    by (rule persisted_state_copy_agree[OF linkedD(4)[OF link] boot])
       (use inv copy in \<open>unfold copies_ok_def, blast\<close>)
qed

text \<open>
  The facts about a step of a write that is not the last that \<open>simulate_call\<close> asks for (\<open>more_rise_bounds\<close>), for every reachable state.
\<close>

theorem java_rise_bounds:
  assumes reach: "java_reachable initial_configuration state"
  shows "\<And>action inner path. action = Java_Writer_completeCommit inner path \<Longrightarrow>
      write_action inner \<Longrightarrow> action_contract initial_configuration state inner \<Longrightarrow>
      java_pending state (action_node inner) = Some inner
      \<and> \<not> java_failed state (action_node inner)
      \<and> path \<in> java_remaining state (action_node inner) \<Longrightarrow>
      java_remaining state (action_node inner) \<noteq> {path} \<Longrightarrow>
      stored_node state (action_node inner) \<longrightarrow> more_rise_bounds
                                                  initial_configuration
                                                  state
                                                  inner
                                                  path"
proof -
  from java_invariants[OF reach] obtain abstract_state where inv: "copies_ok initial_configuration state" "recorded_ok state"
    "writer_target_ok state" "writer_progress_ok state" "values_published state"
    and abstract_state: "abstract_model.abstract_reachable initial_configuration abstract_state"
    "linked initial_configuration state abstract_state"
    and finite_inv: "copies_finite state" and derived_inv: "derived_ok state" and stale_inv: "stale_copies_ok state"
    and completed_inv: "completed_ok state" and agree_inv: "nonstale_agree_ok state"
    and meets_inv: "recorded_meets_ok state" and copies_bounded_inv: "copies_bounded_ok state"
    and pending_inv: "pending_shape_ok state" by blast
  have config: "initial_configuration \<subseteq> range ConfigNode" by (rule java_reachable_config[OF reach])
  have nonstale: "initial_configuration \<noteq> stale_config" using config by (auto simp: stale_config_def)
  have nonempty: "initial_configuration \<noteq> {}"
    using abstract_state(1) abstract_model.abstract_reachable_nonempty by blast
  interpret simulation initial_configuration state abstract_state by (unfold_locales; fact)
  interpret copies_state initial_configuration state abstract_state
    by (unfold_locales) (use inv finite_inv derived_inv stale_inv completed_inv agree_inv pending_inv nonstale in simp_all)
  interpret copies_state_bounds initial_configuration state abstract_state
    by (unfold_locales) (use meets_inv copies_bounded_inv in simp_all)
  show "\<And>action inner path. action = Java_Writer_completeCommit inner path \<Longrightarrow>
      write_action inner \<Longrightarrow> action_contract initial_configuration state inner \<Longrightarrow>
      java_pending state (action_node inner) = Some inner
      \<and> \<not> java_failed state (action_node inner)
      \<and> path \<in> java_remaining state (action_node inner) \<Longrightarrow>
      java_remaining state (action_node inner) \<noteq> {path} \<Longrightarrow>
      stored_node state (action_node inner) \<longrightarrow> more_rise_bounds
                                                  initial_configuration
                                                  state
                                                  inner
                                                  path"
    using more_rise_bounds_holds by blast
qed

text \<open>
  The guarantee state of every node that has started is ahead of its persisted state, and a restart that meets the contract reads a state ahead of it (\<open>guarantee_ahead_ok\<close>), for every reachable state: what
  the first step of a start, and a start that writes nothing, ask of the rise of the persisted state of a node that reads the one that its paths guarantee.
\<close>

theorem java_guarantee_ahead:
  assumes reach: "java_reachable initial_configuration state"
  shows "guarantee_ahead_ok initial_configuration state"
proof -
  from java_invariants[OF reach] obtain abstract_state where inv: "copies_ok initial_configuration state" "recorded_ok state"
    "writer_target_ok state" "writer_progress_ok state" "values_published state"
    and abstract_state: "abstract_model.abstract_reachable initial_configuration abstract_state"
    "linked initial_configuration state abstract_state"
    and finite_inv: "copies_finite state" and derived_inv: "derived_ok state" and stale_inv: "stale_copies_ok state"
    and completed_inv: "completed_ok state" and agree_inv: "nonstale_agree_ok state"
    and pending_inv: "pending_shape_ok state" by blast
  have config: "initial_configuration \<subseteq> range ConfigNode" by (rule java_reachable_config[OF reach])
  have nonstale: "initial_configuration \<noteq> stale_config" using config by (auto simp: stale_config_def)
  have nonempty: "initial_configuration \<noteq> {}"
    using abstract_state(1) abstract_model.abstract_reachable_nonempty by blast
  interpret simulation initial_configuration state abstract_state by (unfold_locales; fact)
  interpret copies_state initial_configuration state abstract_state
    by (unfold_locales) (use inv finite_inv derived_inv stale_inv completed_inv agree_inv pending_inv nonstale in simp_all)
  show ?thesis by (rule guarantee_ahead_holds)
qed

text \<open>
  The facts about the last step of a write that \<open>simulate_call\<close> and \<open>values_published_call\<close> ask for (\<open>last_rise\<close>), for every reachable state.
\<close>

theorem java_rise_last:
  assumes reach: "java_reachable initial_configuration state"
  shows "\<And>action inner path. action = Java_Writer_completeCommit inner path \<Longrightarrow>
      write_action inner \<Longrightarrow> action_contract initial_configuration state inner \<Longrightarrow>
      java_pending state (action_node inner) = Some inner
      \<and> \<not> java_failed state (action_node inner)
      \<and> path \<in> java_remaining state (action_node inner) \<Longrightarrow>
      java_remaining state (action_node inner) = {path} \<Longrightarrow>
      last_rise initial_configuration state inner path"
proof -
  from java_invariants[OF reach] obtain abstract_state where inv: "copies_ok initial_configuration state" "recorded_ok state"
    "writer_target_ok state" "writer_progress_ok state" "values_published state"
    and abstract_state: "abstract_model.abstract_reachable initial_configuration abstract_state"
    "linked initial_configuration state abstract_state"
    and finite_inv: "copies_finite state" and derived_inv: "derived_ok state" and stale_inv: "stale_copies_ok state"
    and completed_inv: "completed_ok state" and agree_inv: "nonstale_agree_ok state"
    and meets_inv: "recorded_meets_ok state" and copies_bounded_inv: "copies_bounded_ok state"
    and pending_inv: "pending_shape_ok state" by blast
  have config: "initial_configuration \<subseteq> range ConfigNode" by (rule java_reachable_config[OF reach])
  have nonstale: "initial_configuration \<noteq> stale_config" using config by (auto simp: stale_config_def)
  have nonempty: "initial_configuration \<noteq> {}"
    using abstract_state(1) abstract_model.abstract_reachable_nonempty by blast
  interpret simulation initial_configuration state abstract_state by (unfold_locales; fact)
  interpret copies_state initial_configuration state abstract_state
    by (unfold_locales) (use inv finite_inv derived_inv stale_inv completed_inv agree_inv pending_inv nonstale in simp_all)
  show "\<And>action inner path. action = Java_Writer_completeCommit inner path \<Longrightarrow>
      write_action inner \<Longrightarrow> action_contract initial_configuration state inner \<Longrightarrow>
      java_pending state (action_node inner) = Some inner
      \<and> \<not> java_failed state (action_node inner)
      \<and> path \<in> java_remaining state (action_node inner) \<Longrightarrow>
      java_remaining state (action_node inner) = {path} \<Longrightarrow>
      last_rise initial_configuration state inner path"
    using last_rise_holds by blast
qed

theorem java_rise:
  assumes reach: "java_reachable initial_configuration state"
  shows "\<And>action inner path. action = Java_Writer_completeCommit inner path \<Longrightarrow>
      write_action inner \<Longrightarrow> action_contract initial_configuration state inner \<Longrightarrow>
      java_pending state (action_node inner) = Some inner
      \<and> \<not> java_failed state (action_node inner)
      \<and> path \<in> java_remaining state (action_node inner) \<Longrightarrow>
      java_remaining state (action_node inner) \<noteq> {path} \<Longrightarrow>
      stored_node state (action_node inner) \<longrightarrow> more_rise initial_configuration state inner path"
  using java_rise_bounds[OF reach] unfolding more_rise_bounds_def by blast

end
