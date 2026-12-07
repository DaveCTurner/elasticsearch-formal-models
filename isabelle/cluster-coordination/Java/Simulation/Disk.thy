theory Disk
  imports "../Link"
begin

section \<open>Catching up an abstract node\<close>

text \<open>
  The abstract node of a node that is not master-eligible is the state that the node read at
  startup. It stays there, however far the worker of the node writes to disk, because nobody counts
  the votes of such a node. When the node restarts, whatever its new role, it votes from what is on
  its on-disk state, so the abstract node must catch up: it takes up to three transitions of the abstract
  model, because the term on disk may be ahead of the term of the position on disk. If the node
  accepted a publication and then joined a later term before its worker ran, then the worker writes
  the later term first. The abstract model cannot accept a publication of an earlier term, so it
  accepts the publication first, in the earlier term, and then joins the later term. Nothing outside
  the node can see the order of those writes.

  \<open>advance_term\<close> is a join that raises the term of the node, if it has to. \<open>accept_publication\<close> is
  the acceptance of a publication that was sent.
\<close>

definition advance_term :: "abstract_state \<Rightarrow> node \<Rightarrow> nat \<Rightarrow> abstract_state" where
  "advance_term abstract_state node new_term =
    (if current_term_of abstract_state node < new_term
     then abstract_state\<lparr>
       current_term_of := (current_term_of abstract_state)(node := new_term),
       joins_sent      := insert (node, node, new_term, position_of_tip_of (publications_accepted abstract_state node))
                                 (joins_sent abstract_state)
     \<rparr>
     else abstract_state)"

definition accept_publication ::
  "config \<Rightarrow> abstract_state \<Rightarrow> node \<Rightarrow> publication_history \<Rightarrow> abstract_state" where
  "accept_publication initial_configuration abstract_state node publication_history =
    abstract_state\<lparr>
      publications_accepted           := (publications_accepted abstract_state)(node := publication_history),
      last_committed_configuration_of := (last_committed_configuration_of abstract_state)
                                           (node := previous_config_of_tip_of initial_configuration publication_history)
    \<rparr>"

lemma advance_term_steps:
  "(silent_transition initial_configuration)\<^sup>*\<^sup>* abstract_state (advance_term
                                                                     abstract_state
                                                                     node
                                                                     new_term)"
proof (cases "current_term_of abstract_state node < new_term")
  case True
  have step: "abstract_model.transition
                  initial_configuration
                  abstract_state
                  (abstract_state\<lparr>
                    current_term_of := (current_term_of abstract_state)(node := new_term),
                    joins_sent      := insert (node, node, new_term, position_of_tip_of (publications_accepted abstract_state node))
                                              (joins_sent abstract_state)
                  \<rparr>)"
    by (rule abstract_model.transition.start_join[OF True])
  have "silent_transition
            initial_configuration
            abstract_state
            (advance_term abstract_state node new_term)"
    using step True by (simp add: silent_transition_def advance_term_def)
  then show ?thesis by (rule r_into_rtranclp)
next
  case False
  then show ?thesis by (simp add: advance_term_def)
qed

lemma advance_term_fields:
  "current_term_of (advance_term abstract_state node new_term) node = max (current_term_of abstract_state node) new_term"
  "other_node \<noteq> node \<Longrightarrow>
    current_term_of (advance_term abstract_state node new_term) other_node = current_term_of abstract_state other_node"
  "publications_accepted (advance_term abstract_state node new_term) = publications_accepted abstract_state"
  "publications_sent (advance_term abstract_state node new_term) = publications_sent abstract_state"
  "publications_committed (advance_term abstract_state node new_term) = publications_committed abstract_state"
  "last_committed_configuration_of (advance_term abstract_state node new_term) = last_committed_configuration_of abstract_state"
  "elections_won (advance_term abstract_state node new_term) = elections_won abstract_state"
  by (simp_all add: advance_term_def max_def)

lemma accept_publication_step:
  assumes "publication_history \<in> publications_sent abstract_state"
    "term_of_tip_of publication_history = current_term_of abstract_state node"
    "position_of_tip_of (publications_accepted abstract_state node) < position_of_tip_of publication_history"
  shows "silent_transition
             initial_configuration
             abstract_state
             (accept_publication initial_configuration abstract_state node publication_history)"
  unfolding silent_transition_def accept_publication_def
  using abstract_model.transition.accept[OF assms(1) _ assms(3)] assms(2) by simp

lemma accept_publication_fields:
  "publications_accepted (accept_publication
                              initial_configuration
                              abstract_state
                              node
                              publication_history) node
   =
    publication_history"
  "other_node \<noteq> node \<Longrightarrow>
    publications_accepted (accept_publication
                               initial_configuration
                               abstract_state
                               node
                               publication_history) other_node
    =
     publications_accepted abstract_state other_node"
  "other_node \<noteq> node \<Longrightarrow>
    last_committed_configuration_of (accept_publication
                                         initial_configuration
                                         abstract_state
                                         node
                                         publication_history) other_node
    =
     last_committed_configuration_of abstract_state other_node"
  "current_term_of (accept_publication initial_configuration abstract_state node publication_history) = current_term_of abstract_state"
  "publications_sent (accept_publication
                          initial_configuration
                          abstract_state
                          node
                          publication_history)
   =
    publications_sent abstract_state"
  "elections_won (accept_publication initial_configuration abstract_state node publication_history) = elections_won abstract_state"
  by (simp_all add: accept_publication_def)

text \<open>
  Only \<open>position_zero\<close> normalizes to a position that is at most \<open>position_zero\<close>. This is a proof
  aid with no Java counterpart.
\<close>

lemma position_le_zero: "position \<le> position_zero \<Longrightarrow> position = position_zero"
  by (cases position) (auto simp: position_le_iff)

text \<open>
  The fields of the state that a node reads back from its on-disk state.
\<close>

lemma memory_of_persisted_state_fields[simp]:
  "current_term (memory_of_persisted_state role on_disk_state) = on_disk_term on_disk_state"
  "last_accepted_position (memory_of_persisted_state role on_disk_state) = on_disk_position on_disk_state"
  "last_accepted_value (memory_of_persisted_state role on_disk_state) = on_disk_value on_disk_state"
  "last_accepted_configuration (memory_of_persisted_state role on_disk_state) = on_disk_accepted_configuration on_disk_state"
  "last_committed_configuration (memory_of_persisted_state role on_disk_state) = on_disk_committed_configuration on_disk_state"
  "startup_persisted (memory_of_persisted_state role on_disk_state) =
    (if role = Coordinating_Only then Some (on_disk_term on_disk_state, on_disk_position on_disk_state) else None)"
  "join_votes (memory_of_persisted_state role on_disk_state) = {}"
  "publish_votes (memory_of_persisted_state role on_disk_state) = {}"
  "election_won (memory_of_persisted_state role on_disk_state) = False"
  "started_join_since_last_reboot (memory_of_persisted_state role on_disk_state) = False"
  "new_current_term_queued (memory_of_persisted_state role on_disk_state) = False"
  "new_state_queued (memory_of_persisted_state role on_disk_state) = False"
  "claimed_term (memory_of_persisted_state role on_disk_state) = None"
  "claimed_state (memory_of_persisted_state role on_disk_state) = None"
  by (simp_all add: memory_of_persisted_state_def)

lemma node_frame_trans:
  "node_frame first second node \<Longrightarrow> node_frame second third node \<Longrightarrow> node_frame first third node"
  unfolding node_frame_def by metis

lemma grows_trans: "grows first second \<Longrightarrow> grows second third \<Longrightarrow> grows first third"
  unfolding grows_def by blast

lemma node_frame_advance_term:
  "other_node \<noteq> node \<Longrightarrow> node_frame
                           abstract_state
                           (advance_term abstract_state node new_term)
                           other_node"
  unfolding node_frame_def advance_term_def abstract_model.active_leader_def by (auto split: if_splits)

lemma node_frame_accept_publication:
  "other_node \<noteq> node \<Longrightarrow>
    node_frame
        abstract_state
        (accept_publication initial_configuration abstract_state node publication_history)
        other_node"
  unfolding node_frame_def accept_publication_def abstract_model.active_leader_def by auto


text \<open>
  A persisted state that the abstract node is linked to is not ahead of the abstract node in any way that matters for
  catching up: it is trivially caught up with it.
\<close>

lemma persisted_state_catch_up_refl:
  assumes reach: "abstract_model.abstract_reachable initial_configuration abstract_state"
    and persisted_state: "memory_persisted_state_link
                              initial_configuration
                              abstract_state
                              node
                              (memory_of_persisted_state role node_persisted_state)"
  shows "persisted_state_catch_up initial_configuration abstract_state node node_persisted_state"
proof -
  have term_eq: "on_disk_term node_persisted_state = current_term_of abstract_state node"
    and tip: "on_disk_position node_persisted_state = position_of_tip_of (publications_accepted abstract_state node)"
    and configs: "persisted_state_configs_ok
                      initial_configuration
                      abstract_state
                      node
                      node_persisted_state"
    using persisted_state unfolding memory_persisted_state_link_configs_ok by simp_all
  have "position_term (on_disk_position node_persisted_state) \<le> on_disk_term node_persisted_state"
  proof (cases "publications_accepted abstract_state node = []")
    case True
    then show ?thesis using tip by (auto split: if_splits)
  next
    case False
    have "position_term (on_disk_position node_persisted_state) = term_of_tip_of (publications_accepted abstract_state node)"
      using arg_cong[where f = position_term, OF tip] by simp
    then show ?thesis
      using single_state.accepted_term_current[OF single_state.accepted_term_current_invariant[OF reach], of node] term_eq by simp
  qed
  then show ?thesis using term_eq tip configs unfolding persisted_state_catch_up_def by simp
qed

text \<open>
  The abstract state to which a node catches up, from the state that it describes to the state that is on
  its persisted state. If the position on disk is the abstract node's, then the node only joins a later term, if the
  term on disk is later. Otherwise the position on disk is that of a publication that was sent, and
  the node joins the term of that publication, accepts it, and then joins the term on disk.
\<close>

definition catch_up ::
  "config \<Rightarrow> abstract_state \<Rightarrow> node \<Rightarrow> on_disk_state \<Rightarrow> abstract_state" where
  "catch_up initial_configuration abstract_state node node_persisted_state =
    (if on_disk_position node_persisted_state = position_of_tip_of (publications_accepted abstract_state node)
     then advance_term abstract_state node (on_disk_term node_persisted_state)
     else advance_term
              (accept_publication
                   initial_configuration
                   (advance_term
                        abstract_state
                        node
                        (position_term (on_disk_position node_persisted_state)))
                   node
                   (SOME publication_history. publication_history \<in> publications_sent abstract_state
                    \<and> position_of_tip_of publication_history = on_disk_position node_persisted_state))
              node
              (on_disk_term node_persisted_state))"

lemma catch_up_correct:
  assumes reach: "abstract_model.abstract_reachable initial_configuration abstract_state"
  assumes catch_up: "persisted_state_catch_up
                         initial_configuration
                         abstract_state
                         node
                         node_persisted_state"
  shows "(silent_transition initial_configuration)\<^sup>*\<^sup>* abstract_state
             (catch_up initial_configuration abstract_state node node_persisted_state)
         \<and> grows abstract_state (catch_up
                                     initial_configuration
                                     abstract_state
                                     node
                                     node_persisted_state)
         \<and> (\<forall>other_node. other_node \<noteq> node \<longrightarrow>
              node_frame
                  abstract_state
                  (catch_up initial_configuration abstract_state node node_persisted_state)
                  other_node)
         \<and> publications_sent (catch_up
                                  initial_configuration
                                  abstract_state
                                  node
                                  node_persisted_state)
           =
            publications_sent abstract_state
         \<and> (\<forall>other_role. memory_persisted_state_link
                             initial_configuration
                             (catch_up
                                  initial_configuration
                                  abstract_state
                                  node
                                  node_persisted_state)
                             node
                             (memory_of_persisted_state other_role node_persisted_state))"
proof -
  have term_le: "current_term_of abstract_state node \<le> on_disk_term node_persisted_state"
    and position_term_le: "position_term (on_disk_position node_persisted_state) \<le> on_disk_term node_persisted_state"
    and position_le: "position_of_tip_of (publications_accepted abstract_state node) \<le> on_disk_position node_persisted_state"
    and position_cases: "on_disk_position node_persisted_state = position_of_tip_of (publications_accepted abstract_state node)
                         \<or> ((\<exists>publication_history\<in>publications_sent abstract_state.
                                position_of_tip_of publication_history = on_disk_position node_persisted_state)
                            \<and> current_term_of abstract_state node \<le> position_term (on_disk_position node_persisted_state))"
    and stale_if_moved: "on_disk_position node_persisted_state \<noteq> position_of_tip_of (publications_accepted abstract_state node) \<Longrightarrow>
        on_disk_accepted_configuration node_persisted_state = stale_config
        \<and> on_disk_committed_configuration node_persisted_state = stale_config"
    and configs: "persisted_state_configs_ok
                      initial_configuration
                      abstract_state
                      node
                      node_persisted_state"
    using catch_up unfolding persisted_state_catch_up_def by blast+
  show ?thesis
  proof (cases "on_disk_position node_persisted_state = position_of_tip_of (publications_accepted abstract_state node)")
    case True
    have next_def: "catch_up initial_configuration abstract_state node node_persisted_state
                    = advance_term abstract_state node (on_disk_term node_persisted_state)"
      using True by (simp add: catch_up_def)
    have steps: "(silent_transition initial_configuration)\<^sup>*\<^sup>* abstract_state
                   (catch_up initial_configuration abstract_state node node_persisted_state)"
      unfolding next_def by (rule advance_term_steps)
    have frame: "\<And>other_node. other_node \<noteq> node \<Longrightarrow>
      node_frame
          abstract_state
          (catch_up initial_configuration abstract_state node node_persisted_state)
          other_node"
      unfolding next_def by (rule node_frame_advance_term)
    have sent: "publications_sent (catch_up
                                       initial_configuration
                                       abstract_state
                                       node
                                       node_persisted_state)
                =
                 publications_sent abstract_state"
      unfolding next_def by (rule advance_term_fields)
    have accepted: "publications_accepted (catch_up
                                               initial_configuration
                                               abstract_state
                                               node
                                               node_persisted_state)
                    =
                     publications_accepted abstract_state"
      and committed: "last_committed_configuration_of (catch_up
                                                           initial_configuration
                                                           abstract_state
                                                           node
                                                           node_persisted_state)
                      =
                       last_committed_configuration_of abstract_state"
      unfolding next_def by (simp_all add: advance_term_fields)
    have current: "current_term_of (catch_up
                                        initial_configuration
                                        abstract_state
                                        node
                                        node_persisted_state) node
                   =
                    on_disk_term node_persisted_state"
      unfolding next_def using term_le by (simp add: advance_term_fields max_def)
    have configs_next: "persisted_state_configs_ok
                            initial_configuration
                            (catch_up initial_configuration abstract_state node node_persisted_state)
                            node
                            node_persisted_state"
      using configs unfolding persisted_state_configs_ok_def accepted committed .
    have link: "\<And>other_role. memory_persisted_state_link
                                 initial_configuration
                                 (catch_up
                                      initial_configuration
                                      abstract_state
                                      node
                                      node_persisted_state)
                                 node
                                 (memory_of_persisted_state other_role node_persisted_state)"
      using current True accepted configs_next unfolding memory_persisted_state_link_configs_ok by simp
    show ?thesis using steps silent_transition_grows[OF steps] frame sent link by blast
  next
    case False
    from position_cases False
    have published: "\<exists>publication_history\<in>publications_sent abstract_state.
        position_of_tip_of publication_history = on_disk_position node_persisted_state"
      and start_le_position_term: "current_term_of abstract_state node \<le> position_term (on_disk_position node_persisted_state)" by blast+
    let ?publication = "SOME publication_history. publication_history \<in> publications_sent abstract_state
                        \<and> position_of_tip_of publication_history = on_disk_position node_persisted_state"
    have publication: "?publication \<in> publications_sent abstract_state"
      "position_of_tip_of ?publication = on_disk_position node_persisted_state"
      using someI_ex[of "\<lambda>publication_history. publication_history \<in> publications_sent abstract_state
                                               \<and> position_of_tip_of publication_history = on_disk_position node_persisted_state"] published by blast+
    let ?position_term = "position_term (on_disk_position node_persisted_state)"
    let ?joined = "advance_term abstract_state node ?position_term"
    let ?accepted = "accept_publication initial_configuration ?joined node ?publication"
    have next_def: "catch_up initial_configuration abstract_state node node_persisted_state
                    = advance_term ?accepted node (on_disk_term node_persisted_state)"
      using False by (simp add: catch_up_def)
    have position_nonzero: "?position_term \<noteq> 0"
    proof
      assume zero: "?position_term = 0"
      from published obtain history where history: "history \<in> publications_sent abstract_state"
        "position_of_tip_of history = on_disk_position node_persisted_state" by blast
      have "0 < term_of_tip_of history"
        by (rule publication_positive[OF single_state.empty_history_unpublished_invariant[OF reach]
                                         single_state.published_terms_positive_invariant[OF reach] history(1)])
      with history(2) zero show False by simp
    qed
    have joined_term: "current_term_of ?joined node = ?position_term"
      using start_le_position_term by (simp add: advance_term_fields max_def)
    have lt: "position_of_tip_of (publications_accepted ?joined node) < position_of_tip_of ?publication"
      using position_le False publication(2) by (simp add: advance_term_fields)
    have accept_step: "silent_transition initial_configuration ?joined ?accepted"
      by (rule accept_publication_step) (use publication joined_term lt advance_term_fields(4) in \<open>simp_all\<close>)
    have steps: "(silent_transition initial_configuration)\<^sup>*\<^sup>* abstract_state
                   (catch_up initial_configuration abstract_state node node_persisted_state)"
      unfolding next_def
    proof (rule rtranclp_trans[where y = ?accepted])
      show "(silent_transition initial_configuration)\<^sup>*\<^sup>* abstract_state ?accepted"
        by (rule rtranclp_trans[where y = ?joined]) (rule advance_term_steps, rule r_into_rtranclp[of "silent_transition initial_configuration", OF accept_step])
      show "(silent_transition initial_configuration)\<^sup>*\<^sup>* ?accepted (advance_term ?accepted node (on_disk_term node_persisted_state))"
        by (rule advance_term_steps)
    qed
    have frame: "\<And>other_node. other_node \<noteq> node \<Longrightarrow>
      node_frame
          abstract_state
          (catch_up initial_configuration abstract_state node node_persisted_state)
          other_node"
      unfolding next_def
      by (intro node_frame_trans[OF node_frame_advance_term node_frame_trans[OF node_frame_accept_publication node_frame_advance_term]])
    have sent: "publications_sent (catch_up
                                       initial_configuration
                                       abstract_state
                                       node
                                       node_persisted_state)
                =
                 publications_sent abstract_state"
      unfolding next_def by (simp add: advance_term_fields accept_publication_fields)
    have current: "current_term_of (catch_up
                                        initial_configuration
                                        abstract_state
                                        node
                                        node_persisted_state) node
                   =
                    on_disk_term node_persisted_state"
      unfolding next_def using position_term_le joined_term by (simp add: advance_term_fields accept_publication_fields max_def)
    have accepted: "publications_accepted (catch_up
                                               initial_configuration
                                               abstract_state
                                               node
                                               node_persisted_state) node
                    =
                     ?publication"
      unfolding next_def by (simp add: advance_term_fields accept_publication_fields)
    have link: "\<And>other_role. memory_persisted_state_link
                                 initial_configuration
                                 (catch_up
                                      initial_configuration
                                      abstract_state
                                      node
                                      node_persisted_state)
                                 node
                                 (memory_of_persisted_state other_role node_persisted_state)"
      using persisted_state_configs_ok_stale[OF conjunct1[OF stale_if_moved[OF False]] conjunct2[OF stale_if_moved[OF False]]] current accepted publication(2)
      unfolding memory_persisted_state_link_configs_ok by simp
    show ?thesis using steps silent_transition_grows[OF steps] frame sent link by blast
  qed
qed

text \<open>
  A node that has not started has an on-disk state that the abstract node has caught up with, and the on-disk state of its
  first restart is the empty on-disk state. The abstract node of a node that has not started is the abstract node of
  the bootstrapped state, which has no history, as the empty persisted state says.
\<close>

lemma persisted_state_catch_up_unstarted_empty:
  assumes reach: "abstract_model.abstract_reachable initial_configuration abstract_state"
    and unstarted: "persisted_state_catch_up
                        initial_configuration
                        abstract_state
                        node
                        unstarted_persisted_state"
  shows "persisted_state_catch_up initial_configuration abstract_state node no_on_disk_state"
proof -
  from unstarted have term0: "current_term_of abstract_state node = 0"
    and tip_le: "position_of_tip_of (publications_accepted abstract_state node) \<le> position_zero"
    unfolding persisted_state_catch_up_def unstarted_persisted_state_def by (simp_all)
  have tip0: "position_of_tip_of (publications_accepted abstract_state node) = position_zero"
    by (rule position_le_zero[OF tip_le])
  have empty: "publications_accepted abstract_state node = []"
  proof (rule ccontr)
    assume "publications_accepted abstract_state node \<noteq> []"
    then have "publications_accepted abstract_state node \<in> publications_sent abstract_state"
      using single_state.accepted_history_published[OF single_state.accepted_history_published_invariant[OF reach], of node] by simp
    from publication_positive[OF single_state.empty_history_unpublished_invariant[OF reach]
        single_state.published_terms_positive_invariant[OF reach] this] tip0
    show False by simp
  qed
  have committed: "last_committed_configuration_of abstract_state node = initial_configuration"
    using single_state.committed_configuration_effective[OF single_state.committed_configuration_effective_invariant[OF reach], of node] empty
    by (auto simp: abstract_model.effective_config_def)
  show ?thesis
    using term0 tip0 empty committed
    unfolding persisted_state_catch_up_def persisted_state_configs_ok_def no_on_disk_state_def by (simp)
qed

lemma persisted_state_configs_ok_term[simp]:
  "persisted_state_configs_ok
       initial_configuration
       abstract_state
       node
       (node_persisted_state\<lparr>on_disk_term := new_term\<rparr>)
   =
    persisted_state_configs_ok initial_configuration abstract_state node node_persisted_state"
  by (simp add: persisted_state_configs_ok_def)

text \<open>
  A node that restarts from an on-disk state that holds the state that accepting a publish request would have made, with the
  configurations of the publication, which the writes of a master-eligible node leave behind. The abstract node accepts
  that publication, in the term of its position, and then joins the term on disk.
\<close>

definition catch_up_via ::
  "config \<Rightarrow> abstract_state \<Rightarrow> node \<Rightarrow> on_disk_state \<Rightarrow> publication_history \<Rightarrow> abstract_state" where
  "catch_up_via initial_configuration abstract_state node node_persisted_state publication_history =
    advance_term
        (accept_publication
             initial_configuration
             (advance_term
                  abstract_state
                  node
                  (position_term (on_disk_position node_persisted_state)))
             node
             publication_history)
        node
        (on_disk_term node_persisted_state)"

lemma catch_up_via_correct:
  assumes published: "publication_history \<in> publications_sent abstract_state"
    and position: "position_of_tip_of publication_history = on_disk_position node_persisted_state"
    and start_le: "current_term_of abstract_state node \<le> position_term (on_disk_position node_persisted_state)"
    and position_term_le: "position_term (on_disk_position node_persisted_state) \<le> on_disk_term node_persisted_state"
    and lt: "position_of_tip_of (publications_accepted abstract_state node) < on_disk_position node_persisted_state"
    and nonzero: "position_term (on_disk_position node_persisted_state) \<noteq> 0"
    and configs: "(on_disk_accepted_configuration node_persisted_state = config_of_tip_of initial_configuration publication_history
                   \<and> on_disk_committed_configuration node_persisted_state
                     = previous_config_of_tip_of initial_configuration publication_history
                   \<and> on_disk_accepted_configuration node_persisted_state \<noteq> {}
                   \<and> on_disk_committed_configuration node_persisted_state \<noteq> {})
                  \<or> (on_disk_accepted_configuration node_persisted_state = stale_config
                     \<and> on_disk_committed_configuration node_persisted_state = stale_config)"
  shows "(silent_transition initial_configuration)\<^sup>*\<^sup>* abstract_state
             (catch_up_via
                  initial_configuration
                  abstract_state
                  node
                  node_persisted_state
                  publication_history)
         \<and> grows abstract_state (catch_up_via
                                     initial_configuration
                                     abstract_state
                                     node
                                     node_persisted_state
                                     publication_history)
         \<and> (\<forall>other_node. other_node \<noteq> node \<longrightarrow>
              node_frame
                  abstract_state
                  (catch_up_via
                       initial_configuration
                       abstract_state
                       node
                       node_persisted_state
                       publication_history)
                  other_node)
         \<and> publications_sent (catch_up_via
                                  initial_configuration
                                  abstract_state
                                  node
                                  node_persisted_state
                                  publication_history)
           =
            publications_sent abstract_state
         \<and> (\<forall>other_role. memory_persisted_state_link
                             initial_configuration
                             (catch_up_via
                                  initial_configuration
                                  abstract_state
                                  node
                                  node_persisted_state
                                  publication_history)
                             node
                             (memory_of_persisted_state other_role node_persisted_state))"
proof -
  let ?joined = "advance_term
                     abstract_state
                     node
                     (position_term (on_disk_position node_persisted_state))"
  let ?accepted = "accept_publication initial_configuration ?joined node publication_history"
  have next_def: "catch_up_via
                      initial_configuration
                      abstract_state
                      node
                      node_persisted_state
                      publication_history
                  =
                   advance_term ?accepted node (on_disk_term node_persisted_state)"
    by (simp add: catch_up_via_def)
  have joined_term: "current_term_of ?joined node = position_term (on_disk_position node_persisted_state)"
    using start_le by (simp add: advance_term_fields max_def)
  have lt_joined: "position_of_tip_of (publications_accepted ?joined node) < position_of_tip_of publication_history"
    using lt position by (simp add: advance_term_fields)
  have accept_step: "silent_transition initial_configuration ?joined ?accepted"
    by (rule accept_publication_step) (use published position joined_term lt_joined advance_term_fields(4) in \<open>simp_all\<close>)
  have steps: "(silent_transition initial_configuration)\<^sup>*\<^sup>* abstract_state
                 (catch_up_via
                      initial_configuration
                      abstract_state
                      node
                      node_persisted_state
                      publication_history)"
    unfolding next_def
  proof (rule rtranclp_trans[where y = ?accepted])
    show "(silent_transition initial_configuration)\<^sup>*\<^sup>* abstract_state ?accepted"
      by (rule rtranclp_trans[where y = ?joined])
         (rule advance_term_steps, rule r_into_rtranclp[of "silent_transition initial_configuration", OF accept_step])
    show "(silent_transition initial_configuration)\<^sup>*\<^sup>* ?accepted (advance_term ?accepted node (on_disk_term node_persisted_state))"
      by (rule advance_term_steps)
  qed
  have frame: "\<And>other_node. other_node \<noteq> node \<Longrightarrow>
    node_frame
        abstract_state
        (catch_up_via
             initial_configuration
             abstract_state
             node
             node_persisted_state
             publication_history)
        other_node"
    unfolding next_def
    by (intro node_frame_trans[OF node_frame_advance_term node_frame_trans[OF node_frame_accept_publication node_frame_advance_term]])
  have sent: "publications_sent (catch_up_via
                                     initial_configuration
                                     abstract_state
                                     node
                                     node_persisted_state
                                     publication_history)
              =
               publications_sent abstract_state"
    unfolding next_def by (simp add: advance_term_fields accept_publication_fields)
  have current: "current_term_of (catch_up_via
                                      initial_configuration
                                      abstract_state
                                      node
                                      node_persisted_state
                                      publication_history) node
                 =
                  on_disk_term node_persisted_state"
    unfolding next_def using position_term_le joined_term by (simp add: advance_term_fields accept_publication_fields max_def)
  have accepted: "publications_accepted
                      (catch_up_via
                           initial_configuration
                           abstract_state
                           node
                           node_persisted_state
                           publication_history) node
                  =
                   publication_history"
    unfolding next_def by (simp add: advance_term_fields accept_publication_fields)
  have committed: "last_committed_configuration_of
                       (catch_up_via
                            initial_configuration
                            abstract_state
                            node
                            node_persisted_state
                            publication_history) node
                   =
                    previous_config_of_tip_of initial_configuration publication_history"
    unfolding next_def by (simp add: advance_term_fields accept_publication_def)
  have link: "\<And>other_role. memory_persisted_state_link
                               initial_configuration
                               (catch_up_via
                                    initial_configuration
                                    abstract_state
                                    node
                                    node_persisted_state
                                    publication_history)
                               node
                               (memory_of_persisted_state other_role node_persisted_state)"
    using current accepted committed position configs
    unfolding memory_persisted_state_link_configs_ok persisted_state_configs_ok_def by auto
  show ?thesis using steps silent_transition_grows[OF steps] frame sent link by blast
qed

text \<open>
  What a restart needs of the abstract state that the abstract node catches up to, whichever way it gets there.
\<close>

definition restart_catch_up ::
  "config \<Rightarrow> abstract_state \<Rightarrow> node \<Rightarrow> on_disk_state \<Rightarrow> abstract_state \<Rightarrow> bool" where
  "restart_catch_up
       initial_configuration
       abstract_state
       node
       node_persisted_state
       next_abstract_state \<longleftrightarrow>
    (silent_transition initial_configuration)\<^sup>*\<^sup>* abstract_state next_abstract_state
    \<and> grows abstract_state next_abstract_state
    \<and> (\<forall>other_node. other_node \<noteq> node \<longrightarrow> node_frame abstract_state next_abstract_state other_node)
    \<and> publications_sent next_abstract_state = publications_sent abstract_state
    \<and> (\<forall>other_role. memory_persisted_state_link
                        initial_configuration
                        next_abstract_state
                        node
                        (memory_of_persisted_state other_role node_persisted_state))"

lemma restart_catch_up_old:
  assumes "abstract_model.abstract_reachable initial_configuration abstract_state"
  assumes "persisted_state_catch_up initial_configuration abstract_state node node_persisted_state"
  shows "restart_catch_up
             initial_configuration
             abstract_state
             node
             node_persisted_state
             (catch_up initial_configuration abstract_state node node_persisted_state)"
  unfolding restart_catch_up_def using catch_up_correct[OF assms(1,2)] by blast

lemma restart_catch_up_via:
  assumes "publication_history \<in> publications_sent abstract_state"
    "position_of_tip_of publication_history = on_disk_position node_persisted_state"
    "current_term_of abstract_state node \<le> position_term (on_disk_position node_persisted_state)"
    "position_term (on_disk_position node_persisted_state) \<le> on_disk_term node_persisted_state"
    "position_of_tip_of (publications_accepted abstract_state node) < on_disk_position node_persisted_state"
    "position_term (on_disk_position node_persisted_state) \<noteq> 0"
    "(on_disk_accepted_configuration node_persisted_state = config_of_tip_of initial_configuration publication_history
      \<and> on_disk_committed_configuration node_persisted_state = previous_config_of_tip_of initial_configuration publication_history
      \<and> on_disk_accepted_configuration node_persisted_state \<noteq> {}
      \<and> on_disk_committed_configuration node_persisted_state \<noteq> {})
     \<or> (on_disk_accepted_configuration node_persisted_state = stale_config
        \<and> on_disk_committed_configuration node_persisted_state = stale_config)"
  shows "restart_catch_up
             initial_configuration
             abstract_state
             node
             node_persisted_state
             (catch_up_via
                  initial_configuration
                  abstract_state
                  node
                  node_persisted_state
                  publication_history)"
  unfolding restart_catch_up_def using catch_up_via_correct[OF assms] by blast

text \<open>
  A node that restarts from an on-disk state that holds the state that accepting a publish request of an earlier term than its
  current term would have made: the node accepted the publication before it joined its current term, without anyone
  seeing it. The abstract node accepts the publication silently, which the abstract model allows for a publication of any
  term that is not later than its current term, and then joins the term on disk, if that is later.
\<close>

definition catch_up_lower ::
  "config \<Rightarrow> abstract_state \<Rightarrow> node \<Rightarrow> on_disk_state \<Rightarrow> publication_history \<Rightarrow> abstract_state" where
  "catch_up_lower initial_configuration abstract_state node node_persisted_state publication_history =
    advance_term
        (accept_publication initial_configuration abstract_state node publication_history)
        node
        (on_disk_term node_persisted_state)"

lemma restart_catch_up_lower:
  assumes published: "publication_history \<in> publications_sent abstract_state"
    and position: "position_of_tip_of publication_history = on_disk_position node_persisted_state"
    and term_le: "position_term (on_disk_position node_persisted_state) \<le> current_term_of abstract_state node"
    and start_le: "current_term_of abstract_state node \<le> on_disk_term node_persisted_state"
    and lt: "position_of_tip_of (publications_accepted abstract_state node) < on_disk_position node_persisted_state"
    and nonzero: "position_term (on_disk_position node_persisted_state) \<noteq> 0"
    and configs: "(on_disk_accepted_configuration node_persisted_state = config_of_tip_of initial_configuration publication_history
                   \<and> on_disk_committed_configuration node_persisted_state
                     = previous_config_of_tip_of initial_configuration publication_history
                   \<and> on_disk_accepted_configuration node_persisted_state \<noteq> {}
                   \<and> on_disk_committed_configuration node_persisted_state \<noteq> {})
                  \<or> (on_disk_accepted_configuration node_persisted_state = stale_config
                     \<and> on_disk_committed_configuration node_persisted_state = stale_config)"
  shows "restart_catch_up
             initial_configuration
             abstract_state
             node
             node_persisted_state
             (catch_up_lower
                  initial_configuration
                  abstract_state
                  node
                  node_persisted_state
                  publication_history)"
proof -
  let ?accepted = "accept_publication initial_configuration abstract_state node publication_history"
  have next_def: "catch_up_lower
                      initial_configuration
                      abstract_state
                      node
                      node_persisted_state
                      publication_history
                  =
                   advance_term ?accepted node (on_disk_term node_persisted_state)"
    by (simp add: catch_up_lower_def)
  have accept_step: "silent_transition initial_configuration abstract_state ?accepted"
    unfolding silent_transition_def accept_publication_def
    using abstract_model.transition.accept[OF published _ lt[folded position]] term_le position
    by simp
  have steps: "(silent_transition initial_configuration)\<^sup>*\<^sup>* abstract_state
                 (catch_up_lower
                      initial_configuration
                      abstract_state
                      node
                      node_persisted_state
                      publication_history)"
    unfolding next_def
    by (rule rtranclp_trans[where y = ?accepted])
       (rule r_into_rtranclp[of "silent_transition initial_configuration", OF accept_step], rule advance_term_steps)
  have frame: "\<And>other_node. other_node \<noteq> node \<Longrightarrow>
    node_frame
        abstract_state
        (catch_up_lower
             initial_configuration
             abstract_state
             node
             node_persisted_state
             publication_history)
        other_node"
    unfolding next_def by (intro node_frame_trans[OF node_frame_accept_publication node_frame_advance_term])
  have sent: "publications_sent (catch_up_lower
                                     initial_configuration
                                     abstract_state
                                     node
                                     node_persisted_state
                                     publication_history)
              =
               publications_sent abstract_state"
    unfolding next_def by (simp add: advance_term_fields accept_publication_fields)
  have current: "current_term_of (catch_up_lower
                                      initial_configuration
                                      abstract_state
                                      node
                                      node_persisted_state
                                      publication_history) node
                 =
                  on_disk_term node_persisted_state"
    unfolding next_def using start_le by (simp add: advance_term_fields accept_publication_fields max_def)
  have accepted: "publications_accepted
                      (catch_up_lower
                           initial_configuration
                           abstract_state
                           node
                           node_persisted_state
                           publication_history) node
                  =
                   publication_history"
    unfolding next_def by (simp add: advance_term_fields accept_publication_fields)
  have committed: "last_committed_configuration_of
                       (catch_up_lower
                            initial_configuration
                            abstract_state
                            node
                            node_persisted_state
                            publication_history) node
                   =
                    previous_config_of_tip_of initial_configuration publication_history"
    unfolding next_def by (simp add: advance_term_fields accept_publication_def)
  have link: "\<And>other_role. memory_persisted_state_link
                               initial_configuration
                               (catch_up_lower
                                    initial_configuration
                                    abstract_state
                                    node
                                    node_persisted_state
                                    publication_history)
                               node
                               (memory_of_persisted_state other_role node_persisted_state)"
    using current accepted committed position configs
    unfolding memory_persisted_state_link_configs_ok persisted_state_configs_ok_def by auto
  show ?thesis unfolding restart_catch_up_def
    using steps silent_transition_grows[OF steps] frame sent link by blast
qed

text \<open>
  A node that restarts from an on-disk state whose committed configuration is the accepted one, which applying a commit
  leaves behind. The abstract node applies the commit of its accepted history, and then joins the term on disk.
\<close>

definition catch_up_commit :: "config \<Rightarrow> abstract_state \<Rightarrow> node \<Rightarrow> on_disk_state \<Rightarrow> abstract_state" where
  "catch_up_commit initial_configuration abstract_state node node_persisted_state =
    advance_term
        (abstract_state\<lparr>last_committed_configuration_of := (last_committed_configuration_of abstract_state)
           (node := config_of_tip_of initial_configuration (publications_accepted abstract_state node))\<rparr>)
        node
        (on_disk_term node_persisted_state)"

lemma node_frame_commit:
  "other_node \<noteq> node \<Longrightarrow>
    node_frame
        abstract_state
        (abstract_state\<lparr>last_committed_configuration_of := (last_committed_configuration_of abstract_state)(node := config)\<rparr>)
        other_node"
  unfolding node_frame_def abstract_model.active_leader_def by auto

lemma restart_catch_up_commit:
  assumes committed: "publications_accepted abstract_state node \<in> publications_committed abstract_state"
    and term_tip: "term_of_tip_of (publications_accepted abstract_state node) \<le> current_term_of abstract_state node"
    and start_le: "current_term_of abstract_state node \<le> on_disk_term node_persisted_state"
    and position: "on_disk_position node_persisted_state = position_of_tip_of (publications_accepted abstract_state node)"
    and accepted_cfg: "on_disk_accepted_configuration node_persisted_state
                       = config_of_tip_of initial_configuration (publications_accepted abstract_state node)"
    and committed_cfg: "on_disk_committed_configuration node_persisted_state = on_disk_accepted_configuration node_persisted_state"
    and nonempty: "on_disk_accepted_configuration node_persisted_state \<noteq> {}"
  shows "restart_catch_up
             initial_configuration
             abstract_state
             node
             node_persisted_state
             (catch_up_commit initial_configuration abstract_state node node_persisted_state)"
proof -
  let ?step = "abstract_state\<lparr>last_committed_configuration_of := (last_committed_configuration_of abstract_state)
                 (node := config_of_tip_of initial_configuration (publications_accepted abstract_state node))\<rparr>"
  have next_def: "catch_up_commit initial_configuration abstract_state node node_persisted_state
                  = advance_term ?step node (on_disk_term node_persisted_state)"
    by (simp add: catch_up_commit_def)
  have commit_step: "silent_transition initial_configuration abstract_state ?step"
    unfolding silent_transition_def using abstract_model.transition.apply_commit[OF committed term_tip] by simp
  have steps: "(silent_transition initial_configuration)\<^sup>*\<^sup>* abstract_state
                 (catch_up_commit initial_configuration abstract_state node node_persisted_state)"
    unfolding next_def
    by (rule rtranclp_trans[where y = ?step])
       (rule r_into_rtranclp[of "silent_transition initial_configuration", OF commit_step], rule advance_term_steps)
  have frame: "\<And>other_node. other_node \<noteq> node \<Longrightarrow>
    node_frame
        abstract_state
        (catch_up_commit initial_configuration abstract_state node node_persisted_state)
        other_node"
    unfolding next_def by (intro node_frame_trans[OF node_frame_commit node_frame_advance_term])
  have sent: "publications_sent (catch_up_commit
                                     initial_configuration
                                     abstract_state
                                     node
                                     node_persisted_state)
              =
               publications_sent abstract_state"
    unfolding next_def by (simp add: advance_term_fields)
  have current: "current_term_of (catch_up_commit
                                      initial_configuration
                                      abstract_state
                                      node
                                      node_persisted_state) node
                 =
                  on_disk_term node_persisted_state"
    unfolding next_def using start_le by (simp add: advance_term_fields max_def)
  have accepted: "publications_accepted (catch_up_commit
                                             initial_configuration
                                             abstract_state
                                             node
                                             node_persisted_state) node
                  =
                   publications_accepted abstract_state node"
    unfolding next_def by (simp add: advance_term_fields)
  have committed_of: "last_committed_configuration_of (catch_up_commit
                                                           initial_configuration
                                                           abstract_state
                                                           node
                                                           node_persisted_state) node
                      =
                       config_of_tip_of initial_configuration (publications_accepted abstract_state node)"
    unfolding next_def by (simp add: advance_term_fields)
  have link: "\<And>other_role. memory_persisted_state_link
                               initial_configuration
                               (catch_up_commit
                                    initial_configuration
                                    abstract_state
                                    node
                                    node_persisted_state)
                               node
                               (memory_of_persisted_state other_role node_persisted_state)"
    using current accepted committed_of position accepted_cfg committed_cfg nonempty
    unfolding memory_persisted_state_link_configs_ok persisted_state_configs_ok_def by simp
  show ?thesis unfolding restart_catch_up_def
    using steps silent_transition_grows[OF steps] frame sent link by blast
qed

context simulation
begin

lemma simulate_set_initial_state:
  assumes contract: "action_contract
                         initial_configuration
                         state
                         (Java_CoordinationState_setInitialState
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
                                     (java_call state (Java_CoordinationState_setInitialState
                                                           node
                                                           initial_position
                                                           new_value
                                                           initial_accepted_config
                                                           initial_committed_config))
                                     next_abstract_state
                               \<and> publications_sent next_abstract_state = publications_sent abstract_state"
proof (cases "last_accepted_configuration (java_memory state node) = {}")
  case False
  then have "java_call state (Java_CoordinationState_setInitialState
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
    and off: "\<not> election_won ?node_state" and args: "initial_position = position_zero" "initial_accepted_config = initial_configuration"
    "initial_committed_config = initial_configuration" "new_value = initial_value"
    by (simp_all add: Let_def)
  have running: "java_running state node" by (rule java_running_of_role) (simp add: master)
  then have started: "java_started state node" by simp
  then have alive: "\<not> java_decommissioned state node" by simp
  have call_result: "java_call state (Java_CoordinationState_setInitialState
                                          node
                                          initial_position
                                          new_value
                                          initial_accepted_config
                                          initial_committed_config)
                     =
      (java_set state node ?new_node_state)\<lparr>java_messages := java_messages state\<rparr>"
    using running cfg master started by (simp add: java_put_def)
  have node_linked: "node_link initial_configuration abstract_state node ?node_state" by (rule linkedD(1)[OF link alive master])
  have empty: "publications_accepted abstract_state node = []" "last_committed_configuration ?node_state = {}"
    using node_linkD(5)[OF node_linked cfg] by simp_all
  have node_new_link: "node_link initial_configuration abstract_state node ?new_node_state"
  proof -
    have node: "node_link initial_configuration abstract_state node ?node_state" by (rule node_linked)
    have "transient_link initial_configuration abstract_state node ?new_node_state"
      using node off unfolding node_link_def transient_link_def by simp
    moreover have "memory_persisted_state_link initial_configuration abstract_state node ?new_node_state"
      using node boot cfg empty args unfolding node_link_def memory_persisted_state_link_def by (simp add: stale_config_def)
    ultimately show ?thesis unfolding node_link_def by blast
  qed
  have "linked
            initial_configuration
            (java_call state (Java_CoordinationState_setInitialState
                                  node
                                  initial_position
                                  new_value
                                  initial_accepted_config
                                  initial_committed_config))
            abstract_state"
    unfolding call_result
    by (rule master_node_update[OF grows_refl _ master node_new_link])
       (use master votes linkedD(4)[OF link] in \<open>auto simp: node_frame_def\<close>)
  then show ?thesis by (intro exI[of _ abstract_state]) simp
qed

text \<open>
  A node that is restarted, or that reads its state back from disk, has the role that it was
  started with. This is a proof aid with no Java counterpart.
\<close>

text \<open>
  \<open>memory_persisted_state_link\<close> only looks at the fields that are persisted, so it cannot tell apart two
  node states that have the same persisted state state. This is a proof aid with no Java counterpart.
\<close>

lemma persisted_link_depends_on_disk:
  assumes "persisted_state_of first_state = persisted_state_of second_state"
  shows "memory_persisted_state_link initial_configuration abstract_state node first_state
         = memory_persisted_state_link initial_configuration abstract_state node second_state"
proof -
  have "current_term first_state = current_term second_state" "last_accepted_position first_state = last_accepted_position second_state"
    "last_accepted_configuration first_state = last_accepted_configuration second_state"
    "last_committed_configuration first_state = last_committed_configuration second_state"
    using assms unfolding persisted_state_of_def by (simp_all add: fun_eq_iff)
  then show ?thesis unfolding memory_persisted_state_link_def by simp
qed

text \<open>
  A restart. The node's on-disk state is read back into its in-memory state, whatever its role. A coordinating-only
  node also remembers the term and position that it read (\<open>startup_persisted\<close>), and writes nothing.

  The abstract node of a master-eligible node is its persisted state. The abstract node of any other node is
  the state that it read at its last startup, so a restart is where it catches up with whatever the
  worker has written since: it takes up to three silent transitions of the abstract model
  (\<open>catch_up_correct\<close>), because \<open>persisted_state_link\<close> says that the persisted state got to where it is by the writes of a
  worker, which only move forward.

  A coordinating-only node that restarts does not move its abstract node: the start writes nothing, so its persisted state
  is as it was (\<open>simulate_restart_reads_coordinating\<close>). Its first commit makes the state that it read durable, and
  the abstract node catches up then (\<open>simulate_handle_commit\<close>).
\<close>

lemma catch_up_stutter:
  assumes "on_disk_position node_persisted_state = position_of_tip_of (publications_accepted abstract_state node)"
    "on_disk_term node_persisted_state \<le> current_term_of abstract_state node"
  shows "catch_up initial_configuration abstract_state node node_persisted_state = abstract_state"
  using assms by (simp add: catch_up_def advance_term_def)

text \<open>
  The persisted state that a node that has started persisted is one that the abstract node has caught up with, whatever its role.
\<close>

lemma started_persisted_state_catch_up:
  assumes alive: "\<not> java_decommissioned state node"
  assumes started: "java_started state node"
  shows "persisted_state_catch_up
             initial_configuration
             abstract_state
             node
             (java_persisted_state state node)"
proof (cases "node_role (java_memory state node) = Master_Eligible")
  case master: True
  have nl: "node_link initial_configuration abstract_state node (java_memory state node)"
    by (rule linkedD(1)[OF link alive master])
  have persisted_state_eq: "java_persisted_state state node = persisted_state_of (java_memory state node)" by (rule linkedD(5)[OF link alive master])
  have "memory_persisted_state_link
            initial_configuration
            abstract_state
            node
            (memory_of_persisted_state Master_Eligible (java_persisted_state state node))"
    using nl persisted_link_depends_on_disk[of "memory_of_persisted_state Master_Eligible (java_persisted_state state node)" "java_memory state node"]
          persisted_state_eq
    unfolding node_link_def by simp
  from persisted_state_catch_up_refl[OF reach this]
  show ?thesis by simp
next
  case not_master: False
  then show ?thesis using linkedD(8)[OF link alive] started unfolding persisted_state_link_def by simp
qed

text \<open>
  A node that has started, and reads an on-disk state that is ahead of the one that it persisted (\<open>ahead_ok\<close>), has an abstract node
  that catches up with the on-disk state that is read, by a chain of at most three silent transitions.
\<close>

lemma restart_catch_up_started:
  assumes alive: "\<not> java_decommissioned state node"
  assumes started: "java_started state node"
  assumes kinds: "ahead_ok
                      initial_configuration
                      (java_messages state)
                      (java_persisted_state state node)
                      on_disk_state"
  shows "\<exists>next_abstract_state. restart_catch_up
                                   initial_configuration
                                   abstract_state
                                   node
                                   on_disk_state
                                   next_abstract_state"
proof -
  let ?old_persisted_state = "on_disk_state"
  have cu_persisted_state: "persisted_state_catch_up
                                initial_configuration
                                abstract_state
                                node
                                (java_persisted_state state node)"
    by (rule started_persisted_state_catch_up[OF alive started])
    note cu = cu_persisted_state
    from cu have term_le: "current_term_of abstract_state node \<le> on_disk_term (java_persisted_state state node)"
      and position_term_le: "position_term (on_disk_position (java_persisted_state state node)) \<le> on_disk_term (java_persisted_state state node)"
      and tip_le: "position_of_tip_of (publications_accepted abstract_state node)
                   \<le> on_disk_position (java_persisted_state state node)"
      and position_cases: "on_disk_position (java_persisted_state state node)
                           = position_of_tip_of (publications_accepted abstract_state node)
                           \<or> ((\<exists>publication_history\<in>publications_sent abstract_state.
                                  position_of_tip_of publication_history = on_disk_position (java_persisted_state state node))
                              \<and> current_term_of abstract_state node
                                \<le> position_term (on_disk_position (java_persisted_state state node)))"
      and stale_if_moved: "on_disk_position (java_persisted_state state node)
                             \<noteq> position_of_tip_of (publications_accepted abstract_state node) \<Longrightarrow>
                           on_disk_accepted_configuration (java_persisted_state state node) = stale_config
                           \<and> on_disk_committed_configuration (java_persisted_state state node) = stale_config"
      and configs: "persisted_state_configs_ok
                        initial_configuration
                        abstract_state
                        node
                        (java_persisted_state state node)"
      unfolding persisted_state_catch_up_def by blast+
    from kinds obtain base later where base: "ahead_base
                                                  initial_configuration
                                                  (java_messages state)
                                                  (java_persisted_state state node)
                                                  base"
      and persisted_state_le: "on_disk_term (java_persisted_state state node) \<le> later"
      and old_eq: "?old_persisted_state = base\<lparr>on_disk_term := later\<rparr>"
      unfolding ahead_ok_def by blast
    have term_le_later: "current_term_of abstract_state node \<le> later" using term_le persisted_state_le by (rule order_trans)
    have position_term_le_later: "position_term (on_disk_position (java_persisted_state state node)) \<le> later"
      using position_term_le persisted_state_le by (rule order_trans)
    from base show ?thesis unfolding ahead_base_def
    proof (elim disjE)
      assume base_eq: "base = java_persisted_state state node"
      have fields: "on_disk_position ?old_persisted_state = on_disk_position (java_persisted_state state node)"
        "on_disk_accepted_configuration ?old_persisted_state = on_disk_accepted_configuration (java_persisted_state state node)"
        "on_disk_committed_configuration ?old_persisted_state = on_disk_committed_configuration (java_persisted_state state node)"
        "on_disk_term ?old_persisted_state = later"
        by (simp_all add: old_eq base_eq)
      have configs_later: "persisted_state_configs_ok initial_configuration abstract_state node ?old_persisted_state"
      proof -
        have "persisted_state_configs_ok initial_configuration abstract_state node ?old_persisted_state
              = persisted_state_configs_ok
                    initial_configuration
                    abstract_state
                    node
                    (java_persisted_state state node)"
          unfolding persisted_state_configs_ok_def by (simp only: fields)
        with configs show ?thesis by simp
      qed
      have "persisted_state_catch_up initial_configuration abstract_state node ?old_persisted_state"
        unfolding persisted_state_catch_up_def
        using term_le_later position_term_le_later tip_le position_cases stale_if_moved configs_later
        by (simp add: fields)
      then show ?thesis by (blast intro: restart_catch_up_old[OF reach])
    next
      assume "\<exists>sender destination request payload.
                Publish_Msg sender destination request payload \<in> java_messages state
                \<and> position_term (publication_position request) \<le> on_disk_term (java_persisted_state state node)
                \<and> on_disk_position (java_persisted_state state node) < publication_position request
                \<and> base = \<lparr>
                  on_disk_term                    = on_disk_term (java_persisted_state state node),
                  on_disk_position                = publication_position request,
                  on_disk_value                   = payload,
                  on_disk_accepted_configuration  = publication_config request,
                  on_disk_committed_configuration = publication_previous_config request
                \<rparr>
                \<and> 0 < position_term (publication_position request)
                \<and> publication_config request \<noteq> stale_config"
      then obtain sender destination request payload where
        msg: "Publish_Msg sender destination request payload \<in> java_messages state"
        and request_term_le: "position_term (publication_position request) \<le> on_disk_term (java_persisted_state state node)"
        and persisted_state_less: "on_disk_position (java_persisted_state state node) < publication_position request"
        and base_eq: "base = \<lparr>
          on_disk_term                    = on_disk_term (java_persisted_state state node),
          on_disk_position                = publication_position request,
          on_disk_value                   = payload,
          on_disk_accepted_configuration  = publication_config request,
          on_disk_committed_configuration = publication_previous_config request
        \<rparr>"
        by blast
      have fields: "on_disk_position ?old_persisted_state = publication_position request"
        "on_disk_accepted_configuration ?old_persisted_state = publication_config request"
        "on_disk_committed_configuration ?old_persisted_state = publication_previous_config request"
        "on_disk_term ?old_persisted_state = later"
        by (simp_all add: old_eq base_eq)
      from linkedD(3)[OF link msg]
      have config_nonempty: "publication_config request \<noteq> {}" "publication_previous_config request \<noteq> {}"
        and parent: "\<exists>parent. request # parent \<in> publications_sent abstract_state" by simp_all
      then obtain parent where sent_history: "request # parent \<in> publications_sent abstract_state" by blast
      have tip_lt: "position_of_tip_of (publications_accepted abstract_state node) < publication_position request"
        using tip_le persisted_state_less by (blast intro: order_le_less_trans order_trans)
      have positive: "0 < position_term (publication_position request)"
        using publication_positive[OF single_state.empty_history_unpublished_invariant[OF reach]
                                      single_state.published_terms_positive_invariant[OF reach] sent_history]
        by simp
      show ?thesis
      proof (cases "current_term_of abstract_state node \<le> position_term (publication_position request)")
        case start_le: True
        have request_term_le_later: "position_term (publication_position request) \<le> later"
          using request_term_le persisted_state_le by (rule order_trans)
        have "restart_catch_up initial_configuration abstract_state node
                  ?old_persisted_state
                  (catch_up_via initial_configuration abstract_state node ?old_persisted_state (request # parent))"
          by (rule restart_catch_up_via)
             (use sent_history fields start_le request_term_le_later tip_lt positive config_nonempty
                in \<open>simp_all\<close>)
        then show ?thesis by blast
      next
        case later_term: False
        then have request_lt_current: "position_term (publication_position request) \<le> current_term_of abstract_state node"
          by simp
        have "restart_catch_up initial_configuration abstract_state node
                  ?old_persisted_state
                  (catch_up_lower initial_configuration abstract_state node ?old_persisted_state (request # parent))"
          by (rule restart_catch_up_lower)
             (use sent_history fields request_lt_current term_le_later tip_lt positive config_nonempty
                in \<open>simp_all\<close>)
        then show ?thesis by blast
      qed
    next
      assume "\<exists>leader destination commit_position.
                Commit_Msg leader destination commit_position \<in> java_messages state
                \<and> commit_position = on_disk_position (java_persisted_state state node)
                \<and> position_term commit_position \<le> on_disk_term (java_persisted_state state node)
                \<and> on_disk_accepted_configuration (java_persisted_state state node) \<noteq> {}
                \<and> on_disk_accepted_configuration (java_persisted_state state node) \<noteq> stale_config
                \<and> base = (java_persisted_state state node)\<lparr>
                     on_disk_committed_configuration := on_disk_accepted_configuration (java_persisted_state state node)\<rparr>"
      then obtain leader destination commit_position where
        cmsg: "Commit_Msg leader destination commit_position \<in> java_messages state"
        and cposition: "commit_position = on_disk_position (java_persisted_state state node)"
        and cterm: "position_term commit_position \<le> on_disk_term (java_persisted_state state node)"
        and acc_nonempty: "on_disk_accepted_configuration (java_persisted_state state node) \<noteq> {}"
        and acc_nonstale: "on_disk_accepted_configuration (java_persisted_state state node) \<noteq> stale_config"
        and base_eq: "base = (java_persisted_state state node)\<lparr>
                        on_disk_committed_configuration := on_disk_accepted_configuration (java_persisted_state state node)\<rparr>"
        by blast
      have fields: "on_disk_position ?old_persisted_state = on_disk_position (java_persisted_state state node)"
        "on_disk_accepted_configuration ?old_persisted_state = on_disk_accepted_configuration (java_persisted_state state node)"
        "on_disk_committed_configuration ?old_persisted_state = on_disk_accepted_configuration (java_persisted_state state node)"
        "on_disk_term ?old_persisted_state = later"
        by (simp_all add: old_eq base_eq)
      from linkedD(3)[OF link cmsg]
      obtain committed_history where committed_in: "committed_history \<in> publications_committed abstract_state"
        and committed_position: "position_of_tip_of committed_history = commit_position" by auto
      have committed_sent: "committed_history \<in> publications_sent abstract_state"
        by (rule single_state.committed_published[OF single_state.committed_published_invariant[OF reach] committed_in])
      have positive: "0 < position_term commit_position"
        using publication_positive[OF single_state.empty_history_unpublished_invariant[OF reach]
                                      single_state.published_terms_positive_invariant[OF reach] committed_sent]
              committed_position by simp
      have tip_eq: "position_of_tip_of (publications_accepted abstract_state node) = commit_position"
      proof (rule ccontr)
        assume "position_of_tip_of (publications_accepted abstract_state node) \<noteq> commit_position"
        then have "on_disk_position (java_persisted_state state node)
                   \<noteq> position_of_tip_of (publications_accepted abstract_state node)"
          using cposition by simp
        from stale_if_moved[OF this] acc_nonstale show False by simp
      qed
      have accepted_nonempty: "publications_accepted abstract_state node \<noteq> []"
        using tip_eq positive by (auto simp: position_le_iff)
      have accepted_sent: "publications_accepted abstract_state node \<in> publications_sent abstract_state"
        using single_state.accepted_history_published[OF single_state.accepted_history_published_invariant[OF reach], of node]
              accepted_nonempty by simp
      have same_history: "publications_accepted abstract_state node = committed_history"
        by (rule single_state.unique_publication[OF reach accepted_sent committed_sent]) (simp add: tip_eq committed_position)
      have tip_term_le: "term_of_tip_of (publications_accepted abstract_state node) \<le> current_term_of abstract_state node"
        by (rule single_state.accepted_term_current[OF single_state.accepted_term_current_invariant[OF reach]])
      have term_tip: "term_of_tip_of (publications_accepted abstract_state node) \<le> current_term_of abstract_state node"
        by (rule tip_term_le)
      have accepted_cfg: "on_disk_accepted_configuration (java_persisted_state state node)
                          = config_of_tip_of initial_configuration (publications_accepted abstract_state node)"
        using configs acc_nonempty acc_nonstale unfolding persisted_state_configs_ok_def by auto
      have "restart_catch_up initial_configuration abstract_state node ?old_persisted_state
              (catch_up_commit initial_configuration abstract_state node ?old_persisted_state)"
        by (rule restart_catch_up_commit)
           (use same_history committed_in term_tip term_le_later tip_eq cposition accepted_cfg
                acc_nonempty fields in \<open>simp_all\<close>)
      then show ?thesis by blast
    next
      assume "on_disk_accepted_configuration (java_persisted_state state node) = {}
              \<and> on_disk_position (java_persisted_state state node) = position_zero
              \<and> base = (java_persisted_state state node)\<lparr>
                on_disk_value                   := initial_value,
                on_disk_accepted_configuration  := initial_configuration,
                on_disk_committed_configuration := initial_configuration
              \<rparr>"
      then have acc_empty: "on_disk_accepted_configuration (java_persisted_state state node) = {}"
        and pos_zero_term: "on_disk_position (java_persisted_state state node) = position_zero"
        and base_eq: "base = (java_persisted_state state node)\<lparr>
          on_disk_value                   := initial_value,
          on_disk_accepted_configuration  := initial_configuration,
          on_disk_committed_configuration := initial_configuration
        \<rparr>"
        by simp_all
      have fields: "on_disk_position ?old_persisted_state = on_disk_position (java_persisted_state state node)"
        "on_disk_accepted_configuration ?old_persisted_state = initial_configuration"
        "on_disk_committed_configuration ?old_persisted_state = initial_configuration"
        "on_disk_term ?old_persisted_state = later"
        by (simp_all add: old_eq base_eq)
      from configs acc_empty have history_nil: "publications_accepted abstract_state node = []"
        and committed_nil: "on_disk_committed_configuration (java_persisted_state state node) = {}"
        unfolding persisted_state_configs_ok_def by simp_all
      have last_committed: "last_committed_configuration_of abstract_state node = initial_configuration"
        using configs acc_empty committed_nil unfolding persisted_state_configs_ok_def by simp
      have "persisted_state_catch_up initial_configuration abstract_state node ?old_persisted_state"
        unfolding persisted_state_catch_up_def persisted_state_configs_ok_def
        using term_le_later pos_zero_term history_nil last_committed boot
        by (simp add: fields)
      then show ?thesis by (blast intro: restart_catch_up_old[OF reach])
    next
      assume "\<exists>other_position other_value.
                 position_term other_position \<le> on_disk_term (java_persisted_state state node)
                 \<and> on_disk_position (java_persisted_state state node) \<le> other_position
                 \<and> claim_pair (java_messages state) other_position other_value
                 \<and> base = (java_persisted_state state node)\<lparr>
                   on_disk_position                := other_position,
                   on_disk_value                   := other_value,
                   on_disk_accepted_configuration  := stale_config,
                   on_disk_committed_configuration := stale_config
                 \<rparr>"
      then obtain other_position other_value where
        q_term: "position_term other_position \<le> on_disk_term (java_persisted_state state node)"
        and q_ge: "on_disk_position (java_persisted_state state node) \<le> other_position"
        and claim: "claim_pair (java_messages state) other_position other_value"
        and base_eq: "base = (java_persisted_state state node)\<lparr>
          on_disk_position                := other_position,
          on_disk_value                   := other_value,
          on_disk_accepted_configuration  := stale_config,
          on_disk_committed_configuration := stale_config
        \<rparr>"
        by blast
      have fields: "on_disk_position ?old_persisted_state = other_position"
        "on_disk_accepted_configuration ?old_persisted_state = stale_config"
        "on_disk_committed_configuration ?old_persisted_state = stale_config"
        "on_disk_term ?old_persisted_state = later"
        by (simp_all add: old_eq base_eq)
      have q_term_later: "position_term other_position \<le> later" using q_term persisted_state_le by (rule order_trans)
      have tip_le_q: "position_of_tip_of (publications_accepted abstract_state node) \<le> other_position"
        using tip_le q_ge by (rule order_trans)
      show ?thesis
      proof (cases "other_position = position_of_tip_of (publications_accepted abstract_state node)")
        case caught_up: True
        have "persisted_state_catch_up initial_configuration abstract_state node ?old_persisted_state"
          unfolding persisted_state_catch_up_def
          using term_le_later q_term_later tip_le_q caught_up persisted_state_configs_ok_stale
          by (simp add: fields)
        then show ?thesis by (blast intro: restart_catch_up_old[OF reach])
      next
        case ahead: False
        with tip_le_q have tip_lt_norm: "position_of_tip_of (publications_accepted abstract_state node)
                                         < other_position" by simp
        have zero_le: "position_zero \<le> position_of_tip_of (publications_accepted abstract_state node)"
          by (auto simp: position_le_iff)
        have not_zero: "other_position \<noteq> position_zero"
        proof
          assume "other_position = position_zero"
          with tip_lt_norm zero_le show False by simp
        qed
        from claim_pair_position[OF claim] not_zero
        obtain destination sender request payload where
          msg: "Publish_Msg sender destination request payload \<in> java_messages state"
          and request_position: "publication_position request = other_position"
          by (auto simp: published_position_def)
        from linkedD(3)[OF link msg] obtain parent where
          sent_history: "request # parent \<in> publications_sent abstract_state" by auto
        have term_pos: "position_term other_position \<noteq> 0"
          using publication_positive[OF single_state.empty_history_unpublished_invariant[OF reach]
                                        single_state.published_terms_positive_invariant[OF reach] sent_history] request_position
          by simp
        have tip_lt: "position_of_tip_of (publications_accepted abstract_state node) < other_position"
          using tip_lt_norm by simp
        have stale: "(on_disk_accepted_configuration ?old_persisted_state
                        = config_of_tip_of initial_configuration (request # parent)
                      \<and> on_disk_committed_configuration ?old_persisted_state
                        = previous_config_of_tip_of initial_configuration (request # parent)
                      \<and> on_disk_accepted_configuration ?old_persisted_state \<noteq> {}
                      \<and> on_disk_committed_configuration ?old_persisted_state \<noteq> {})
                     \<or> (on_disk_accepted_configuration ?old_persisted_state = stale_config
                        \<and> on_disk_committed_configuration ?old_persisted_state = stale_config)"
          using fields by simp
        show ?thesis
        proof (cases "current_term_of abstract_state node \<le> position_term other_position")
          case start_le: True
          have "restart_catch_up initial_configuration abstract_state node
                    ?old_persisted_state
                    (catch_up_via initial_configuration abstract_state node ?old_persisted_state (request # parent))"
            by (rule restart_catch_up_via[OF sent_history _ _ _ _ _ stale])
               (use request_position fields start_le q_term_later tip_lt term_pos in \<open>simp_all\<close>)
          then show ?thesis by blast
        next
          case later_term: False
          have "restart_catch_up initial_configuration abstract_state node
                    ?old_persisted_state
                    (catch_up_lower initial_configuration abstract_state node ?old_persisted_state (request # parent))"
            by (rule restart_catch_up_lower[OF sent_history _ _ _ _ _ stale])
               (use request_position fields later_term term_le_later tip_lt term_pos in \<open>simp_all\<close>)
          then show ?thesis by blast
        qed
      qed
    qed
qed

text \<open>
  The persisted state of a node that reads the one that its paths guarantee (\<open>stored_node\<close>: it is starting up, or running as a coordinating-only node) rises when the paths change: a step of a write
  that is not the last, a start that writes nothing, or the first step of a start. The abstract node catches up with the new persisted state by silent transitions, exactly as with a restart
  that reads that state (\<open>restart_catch_up_started\<close>), and nothing else is observable: a node that is not master-eligible sends nothing that the link reads (\<open>wire_link\<close> only ties the
  messages of master-eligible nodes). \<open>simulate_new_state\<close> says this for any state \<open>new_state\<close> that differs from \<open>state\<close> in the lifecycle of \<open>node\<close> alone, in which the node is coordinating-only and persists a state that is
  ahead of the one that it had (\<open>ahead_ok\<close>) and that its memory does not fall below: this is the link to the persisted state of a node that is not master-eligible (\<open>persisted_state_link\<close>), which
  the memory of the node must meet. \<open>simulate_persisted_rise\<close> is the case in which the in-memory state of the node does not change: the new persisted state must still not exceed what the node holds in memory (\<open>bounds\<close>: the
  guarantee is at most the state that the node started with); the in-memory state of one that is starting up does not change either (\<open>starting_memory\<close>), and the new persisted state must not exceed the state that
  it holds in memory (\<open>bounds_starting\<close>: the guarantee is at most the state that the start reads, which is the state that the memory was built from).
\<close>

lemma simulate_new_state:
  assumes started: "java_started state node"
  assumes ahead: "ahead_ok
                      initial_configuration
                      (java_messages state)
                      (java_persisted_state state node)
                      new_persisted_state"
  assumes msgs: "java_messages new_state = java_messages state"
  assumes others: "\<And>other_node. other_node \<noteq> node \<Longrightarrow> java_node new_state other_node = java_node state other_node"
  assumes alive_new: "\<not> java_decommissioned new_state node"
  assumes pers: "java_persisted_state new_state node = new_persisted_state"
  assumes role: "node_role (java_memory new_state node) = Coordinating_Only"
  assumes won: "\<not> election_won (java_memory new_state node)" "join_votes (java_memory new_state node) = {}"
    "publish_votes (java_memory new_state node) = {}"
  assumes mem1: "position_term (last_accepted_position (java_memory new_state node)) \<le> current_term (java_memory new_state node)"
  assumes mem2: "on_disk_term new_persisted_state \<le> current_term (java_memory new_state node)"
    "on_disk_position new_persisted_state \<le> last_accepted_position (java_memory new_state node)"
  assumes mem3: "\<And>startup_term startup_position.
      startup_persisted (java_memory new_state node) = Some (startup_term, startup_position) \<Longrightarrow>
      on_disk_term new_persisted_state \<le> startup_term
      \<and> on_disk_position new_persisted_state \<le> startup_position
      \<and> position_term startup_position \<le> on_disk_term new_persisted_state
      \<and> startup_term \<le> current_term (java_memory new_state node)
      \<and> startup_position \<le> last_accepted_position (java_memory new_state node)"
  shows "\<exists>next_abstract_state. (silent_transition initial_configuration)\<^sup>*\<^sup>* abstract_state next_abstract_state
                               \<and> linked initial_configuration new_state next_abstract_state
                               \<and> publications_sent next_abstract_state = publications_sent abstract_state"
proof -
  have alive: "\<not> java_decommissioned state node"
    using started by (cases "java_node state node") (simp_all add: java_started_def java_decommissioned_def)
  obtain next_abstract_state where rc_next: "restart_catch_up
                                                 initial_configuration
                                                 abstract_state
                                                 node
                                                 new_persisted_state
                                                 next_abstract_state"
    using restart_catch_up_started[OF alive started ahead] by blast
  then have steps: "(silent_transition initial_configuration)\<^sup>*\<^sup>* abstract_state next_abstract_state"
    and grown: "grows abstract_state next_abstract_state"
    and frame: "\<And>other_node. other_node \<noteq> node \<Longrightarrow> node_frame
                                                     abstract_state
                                                     next_abstract_state
                                                     other_node"
    and sent: "publications_sent next_abstract_state = publications_sent abstract_state"
    and persisted_state_next: "\<And>other_role. memory_persisted_state_link
                                                initial_configuration
                                                next_abstract_state
                                                node
                                                (memory_of_persisted_state other_role new_persisted_state)"
    unfolding restart_catch_up_def by blast+
  have reach_next: "abstract_model.abstract_reachable initial_configuration next_abstract_state"
    by (rule silent_transitions_reachable[OF reach steps])
  have refl: "persisted_state_catch_up
                  initial_configuration
                  next_abstract_state
                  node
                  new_persisted_state"
    by (rule persisted_state_catch_up_refl[OF reach_next persisted_state_next[of Coordinating_Only]])
  have link_new: "persisted_state_link
                      initial_configuration
                      next_abstract_state
                      node
                      (java_memory new_state node)
                      new_persisted_state"
  proof (cases "startup_persisted (java_memory new_state node)")
    case None
    then show ?thesis using refl role mem1 mem2 by (simp add: persisted_state_link_def)
  next
    case (Some pair)
    then obtain startup_term startup_position where eq: "startup_persisted (java_memory new_state node) = Some (startup_term, startup_position)"
      by (cases pair) simp
    show ?thesis using refl role mem1 mem2 mem3[OF eq] eq by (simp add: persisted_state_link_def)
  qed
  have "linked initial_configuration new_state next_abstract_state"
  proof (rule link_update[OF link grown, where node = node])
    show "\<And>other_node. other_node \<noteq> node \<Longrightarrow> java_memory new_state other_node = java_memory state other_node
                                           \<and> java_persisted_state new_state other_node = java_persisted_state state other_node"
      using others by (simp add: java_memory_def java_persisted_state_def)
    show "node_role (java_memory new_state node) = Master_Eligible \<Longrightarrow> node_link
                                                                         initial_configuration
                                                                         next_abstract_state
                                                                         node
                                                                         (java_memory new_state node)"
      using role by simp
    show "\<And>other_node. other_node \<noteq> node \<Longrightarrow> node_frame abstract_state next_abstract_state other_node" by (rule frame)
    show "node_role (java_memory new_state node) = Master_Eligible \<Longrightarrow>
        java_persisted_state new_state node = persisted_state_of (java_memory new_state node)" using role by simp
    show "node_role (java_memory new_state node) = Master_Eligible \<Longrightarrow>
        \<forall>voter\<in>publish_votes (java_memory new_state node).
          Response_Msg
              voter
              Master_Eligible
              (address_of new_state node)
              (last_published_position (java_memory new_state node))
            \<in> java_messages new_state" using role by simp
    show "node_role (java_memory new_state node) = Data_Only \<Longrightarrow> memory_link
                                                                   next_abstract_state
                                                                   node
                                                                   (java_memory new_state node)"
      using role by simp
    show "node_role (java_memory new_state node) \<noteq> Master_Eligible \<Longrightarrow>
        \<not> election_won (java_memory new_state node)
        \<and> join_votes (java_memory new_state node) = {}
        \<and> publish_votes (java_memory new_state node) = {}" using won by blast
    show "node_role (java_memory new_state node) \<noteq> Master_Eligible \<Longrightarrow>
        persisted_state_link
            initial_configuration
            next_abstract_state
            node
            (java_memory new_state node)
            (java_persisted_state new_state node)"
      using link_new pers by simp
    show "java_messages state \<subseteq> java_messages new_state" using msgs by simp
    show "\<And>message. message \<in> java_messages new_state \<Longrightarrow> message \<notin> java_messages state \<Longrightarrow> wire_link next_abstract_state message"
      using msgs by simp
    show "wire_unique (java_messages new_state)" using linkedD(4)[OF link] msgs by simp
    show "\<And>other_node. other_node \<noteq> node \<Longrightarrow> java_node new_state other_node = java_node state other_node" by (rule others)
    show "\<not> java_decommissioned new_state node" by (rule alive_new)
  qed
  then show ?thesis using steps sent by (intro exI[of _ next_abstract_state]) simp
qed

lemma simulate_persisted_rise:
  assumes started: "java_started state node"
  assumes stored: "stored_node state node"
  assumes ahead: "ahead_ok
                      initial_configuration
                      (java_messages state)
                      (java_persisted_state state node)
                      new_persisted_state"
  assumes bounds: "java_running state node \<Longrightarrow> \<exists>startup_term startup_position.
      startup_persisted (java_memory state node) = Some (startup_term, startup_position)
      \<and> on_disk_term new_persisted_state \<le> startup_term
      \<and> on_disk_position new_persisted_state \<le> startup_position"
  assumes bounds_starting: "java_starting state node \<Longrightarrow>
      on_disk_term new_persisted_state \<le> current_term (java_memory state node)
      \<and> on_disk_position new_persisted_state \<le> last_accepted_position (java_memory state node)"
  assumes msgs: "java_messages new_state = java_messages state"
  assumes others: "\<And>other_node. other_node \<noteq> node \<Longrightarrow> java_node new_state other_node = java_node state other_node"
  assumes alive_new: "\<not> java_decommissioned new_state node"
  assumes memory: "java_memory new_state node = java_memory state node"
  assumes pers: "java_persisted_state new_state node = new_persisted_state"
  shows "\<exists>next_abstract_state. (silent_transition initial_configuration)\<^sup>*\<^sup>* abstract_state next_abstract_state
                               \<and> linked initial_configuration new_state next_abstract_state
                               \<and> publications_sent next_abstract_state = publications_sent abstract_state"
proof -
  have alive: "\<not> java_decommissioned state node"
    using started by (cases "java_node state node") (simp_all add: java_started_def java_decommissioned_def)
  have old_link: "persisted_state_link
                      initial_configuration
                      abstract_state
                      node
                      (java_memory state node)
                      (java_persisted_state state node)"
  proof -
    have "node_role (java_memory state node) \<noteq> Master_Eligible"
    proof (cases "java_running state node")
      case True
      then show ?thesis using stored_node_running[OF True stored] by simp
    next
      case False
      with stored have "java_starting state node" unfolding stored_node_def by blast
      then obtain paths loaded ephemeral where "java_node state node
                                                = Starting paths loaded ephemeral" unfolding java_starting_def by blast
      then show ?thesis by (simp add: java_memory_def)
    qed
    then show ?thesis using linkedD(8)[OF link alive] by blast
  qed
  have facts: "node_role (java_memory state node) = Coordinating_Only
               \<and> \<not> election_won (java_memory state node)
               \<and> join_votes (java_memory state node) = {}
               \<and> publish_votes (java_memory state node) = {}
               \<and> position_term (last_accepted_position (java_memory state node)) \<le> current_term (java_memory state node)
               \<and> on_disk_term new_persisted_state \<le> current_term (java_memory state node)
               \<and> on_disk_position new_persisted_state \<le> last_accepted_position (java_memory state node)
               \<and> (\<forall>startup_term startup_position.
                    startup_persisted (java_memory state node) = Some (startup_term, startup_position) \<longrightarrow>
                    on_disk_term new_persisted_state \<le> startup_term
                    \<and> on_disk_position new_persisted_state \<le> startup_position
                    \<and> position_term startup_position \<le> on_disk_term new_persisted_state
                    \<and> startup_term \<le> current_term (java_memory state node)
                    \<and> startup_position \<le> last_accepted_position (java_memory state node))"
  proof (cases "java_running state node")
    case False
    with stored have starting: "java_starting state node" unfolding stored_node_def by blast
    then obtain paths loaded ephemeral where node_eq: "java_node state node
                                                       = Starting paths loaded ephemeral"
      unfolding java_starting_def by blast
    have mem_old: "java_memory state node = starting_memory loaded ephemeral" using node_eq by (simp add: java_memory_def)
    have below: "on_disk_term new_persisted_state \<le> on_disk_term loaded" "on_disk_position new_persisted_state \<le> on_disk_position loaded"
      using bounds_starting[OF starting] by (simp_all add: mem_old)
    have wf_loaded: "position_term (on_disk_position loaded) \<le> on_disk_term loaded"
      using old_link unfolding persisted_state_link_def mem_old by simp
    show ?thesis using below wf_loaded by (simp add: mem_old)
  next
    case running: True
    have role_old: "node_role (java_memory state node) = Coordinating_Only" by (rule stored_node_running[OF running stored])
    obtain startup_term startup_position where startup: "startup_persisted (java_memory state node) = Some (startup_term, startup_position)"
      and below: "on_disk_term new_persisted_state \<le> startup_term" "on_disk_position new_persisted_state \<le> startup_position"
      using bounds[OF running] by blast
    from old_link role_old startup have old_facts:
      "position_term (last_accepted_position (java_memory state node)) \<le> current_term (java_memory state node)"
      "position_term startup_position \<le> on_disk_term (java_persisted_state state node)"
      "startup_term \<le> current_term (java_memory state node)"
      "startup_position \<le> last_accepted_position (java_memory state node)"
      unfolding persisted_state_link_def by simp_all
    have term_up: "on_disk_term (java_persisted_state state node) \<le> on_disk_term new_persisted_state"
      by (rule ahead_ok_rank_term(2)[OF ahead])
    have "\<not> election_won (java_memory state node)" "join_votes (java_memory state node) = {}" "publish_votes (java_memory state node) = {}"
      using linkedD(7)[OF link alive] linkedD(9)[OF link alive] linkedD(10)[OF link alive] role_old by simp_all
    then show ?thesis using role_old startup below old_facts term_up by (auto intro: order_trans)
  qed
  show ?thesis
    by (rule simulate_new_state[OF started ahead msgs others alive_new pers])
       (use facts memory in \<open>simp_all\<close>)
qed

text \<open>
  A coordinating-only node that starts writes nothing: its persisted state is the one that it had, and its abstract node stays
  where it was. It remembers the state that it read, which is not behind its persisted state (\<open>persisted_state_link\<close>). A node that has
  never started reads the empty on-disk state, and it persists the empty on-disk state too.
\<close>

lemma simulate_restart_reads_coordinating:
  assumes target: "start_target initial_configuration state node read_state"
  assumes alive: "\<not> java_decommissioned state node"
  assumes recorded: "recorded = java_recorded state node"
  assumes rise: "java_started state node \<Longrightarrow>
      ahead_ok
          initial_configuration
          (java_messages state)
          (java_persisted_state state node)
          (node_guarantee_state state node)"
  assumes read_rise: "java_started state node \<Longrightarrow>
      ahead_ok
          initial_configuration
          (java_messages state)
          (node_guarantee_state state node)
          read_state"
  shows "\<exists>next_abstract_state. (silent_transition initial_configuration)\<^sup>*\<^sup>* abstract_state next_abstract_state
                               \<and> linked
                                     initial_configuration
                                     (java_start
                                          state
                                          node
                                          ((memory_of_persisted_state Coordinating_Only read_state)\<lparr>ephemeral_id := ephemeral\<rparr>)
                                          paths
                                          recorded)
                                     next_abstract_state
                               \<and> publications_sent next_abstract_state = publications_sent abstract_state"
proof (cases "java_started state node")
  case started: True
  let ?new_memory = "(memory_of_persisted_state Coordinating_Only read_state)\<lparr>ephemeral_id := ephemeral\<rparr>"
  let ?new_state = "java_start state node ?new_memory paths recorded"
  have mem_eq: "java_memory ?new_state node = ?new_memory" by (simp add: java_start_def java_memory_def)
  have pers: "java_persisted_state ?new_state node = node_guarantee_state state node"
    by (simp add: recorded node_guarantee_state_def)
  have cu: "persisted_state_catch_up
                initial_configuration
                abstract_state
                node
                (java_persisted_state state node)"
    by (rule started_persisted_state_catch_up[OF alive started])
  then have persisted_state_wf: "position_term (on_disk_position (java_persisted_state state node)) \<le> on_disk_term (java_persisted_state state node)"
    unfolding persisted_state_catch_up_def by blast
  have kinds: "ahead_ok
                   initial_configuration
                   (java_messages state)
                   (java_persisted_state state node)
                   read_state"
    using target started unfolding start_target_def by blast
  note bounds = ahead_ok_bounds[OF kinds persisted_state_wf]
  note ahead = rise[OF started]
  note read = read_rise[OF started]
  have term_up: "on_disk_term (java_persisted_state state node) \<le> on_disk_term (node_guarantee_state state node)"
    by (rule ahead_ok_rank_term(2)[OF ahead])
  have below_term: "on_disk_term (node_guarantee_state state node) \<le> on_disk_term read_state"
    by (rule ahead_ok_rank_term(2)[OF read])
  have below_position: "on_disk_position (node_guarantee_state state node) \<le> on_disk_position read_state"
    by (rule on_disk_state_order_position_le[OF ahead_ok_rank_term(1)[OF read]])
  show ?thesis
  proof (rule simulate_new_state[OF started ahead, where new_state = ?new_state])
    show "java_messages ?new_state = java_messages state" by (simp add: java_start_def)
    show "\<And>other_node. other_node \<noteq> node \<Longrightarrow> java_node ?new_state other_node = java_node state other_node"
      by (simp add: java_start_def)
    show "\<not> java_decommissioned ?new_state node" by (simp add: java_start_def java_decommissioned_def)
    show "java_persisted_state ?new_state node = node_guarantee_state state node" by (rule pers)
    show "node_role (java_memory ?new_state node) = Coordinating_Only" by (simp add: mem_eq)
    show "\<not> election_won (java_memory ?new_state node)" by (simp add: mem_eq memory_of_persisted_state_def)
    show "join_votes (java_memory ?new_state node) = {}" by (simp add: mem_eq memory_of_persisted_state_def)
    show "publish_votes (java_memory ?new_state node) = {}" by (simp add: mem_eq memory_of_persisted_state_def)
    show "position_term (last_accepted_position (java_memory ?new_state node)) \<le> current_term (java_memory ?new_state node)"
      using bounds(1,3) by (auto simp: mem_eq memory_of_persisted_state_def intro: order_trans)
    show "on_disk_term (node_guarantee_state state node) \<le> current_term (java_memory ?new_state node)"
      using below_term by (simp add: mem_eq memory_of_persisted_state_def)
    show "on_disk_position (node_guarantee_state state node) \<le> last_accepted_position (java_memory ?new_state node)"
      using below_position by (simp add: mem_eq memory_of_persisted_state_def)
  next
    fix startup_term startup_position
    assume "startup_persisted (java_memory ?new_state node) = Some (startup_term, startup_position)"
    then have eq: "startup_term = on_disk_term read_state" "startup_position = on_disk_position read_state"
      by (simp_all add: mem_eq memory_of_persisted_state_def)
    show "on_disk_term (node_guarantee_state state node) \<le> startup_term
          \<and> on_disk_position (node_guarantee_state state node) \<le> startup_position
          \<and> position_term startup_position \<le> on_disk_term (node_guarantee_state state node)
          \<and> startup_term \<le> current_term (java_memory ?new_state node)
          \<and> startup_position \<le> last_accepted_position (java_memory ?new_state node)"
      using eq below_term below_position bounds(3) term_up by (auto simp: mem_eq memory_of_persisted_state_def intro: order_trans)
  qed
next
  case unstarted: False
  obtain new_state where new_state_eq:
    "new_state = java_start
                     state
                     node
                     ((memory_of_persisted_state Coordinating_Only read_state)\<lparr>ephemeral_id := ephemeral\<rparr>)
                     paths
                     recorded" by simp
  let ?new_memory = "(memory_of_persisted_state Coordinating_Only read_state)\<lparr>ephemeral_id := ephemeral\<rparr>"
  have never: "java_node state node = Never_Started" using alive unstarted
    by (cases "java_node state node") (simp_all add: java_started_def java_decommissioned_def)
  have read: "read_state = no_on_disk_state" using target unstarted unfolding start_target_def by blast
  have cu: "persisted_state_catch_up
                initial_configuration
                abstract_state
                node
                unstarted_persisted_state"
    using linkedD(8)[OF link alive] never unfolding persisted_state_link_def
    by (simp add: java_memory_def java_persisted_state_def unstarted_memory_def)
  have persisted_state_link_holds: "persisted_state_link initial_configuration abstract_state node ?new_memory unstarted_persisted_state"
    using cu read unfolding persisted_state_link_def
    by (simp add: memory_of_persisted_state_def unstarted_persisted_state_def no_on_disk_state_def)
  have rec_none: "java_recorded state node = {}" using never by (simp add: java_recorded_def)
  have pers_new: "java_persisted_state new_state node = unstarted_persisted_state"
    using recorded rec_none by (simp add: new_state_eq unstarted_persisted_state_def no_on_disk_state_def)
  have "linked initial_configuration new_state abstract_state"
  proof (rule link_update[OF link grows_refl, where node = node])
    show "\<And>other_node. other_node \<noteq> node \<Longrightarrow> java_memory new_state other_node = java_memory state other_node
                                           \<and> java_persisted_state new_state other_node = java_persisted_state state other_node"
      by (simp add: new_state_eq)
    show "node_role (java_memory new_state node) = Master_Eligible \<Longrightarrow>
        node_link initial_configuration abstract_state node (java_memory new_state node)"
      by (simp add: new_state_eq)
    show "\<And>other_node. other_node \<noteq> node \<Longrightarrow> node_frame abstract_state abstract_state other_node" by simp
    show "node_role (java_memory new_state node) = Master_Eligible \<Longrightarrow>
        java_persisted_state new_state node = persisted_state_of (java_memory new_state node)"
      by (simp add: new_state_eq)
    show "node_role (java_memory new_state node) = Master_Eligible \<Longrightarrow>
        \<forall>voter\<in>publish_votes (java_memory new_state node).
          Response_Msg
              voter
              Master_Eligible
              (address_of new_state node)
              (last_published_position (java_memory new_state node))
            \<in> java_messages new_state"
      by (simp add: new_state_eq)
    show "node_role (java_memory new_state node) = Data_Only \<Longrightarrow>
        memory_link abstract_state node (java_memory new_state node)"
      by (simp add: new_state_eq)
    show "node_role (java_memory new_state node) \<noteq> Master_Eligible \<Longrightarrow>
        \<not> election_won (java_memory new_state node)
        \<and> join_votes (java_memory new_state node) = {}
        \<and> publish_votes (java_memory new_state node) = {}"
      by (simp add: new_state_eq memory_of_persisted_state_def)
    show "node_role (java_memory new_state node) \<noteq> Master_Eligible \<Longrightarrow>
        persisted_state_link
            initial_configuration
            abstract_state
            node
            (java_memory new_state node)
            (java_persisted_state new_state node)"
      using persisted_state_link_holds pers_new by (simp add: new_state_eq)
    show "java_messages state \<subseteq> java_messages new_state" by (simp add: new_state_eq)
    show "\<And>message. message \<in> java_messages new_state \<Longrightarrow> message \<notin> java_messages state \<Longrightarrow>
          wire_link abstract_state message"
      by (simp add: new_state_eq)
    show "wire_unique (java_messages new_state)"
      using linkedD(4)[OF link] by (simp add: new_state_eq)
    show "\<And>other_node. other_node \<noteq> node \<Longrightarrow> java_node new_state other_node = java_node state other_node"
      by (simp add: new_state_eq)
    show "\<not> java_decommissioned new_state node" by (simp add: new_state_eq)
  qed
  then show ?thesis using new_state_eq by (intro exI[of _ abstract_state]) simp
qed

lemma simulate_restart_reads_moving:
  assumes target: "start_target initial_configuration state node read_state"
  assumes alive: "\<not> java_decommissioned state node"
  assumes noncoordinating: "new_role \<noteq> Coordinating_Only"
  shows "\<exists>next_abstract_state. (silent_transition initial_configuration)\<^sup>*\<^sup>* abstract_state next_abstract_state
                               \<and> linked
                                     initial_configuration
                                     (java_start
                                          state
                                          node
                                          ((memory_of_persisted_state new_role read_state)\<lparr>ephemeral_id := ephemeral\<rparr>)
                                          paths
                                          recorded)
                                     next_abstract_state
                               \<and> publications_sent next_abstract_state = publications_sent abstract_state"
proof -
  have unstarted_read: "\<not> java_started state node \<Longrightarrow> read_state = no_on_disk_state"
    using target unfolding start_target_def by blast
  let ?old_persisted_state = "read_state"
  let ?new_memory = "(memory_of_persisted_state new_role ?old_persisted_state)\<lparr>ephemeral_id := ephemeral\<rparr>"
  obtain new_state where new_state_def: "new_state = java_start state node ?new_memory paths recorded" by simp
  have new_state_eq: "new_state = java_start state node ?new_memory paths recorded" by (rule new_state_def)
  have cu_persisted_state: "java_started state node \<Longrightarrow> persisted_state_catch_up
                                                          initial_configuration
                                                          abstract_state
                                                          node
                                                          (java_persisted_state state node)"
    using started_persisted_state_catch_up[OF alive] by blast
  have rc: "\<exists>next_abstract_state. restart_catch_up initial_configuration abstract_state node ?old_persisted_state next_abstract_state"
  proof (cases "java_started state node")
    case unstarted: False
    then have never: "java_node state node = Never_Started" using alive
      by (cases "java_node state node") (simp_all add: java_started_def java_decommissioned_def)
    have "persisted_state_catch_up
              initial_configuration
              abstract_state
              node
              unstarted_persisted_state"
      using linkedD(8)[OF link alive] never unfolding persisted_state_link_def
      by (simp add: java_memory_def java_persisted_state_def unstarted_memory_def)
    from persisted_state_catch_up_unstarted_empty[OF reach this]
    have "persisted_state_catch_up initial_configuration abstract_state node ?old_persisted_state" by (simp add: unstarted_read[OF unstarted])
    then show ?thesis by (blast intro: restart_catch_up_old[OF reach])
  next
    case started: True
    have kinds: "ahead_ok
                     initial_configuration
                     (java_messages state)
                     (java_persisted_state state node) ?old_persisted_state"
      using target started unfolding start_target_def by blast
    from restart_catch_up_started[OF alive started kinds]
    show ?thesis by simp
  qed
  obtain next_abstract_state where rc_next: "restart_catch_up
                                                 initial_configuration
                                                 abstract_state
                                                 node ?old_persisted_state next_abstract_state"
    using rc by blast
  then have steps: "(silent_transition initial_configuration)\<^sup>*\<^sup>* abstract_state next_abstract_state"
    and grown: "grows abstract_state next_abstract_state"
    and frame: "\<And>other_node. other_node \<noteq> node \<Longrightarrow> node_frame
                                                     abstract_state
                                                     next_abstract_state
                                                     other_node"
    and sent: "publications_sent next_abstract_state = publications_sent abstract_state"
    and persisted_state_next: "\<And>other_role. memory_persisted_state_link
                                                initial_configuration
                                                next_abstract_state
                                                node
                                                (memory_of_persisted_state other_role ?old_persisted_state)"
    unfolding restart_catch_up_def by blast+
  have reach_next: "abstract_model.abstract_reachable initial_configuration next_abstract_state"
    by (rule silent_transitions_reachable[OF reach steps])
  have transient: "transient_link initial_configuration next_abstract_state node ?new_memory"
    by (cases new_role) (simp_all add: transient_link_def memory_of_persisted_state_def
        abstract_model.active_leader_def abstract_model.fresh_votes_def)
  have master_link: "new_role = Master_Eligible \<Longrightarrow> node_link
                                                      initial_configuration
                                                      next_abstract_state
                                                      node ?new_memory"
    using persisted_state_next[of new_role] transient by (simp add: node_link_def)
  have refl: "persisted_state_catch_up initial_configuration next_abstract_state node ?old_persisted_state"
    by (rule persisted_state_catch_up_refl[OF reach_next persisted_state_next[of new_role]])
  have memory_link_holds: "new_role = Data_Only \<Longrightarrow> memory_link next_abstract_state node ?new_memory"
  proof -
    assume new_role: "new_role = Data_Only"
    have tip: "on_disk_position ?old_persisted_state = position_of_tip_of (publications_accepted next_abstract_state node)"
      and term_eq: "on_disk_term ?old_persisted_state = current_term_of next_abstract_state node"
      using persisted_state_next[of new_role] unfolding memory_persisted_state_link_configs_ok by simp_all
    have known: "on_disk_position ?old_persisted_state = position_zero
                 \<or> (\<exists>publication_history\<in>publications_sent next_abstract_state. position_of_tip_of publication_history = on_disk_position ?old_persisted_state)"
    proof (cases "publications_accepted next_abstract_state node = []")
      case True
      then show ?thesis using tip by simp
    next
      case False
      then show ?thesis using tip single_state.accepted_history_published[OF single_state.accepted_history_published_invariant[OF reach_next], of node] by auto
    qed
    have pos_term: "position_term (on_disk_position ?old_persisted_state) \<le> on_disk_term ?old_persisted_state"
      using refl unfolding persisted_state_catch_up_def by simp
    show "memory_link next_abstract_state node ?new_memory"
      using known tip term_eq pos_term unfolding memory_link_def by simp
  qed
  have persisted_state_link_holds: "new_role \<noteq> Master_Eligible \<Longrightarrow>
      persisted_state_link initial_configuration next_abstract_state node ?new_memory ?old_persisted_state"
  proof -
    assume not_master: "new_role \<noteq> Master_Eligible"
    have tip: "on_disk_position ?old_persisted_state = position_of_tip_of (publications_accepted next_abstract_state node)"
      and term_eq: "on_disk_term ?old_persisted_state = current_term_of next_abstract_state node"
      using persisted_state_next[of new_role] unfolding memory_persisted_state_link_configs_ok by simp_all
    have pos_term: "position_term (on_disk_position ?old_persisted_state) \<le> on_disk_term ?old_persisted_state"
      using refl unfolding persisted_state_catch_up_def by simp
    show "persisted_state_link initial_configuration next_abstract_state node ?new_memory ?old_persisted_state"
      using refl tip term_eq pos_term not_master
      unfolding persisted_state_link_def claimed_term_link_def claimed_state_link_def
      by (cases new_role) (simp_all add: memory_of_persisted_state_def)
  qed
  have "linked initial_configuration new_state next_abstract_state"
  proof (rule link_update[OF link grown, where node = node])
    show "\<And>other_node. other_node \<noteq> node \<Longrightarrow> java_memory new_state other_node = java_memory state other_node
                                           \<and> java_persisted_state new_state other_node = java_persisted_state state other_node" by (simp add: new_state_eq)
    show "node_role (java_memory new_state node) = Master_Eligible \<Longrightarrow>
        node_link initial_configuration next_abstract_state node (java_memory new_state node)"
      using master_link by (simp add: new_state_eq)
    show "\<And>other_node. other_node \<noteq> node \<Longrightarrow> node_frame abstract_state next_abstract_state other_node" by (rule frame)
    show "node_role (java_memory new_state node) = Master_Eligible \<Longrightarrow>
        java_persisted_state new_state node = persisted_state_of (java_memory new_state node)"
      by (simp add: new_state_eq)
    show "node_role (java_memory new_state node) = Master_Eligible \<Longrightarrow>
        \<forall>voter\<in>publish_votes (java_memory new_state node).
          Response_Msg
              voter
              Master_Eligible
              (address_of new_state node)
              (last_published_position (java_memory new_state node))
            \<in> java_messages new_state"
      by (simp add: new_state_eq)
    show "node_role (java_memory new_state node) = Data_Only \<Longrightarrow>
        memory_link next_abstract_state node (java_memory new_state node)"
      using memory_link_holds by (simp add: new_state_eq)
    show "node_role (java_memory new_state node) \<noteq> Master_Eligible \<Longrightarrow>
        \<not> election_won (java_memory new_state node)
        \<and> join_votes (java_memory new_state node) = {}
        \<and> publish_votes (java_memory new_state node) = {}"
      by (simp add: new_state_eq)
    show "node_role (java_memory new_state node) \<noteq> Master_Eligible \<Longrightarrow>
        persisted_state_link
            initial_configuration
            next_abstract_state
            node
            (java_memory new_state node)
            (java_persisted_state new_state node)"
      using persisted_state_link_holds noncoordinating by (cases new_role) (simp_all add: new_state_eq)
    show "java_messages state \<subseteq> java_messages new_state" by (simp add: new_state_eq)
    show "\<And>message. message \<in> java_messages new_state \<Longrightarrow> message \<notin> java_messages state \<Longrightarrow> wire_link next_abstract_state message"
      by (simp add: new_state_eq)
    show "wire_unique (java_messages new_state)"
      using linkedD(4)[OF link] by (simp add: new_state_eq)
    show "\<And>other_node. other_node \<noteq> node \<Longrightarrow> java_node new_state other_node = java_node state other_node"
      by (simp add: new_state_eq)
    show "\<not> java_decommissioned new_state node" by (simp add: new_state_eq)
  qed
  note linked_new = this
  show ?thesis using linked_new[unfolded new_state_def] steps sent by (intro exI[of _ next_abstract_state]) simp
qed


text \<open>
  A restart. A node that is not coordinating-only persists the on-disk state that it read, and its abstract node catches up with it
  (\<open>simulate_restart_reads_moving\<close>). A coordinating-only node persists nothing, so its abstract node does not move
  (\<open>simulate_restart_reads_coordinating\<close>).
\<close>

lemma simulate_restart_reads:
  assumes target: "start_target initial_configuration state node read_state"
  assumes alive: "\<not> java_decommissioned state node"
  assumes rise: "new_role = Coordinating_Only \<Longrightarrow> java_started state node \<Longrightarrow>
      ahead_ok
          initial_configuration
          (java_messages state)
          (java_persisted_state state node)
          (node_guarantee_state state node)"
  assumes read_rise: "new_role = Coordinating_Only \<Longrightarrow> java_started state node \<Longrightarrow>
      ahead_ok
          initial_configuration
          (java_messages state)
          (node_guarantee_state state node)
          read_state"
  shows "\<exists>next_abstract_state. (silent_transition initial_configuration)\<^sup>*\<^sup>* abstract_state next_abstract_state
                               \<and> linked
                                     initial_configuration
                                     (java_start
                                          state
                                          node
                                          ((memory_of_persisted_state new_role read_state)\<lparr>ephemeral_id := ephemeral\<rparr>)
                                          paths
                                          (if new_role = Coordinating_Only then java_recorded state node else paths))
                                     next_abstract_state
                               \<and> publications_sent next_abstract_state = publications_sent abstract_state"
proof (cases "new_role = Coordinating_Only")
  case True
  then show ?thesis
    using simulate_restart_reads_coordinating[OF target alive refl, where ephemeral = ephemeral and paths = paths]
          rise read_rise
    by simp
next
  case False
  then show ?thesis using simulate_restart_reads_moving[OF target alive False, where ephemeral = ephemeral and paths = paths
                                                                               and recorded = paths]
    by simp
qed

text \<open>
  A restart that respects the caller contract reads the persisted state, or one that a write
  of the node could have left behind (\<open>start_target\<close>, \<open>restart_paths_ok_read\<close>), so it is simulated by a chain of silent
  transitions: the abstract node catches up with the on-disk state that is read. A start of a coordinating-only node that writes nothing
  raises the persisted state, which is derived from the paths, to what its recorded paths guarantee (\<open>simulate_new_state\<close>): the guarantee state is ahead of the persisted state and is not ahead of the state that the restart reads
  (\<open>guarantee_ahead_ok\<close>), which is what the node remembers of its start.
\<close>

lemma simulate_restart_node:
  assumes contract: "action_contract
                         initial_configuration
                         state
                         (Java_GatewayMetaState_start node new_role paths read_state)"
  assumes restart: "restart_contract state node paths read_state"
  assumes start_rise: "guarantee_ahead_ok initial_configuration state"
  shows "\<exists>next_abstract_state. (silent_transition initial_configuration)\<^sup>*\<^sup>* abstract_state next_abstract_state
                               \<and> linked
                                     initial_configuration
                                     (java_call state (Java_GatewayMetaState_start
                                                           node
                                                           new_role
                                                           paths
                                                           read_state))
                                     next_abstract_state
                               \<and> publications_sent next_abstract_state = publications_sent abstract_state"
proof (cases "java_decommissioned state node")
  case True
  then have "java_call state (Java_GatewayMetaState_start node new_role paths read_state) = state" by simp
  then show ?thesis using link by (intro exI[of _ abstract_state]) simp
next
  case alive: False
  have target: "start_target initial_configuration state node read_state" using contract by simp
  have rise: "new_role = Coordinating_Only \<Longrightarrow> java_started state node \<Longrightarrow>
      ahead_ok
          initial_configuration
          (java_messages state)
          (java_persisted_state state node)
          (node_guarantee_state state node)"
    using start_rise unfolding guarantee_ahead_ok_def by blast
  have read_rise: "new_role = Coordinating_Only \<Longrightarrow> java_started state node \<Longrightarrow>
      ahead_ok
          initial_configuration
          (java_messages state)
          (node_guarantee_state state node)
          read_state"
    using start_rise restart unfolding guarantee_ahead_ok_def by blast
  have call: "java_call state (Java_GatewayMetaState_start node new_role paths read_state)
              = java_start
                    state
                    node
                    ((memory_of_persisted_state new_role read_state)\<lparr>ephemeral_id := Suc (java_ephemeral_id state node)\<rparr>)
                    paths
                    (if new_role = Coordinating_Only then java_recorded state node else paths)"
    using alive by simp
  show ?thesis
    unfolding call
    by (rule simulate_restart_reads[OF target alive rise read_rise])
qed

text \<open>
  The last step of the start of a node that has been writing its paths: the node finishes starting up, with the ephemeral ID that it
  was given when it started up. It reads the on-disk state in the same way as a start that does not write.
\<close>

lemma simulate_restart_complete:
  assumes contract: "action_contract
                         initial_configuration
                         state
                         (Java_GatewayMetaState_start node new_role paths read_state)"
  assumes alive: "\<not> java_decommissioned state node"
  assumes noncoordinating: "new_role \<noteq> Coordinating_Only"
  shows "\<exists>next_abstract_state. (silent_transition initial_configuration)\<^sup>*\<^sup>* abstract_state next_abstract_state
                               \<and> linked
                                     initial_configuration
                                     (java_complete state (Java_GatewayMetaState_start
                                                               node
                                                               new_role
                                                               paths
                                                               read_state))
                                     next_abstract_state
                               \<and> publications_sent next_abstract_state = publications_sent abstract_state"
proof -
  have "start_target initial_configuration state node read_state" using contract by simp
  from simulate_restart_reads[OF this alive, where new_role = new_role and ephemeral = "java_ephemeral_id state node" and paths = paths]
       noncoordinating
  show ?thesis by (simp add: java_complete_start)
qed

text \<open>
  The steps of one run of the worker of a data node that is not master-eligible. The abstract node of
  such a node is the state that it read at startup, so none of them changes the abstract state: they
  only move the on-disk state along the path that \<open>persisted_state_link\<close> allows, and the next restart catches the
  abstract node up (see \<open>simulate_restart_node\<close>). The votes and acceptances of this node were never
  counted, so nothing else needs to know about them.

  The claim snapshots the term and the state in memory, and \<open>persisted_state_link\<close> relates the snapshots to the persisted state
  and to the memory, as the later writes need. The write of the term needs the claimed term not to be
  behind the term on disk. The write of the state needs the term of the claimed position not to be
  ahead of the term on disk, which holds because a task writes the term first, and, if the claimed
  position is not the one at startup, a publication that was sent from a term that is not before the
  term at startup.
\<close>

lemma simulate_claim_persist:
  assumes contract: "action_contract
                         initial_configuration
                         state
                         (Java_AsyncPersistedState_doRun_claim node)"
  shows "\<exists>next_abstract_state. (next_abstract_state = abstract_state
                                \<or> abstract_model.transition
                                      initial_configuration
                                      abstract_state
                                      next_abstract_state)
                               \<and> linked
                                     initial_configuration
                                     (java_call state (Java_AsyncPersistedState_doRun_claim node))
                                     next_abstract_state
                               \<and> publications_sent next_abstract_state = publications_sent abstract_state"
proof (cases "node_role (java_memory state node) = Data_Only
              \<and> claimed_term (java_memory state node) = None
              \<and> claimed_state (java_memory state node) = None
              \<and> (new_current_term_queued (java_memory state node)
                 \<or> new_state_queued (java_memory state node))")
  case False
  have "java_call state (Java_AsyncPersistedState_doRun_claim node) = state"
    unfolding java_call.simps Let_def by (rule java_put_rejected) (use False in simp)
  then show ?thesis using link by (intro exI[of _ abstract_state]) simp
next
  case True
  let ?memory_state = "java_memory state node"
  let ?new_memory_state = "?memory_state\<lparr>
    new_current_term_queued := False,
    new_state_queued        := False,
    claimed_term            := (if new_current_term_queued ?memory_state then Some (current_term ?memory_state) else None),
    claimed_state           := (if new_state_queued ?memory_state
                                then Some (last_accepted_position ?memory_state, last_accepted_value ?memory_state)
                                else None)
  \<rparr>"
  from True have data: "node_role ?memory_state = Data_Only"
    and no_term: "claimed_term ?memory_state = None" and no_state: "claimed_state ?memory_state = None" by simp_all
  have not_master: "node_role ?memory_state \<noteq> Master_Eligible" using data by simp
  have running: "java_running state node" by (rule java_running_of_role) (simp add: data)
  then have started: "java_started state node" by simp
  then have alive: "\<not> java_decommissioned state node" by simp
  obtain new_state where new_state_def: "new_state = java_call state (Java_AsyncPersistedState_doRun_claim node)" by simp
  have new_state_eq: "new_state
                      = java_set state node (?new_memory_state)"
    using running True started new_state_def by (simp add: java_put_def Let_def)
  have ps_same: "java_persisted_state new_state node = java_persisted_state state node"
    unfolding new_state_eq by (rule java_set_nonmaster_same[OF running]) (simp_all add: data)
  have memory_link_old: "memory_link abstract_state node ?memory_state" by (rule linkedD(6)[OF link alive data])
  have persisted_state_link_old: "persisted_state_link initial_configuration abstract_state node ?memory_state (java_persisted_state state node)"
    by (rule linkedD(8)[OF link alive not_master])
  from memory_link_old have ml:
    "(last_accepted_position ?memory_state = position_zero
      \<or> (\<exists>publication_history\<in>publications_sent abstract_state.
            position_of_tip_of publication_history = last_accepted_position ?memory_state))"
    "position_term (last_accepted_position ?memory_state) \<le> current_term ?memory_state"
    "last_accepted_position ?memory_state = position_of_tip_of (publications_accepted abstract_state node)
     \<or> current_term_of abstract_state node \<le> position_term (last_accepted_position ?memory_state)"
    unfolding memory_link_def by auto
  from persisted_state_link_old data have old:
    "on_disk_term (java_persisted_state state node) \<le> current_term ?memory_state"
    "on_disk_position (java_persisted_state state node) \<le> last_accepted_position ?memory_state"
    "claimed_term_link ?memory_state (java_persisted_state state node)"
    "persisted_state_catch_up
         initial_configuration
         abstract_state
         node
         (java_persisted_state state node)"
    unfolding persisted_state_link_def by simp_all
  have unclaimed: "\<not> new_current_term_queued ?memory_state \<Longrightarrow> current_term ?memory_state \<le> on_disk_term (java_persisted_state state node)"
    using old(3) no_term unfolding claimed_term_link_def by simp
  have new_term_link: "claimed_term_link ?new_memory_state (java_persisted_state state node)"
    unfolding claimed_term_link_def using old(1) unclaimed by simp
  have new_state_link: "claimed_state_link abstract_state node ?new_memory_state (java_persisted_state state node)"
  proof (cases "new_state_queued ?memory_state")
    case False
    then show ?thesis unfolding claimed_state_link_def by simp
  next
    case True
    have bound: "position_term (last_accepted_position ?memory_state)
        \<le> (case (if new_current_term_queued ?memory_state then Some (current_term ?memory_state) else None) of
              None \<Rightarrow> on_disk_term (java_persisted_state state node) | Some claimed \<Rightarrow> claimed)"
      using ml(2) unclaimed by (cases "new_current_term_queued ?memory_state") (auto intro: order_trans)
    show ?thesis unfolding claimed_state_link_def using True bound old(2) ml(1,3) by (auto)
  qed
  have "linked initial_configuration new_state abstract_state"
  proof (rule link_update[OF link grows_refl, where node = node])
    show "\<And>other_node. other_node \<noteq> node \<Longrightarrow> java_memory new_state other_node = java_memory state other_node
                                           \<and> java_persisted_state new_state other_node = java_persisted_state state other_node"
      by (simp add: new_state_eq)
    show "node_role (java_memory new_state node) = Master_Eligible \<Longrightarrow>
        node_link initial_configuration abstract_state node (java_memory new_state node)"
      by (simp add: new_state_eq data)
    show "\<And>other_node. other_node \<noteq> node \<Longrightarrow> node_frame abstract_state abstract_state other_node" by simp
    show "node_role (java_memory new_state node) = Master_Eligible \<Longrightarrow> java_persisted_state new_state node = persisted_state_of (java_memory new_state node)"
      by (simp add: new_state_eq data)
    show "node_role (java_memory new_state node) = Master_Eligible \<Longrightarrow>
        \<forall>voter\<in>publish_votes (java_memory new_state node).
          Response_Msg
              voter
              Master_Eligible
              (address_of new_state node)
              (last_published_position (java_memory new_state node)) \<in> java_messages new_state"
      by (simp add: new_state_eq data)
    show "node_role (java_memory new_state node) = Data_Only \<Longrightarrow> memory_link
                                                                   abstract_state
                                                                   node
                                                                   (java_memory new_state node)"
      using memory_link_old unfolding memory_link_def by (simp add: new_state_eq)
    show "node_role (java_memory new_state node) \<noteq> Master_Eligible \<Longrightarrow>
        \<not> election_won (java_memory new_state node)
        \<and> join_votes (java_memory new_state node) = {}
        \<and> publish_votes (java_memory new_state node) = {}"
      using linkedD(7)[OF link alive not_master] linkedD(9)[OF link alive not_master] linkedD(10)[OF link alive not_master]
      by (simp add: new_state_eq)
    show "node_role (java_memory new_state node) \<noteq> Master_Eligible \<Longrightarrow>
        persisted_state_link
            initial_configuration
            abstract_state
            node
            (java_memory new_state node)
            (java_persisted_state new_state node)"
      by (subst ps_same)
         (use old new_term_link new_state_link data in \<open>unfold persisted_state_link_def; simp add: new_state_eq\<close>)
    show "java_messages state \<subseteq> java_messages new_state" by (simp add: new_state_eq)
    show "\<And>message. message \<in> java_messages new_state \<Longrightarrow> message \<notin> java_messages state \<Longrightarrow> wire_link abstract_state message"
      by (simp add: new_state_eq)
    show "wire_unique (java_messages new_state)" using linkedD(4)[OF link] by (simp add: new_state_eq)
    show "\<And>other_node. other_node \<noteq> node \<Longrightarrow> java_node new_state other_node = java_node state other_node"
      by (simp add: new_state_eq)
    show "\<not> java_decommissioned new_state node" by (simp add: new_state_eq)
  qed
  then show ?thesis unfolding new_state_def by (intro exI[of _ abstract_state]) simp
qed

lemma simulate_persist_term:
  assumes contract: "action_contract
                         initial_configuration
                         state
                         (Java_AsyncPersistedState_doRun_setCurrentTerm node)"
  shows "\<exists>next_abstract_state. (next_abstract_state = abstract_state
                                \<or> abstract_model.transition
                                      initial_configuration
                                      abstract_state
                                      next_abstract_state)
                               \<and> linked
                                     initial_configuration
                                     (java_call state (Java_AsyncPersistedState_doRun_setCurrentTerm node))
                                     next_abstract_state
                               \<and> publications_sent next_abstract_state = publications_sent abstract_state"
proof (cases "node_role (java_memory state node) = Data_Only
              \<and> claimed_term (java_memory state node) \<noteq> None")
  case False
  then have "java_call state (Java_AsyncPersistedState_doRun_setCurrentTerm node) = state" using False by (auto simp: java_persist_def Let_def)
  then show ?thesis using link by (intro exI[of _ abstract_state]) simp
next
  case True
  let ?memory_state = "java_memory state node"
  obtain claimed where claimed: "claimed_term ?memory_state = Some claimed" using True by auto
  let ?new_persisted_state = "(java_persisted_state state node)\<lparr>on_disk_term := claimed\<rparr>"
  let ?new_memory_state = "?memory_state\<lparr>
    claimed_term              := None,
    completed_persisted_state := Some ?new_persisted_state
  \<rparr>"
  from True have data: "node_role ?memory_state = Data_Only" by simp
  have not_master: "node_role ?memory_state \<noteq> Master_Eligible" using data by simp
  have running: "java_running state node" by (rule java_running_of_role) (simp add: data)
  then have started: "java_started state node" by simp
  then have alive: "\<not> java_decommissioned state node" by simp
  obtain new_state where new_state_def: "new_state = java_call state (Java_AsyncPersistedState_doRun_setCurrentTerm node)" by simp
  have new_state_eq: "new_state = java_set state node ?new_memory_state"
    using running True claimed started new_state_def by (simp add: java_persist_def Let_def)
  have memory_link_old: "memory_link abstract_state node ?memory_state" by (rule linkedD(6)[OF link alive data])
  have persisted_state_link_old: "persisted_state_link initial_configuration abstract_state node ?memory_state (java_persisted_state state node)"
    by (rule linkedD(8)[OF link alive not_master])
  from persisted_state_link_old data have old:
    "persisted_state_catch_up
         initial_configuration
         abstract_state
         node
         (java_persisted_state state node)"
    "on_disk_term (java_persisted_state state node) \<le> current_term ?memory_state"
    "on_disk_position (java_persisted_state state node) \<le> last_accepted_position ?memory_state"
    "claimed_term_link ?memory_state (java_persisted_state state node)"
    "claimed_state_link abstract_state node ?memory_state (java_persisted_state state node)"
    unfolding persisted_state_link_def by simp_all
  from old(4) claimed have c: "on_disk_term (java_persisted_state state node) \<le> claimed" "claimed \<le> current_term ?memory_state"
    "\<not> new_current_term_queued ?memory_state \<longrightarrow> current_term ?memory_state \<le> claimed"
    unfolding claimed_term_link_def by simp_all
  from old(1) have cu: "current_term_of abstract_state node \<le> on_disk_term (java_persisted_state state node)"
    "position_term (on_disk_position (java_persisted_state state node)) \<le> on_disk_term (java_persisted_state state node)"
    "position_of_tip_of (publications_accepted abstract_state node) \<le> on_disk_position (java_persisted_state state node)"
    "on_disk_position (java_persisted_state state node) = position_of_tip_of (publications_accepted abstract_state node)
     \<or> ((\<exists>publication_history\<in>publications_sent abstract_state.
            position_of_tip_of publication_history = on_disk_position (java_persisted_state state node))
        \<and> current_term_of abstract_state node \<le> position_term (on_disk_position (java_persisted_state state node)))"
    "on_disk_position (java_persisted_state state node) \<noteq> position_of_tip_of (publications_accepted abstract_state node) \<Longrightarrow>
      on_disk_accepted_configuration (java_persisted_state state node) = stale_config
      \<and> on_disk_committed_configuration (java_persisted_state state node) = stale_config"
    "persisted_state_configs_ok
         initial_configuration
         abstract_state
         node
         (java_persisted_state state node)"
    unfolding persisted_state_catch_up_def by blast+
  have ok_new: "persisted_state_configs_ok initial_configuration abstract_state node ?new_persisted_state"
    using cu(6) by simp
  have new_catch_up: "persisted_state_catch_up initial_configuration abstract_state node ?new_persisted_state"
    unfolding persisted_state_catch_up_def using cu(1-5) c(1) ok_new by (auto intro: order_trans)
  have new_term_link: "claimed_term_link ?new_memory_state ?new_persisted_state"
    unfolding claimed_term_link_def using c(3) by simp
  have new_state_link: "claimed_state_link abstract_state node ?new_memory_state ?new_persisted_state"
    using old(5) claimed unfolding claimed_state_link_def by (cases "claimed_state ?memory_state") (auto split: prod.splits)
  have "linked initial_configuration new_state abstract_state"
  proof (rule link_update[OF link grows_refl, where node = node])
    show "\<And>other_node. other_node \<noteq> node \<Longrightarrow> java_memory new_state other_node = java_memory state other_node
                                           \<and> java_persisted_state new_state other_node = java_persisted_state state other_node"
      by (simp add: new_state_eq)
    show "node_role (java_memory new_state node) = Master_Eligible \<Longrightarrow>
        node_link initial_configuration abstract_state node (java_memory new_state node)"
      by (simp add: new_state_eq data)
    show "\<And>other_node. other_node \<noteq> node \<Longrightarrow> node_frame abstract_state abstract_state other_node" by simp
    show "node_role (java_memory new_state node) = Master_Eligible \<Longrightarrow> java_persisted_state new_state node = persisted_state_of (java_memory new_state node)"
      by (simp add: new_state_eq data)
    show "node_role (java_memory new_state node) = Master_Eligible \<Longrightarrow>
        \<forall>voter\<in>publish_votes (java_memory new_state node).
          Response_Msg
              voter
              Master_Eligible
              (address_of new_state node)
              (last_published_position (java_memory new_state node)) \<in> java_messages new_state"
      by (simp add: new_state_eq data)
    show "node_role (java_memory new_state node) = Data_Only \<Longrightarrow> memory_link
                                                                   abstract_state
                                                                   node
                                                                   (java_memory new_state node)"
      using memory_link_old unfolding memory_link_def by (simp add: new_state_eq)
    show "node_role (java_memory new_state node) \<noteq> Master_Eligible \<Longrightarrow>
        \<not> election_won (java_memory new_state node)
        \<and> join_votes (java_memory new_state node) = {}
        \<and> publish_votes (java_memory new_state node) = {}"
      using linkedD(7)[OF link alive not_master] linkedD(9)[OF link alive not_master] linkedD(10)[OF link alive not_master]
      by (simp add: new_state_eq)
    show "node_role (java_memory new_state node) \<noteq> Master_Eligible \<Longrightarrow>
        persisted_state_link
            initial_configuration
            abstract_state
            node
            (java_memory new_state node)
            (java_persisted_state new_state node)"
      using new_catch_up c(2) old(3) new_term_link new_state_link data unfolding persisted_state_link_def by (simp add: new_state_eq)
    show "java_messages state \<subseteq> java_messages new_state" by (simp add: new_state_eq)
    show "\<And>message. message \<in> java_messages new_state \<Longrightarrow> message \<notin> java_messages state \<Longrightarrow> wire_link abstract_state message"
      by (simp add: new_state_eq)
    show "wire_unique (java_messages new_state)" using linkedD(4)[OF link] by (simp add: new_state_eq)
    show "\<And>other_node. other_node \<noteq> node \<Longrightarrow> java_node new_state other_node = java_node state other_node"
      by (simp add: new_state_eq)
    show "\<not> java_decommissioned new_state node" by (simp add: new_state_eq)
  qed
  then show ?thesis unfolding new_state_def by (intro exI[of _ abstract_state]) simp
qed

lemma simulate_persist_state:
  assumes contract: "action_contract
                         initial_configuration
                         state
                         (Java_AsyncPersistedState_doRun_setLastAcceptedState node)"
  shows "\<exists>next_abstract_state. (next_abstract_state = abstract_state
                                \<or> abstract_model.transition
                                      initial_configuration
                                      abstract_state
                                      next_abstract_state)
                               \<and> linked
                                     initial_configuration
                                     (java_call state (Java_AsyncPersistedState_doRun_setLastAcceptedState node))
                                     next_abstract_state
                               \<and> publications_sent next_abstract_state = publications_sent abstract_state"
proof (cases "node_role (java_memory state node) = Data_Only
              \<and> claimed_term (java_memory state node) = None
              \<and> claimed_state (java_memory state node) \<noteq> None")
  case False
  then have "java_call state (Java_AsyncPersistedState_doRun_setLastAcceptedState node) = state" using False by (auto simp: java_persist_def Let_def)
  then show ?thesis using link by (intro exI[of _ abstract_state]) simp
next
  case True
  let ?memory_state = "java_memory state node"
  obtain claimed_position claimed_value where claimed: "claimed_state ?memory_state = Some (claimed_position, claimed_value)"
    using True by auto
  let ?new_persisted_state = "(java_persisted_state state node)\<lparr>
    on_disk_position                := claimed_position,
    on_disk_value                   := claimed_value,
    on_disk_accepted_configuration  := stale_config,
    on_disk_committed_configuration := stale_config
  \<rparr>"
  let ?new_memory_state = "?memory_state\<lparr>
    claimed_state             := None,
    completed_persisted_state := Some ?new_persisted_state
  \<rparr>"
  from True have data: "node_role ?memory_state = Data_Only" and no_term: "claimed_term ?memory_state = None" by simp_all
  have not_master: "node_role ?memory_state \<noteq> Master_Eligible" using data by simp
  have running: "java_running state node" by (rule java_running_of_role) (simp add: data)
  then have started: "java_started state node" by simp
  then have alive: "\<not> java_decommissioned state node" by simp
  obtain new_state where new_state_def: "new_state = java_call state (Java_AsyncPersistedState_doRun_setLastAcceptedState node)" by simp
  have new_state_eq: "new_state = java_set state node ?new_memory_state"
    using running True claimed started new_state_def by (simp add: java_persist_def Let_def)
  have memory_link_old: "memory_link abstract_state node ?memory_state" by (rule linkedD(6)[OF link alive data])
  have persisted_state_link_old: "persisted_state_link initial_configuration abstract_state node ?memory_state (java_persisted_state state node)"
    by (rule linkedD(8)[OF link alive not_master])
  from persisted_state_link_old data have old:
    "persisted_state_catch_up
         initial_configuration
         abstract_state
         node
         (java_persisted_state state node)"
    "on_disk_term (java_persisted_state state node) \<le> current_term ?memory_state"
    "on_disk_position (java_persisted_state state node) \<le> last_accepted_position ?memory_state"
    "claimed_term_link ?memory_state (java_persisted_state state node)"
    "claimed_state_link abstract_state node ?memory_state (java_persisted_state state node)"
    unfolding persisted_state_link_def by simp_all
  from old(5) claimed no_term have c:
    "on_disk_position (java_persisted_state state node) \<le> claimed_position"
    "claimed_position \<le> last_accepted_position ?memory_state"
    "position_term claimed_position \<le> on_disk_term (java_persisted_state state node)"
    "claimed_position = position_zero
     \<or> (\<exists>publication_history\<in>publications_sent abstract_state. position_of_tip_of publication_history = claimed_position)"
    "claimed_position = position_of_tip_of (publications_accepted abstract_state node)
     \<or> current_term_of abstract_state node \<le> position_term claimed_position"
    unfolding claimed_state_link_def by simp_all
  have cu: "current_term_of abstract_state node \<le> on_disk_term (java_persisted_state state node)"
    "position_of_tip_of (publications_accepted abstract_state node) \<le> on_disk_position (java_persisted_state state node)"
    using old(1) unfolding persisted_state_catch_up_def by simp_all
  have new_catch_up: "persisted_state_catch_up initial_configuration abstract_state node ?new_persisted_state"
  proof (cases "claimed_position = position_of_tip_of (publications_accepted abstract_state node)")
    case True
    then show ?thesis using cu c(3) persisted_state_configs_ok_stale unfolding persisted_state_catch_up_def by (auto simp: stale_config_def)
  next
    case False
    with c(5) have start_le: "current_term_of abstract_state node \<le> position_term claimed_position" by simp
    have published: "\<exists>publication_history\<in>publications_sent abstract_state. position_of_tip_of publication_history = claimed_position"
    proof (cases "claimed_position = position_zero")
      case True
      with cu(2) c(1) have "position_of_tip_of (publications_accepted abstract_state node) \<le> position_zero" by simp
      then have "position_of_tip_of (publications_accepted abstract_state node) = position_zero" by (rule position_le_zero)
      with True False show ?thesis by simp
    next
      case nonzero: False
      then show ?thesis using c(4) by simp
    qed
    have start_le_pos: "position_of_tip_of (publications_accepted abstract_state node) \<le> claimed_position"
      using cu(2) c(1) by order
    show ?thesis using cu(1) c(3) start_le published False start_le_pos
      unfolding persisted_state_catch_up_def persisted_state_configs_ok_def by (auto simp: stale_config_def)
  qed
  have new_term_link: "claimed_term_link ?new_memory_state ?new_persisted_state"
    using old(4) no_term unfolding claimed_term_link_def by simp
  have new_state_link: "claimed_state_link abstract_state node ?new_memory_state ?new_persisted_state"
    unfolding claimed_state_link_def by simp
  have "linked initial_configuration new_state abstract_state"
  proof (rule link_update[OF link grows_refl, where node = node])
    show "\<And>other_node. other_node \<noteq> node \<Longrightarrow> java_memory new_state other_node = java_memory state other_node
                                           \<and> java_persisted_state new_state other_node = java_persisted_state state other_node"
      by (simp add: new_state_eq)
    show "node_role (java_memory new_state node) = Master_Eligible \<Longrightarrow>
        node_link initial_configuration abstract_state node (java_memory new_state node)"
      by (simp add: new_state_eq data)
    show "\<And>other_node. other_node \<noteq> node \<Longrightarrow> node_frame abstract_state abstract_state other_node" by simp
    show "node_role (java_memory new_state node) = Master_Eligible \<Longrightarrow> java_persisted_state new_state node = persisted_state_of (java_memory new_state node)"
      by (simp add: new_state_eq data)
    show "node_role (java_memory new_state node) = Master_Eligible \<Longrightarrow>
        \<forall>voter\<in>publish_votes (java_memory new_state node).
          Response_Msg
              voter
              Master_Eligible
              (address_of new_state node)
              (last_published_position (java_memory new_state node)) \<in> java_messages new_state"
      by (simp add: new_state_eq data)
    show "node_role (java_memory new_state node) = Data_Only \<Longrightarrow> memory_link
                                                                   abstract_state
                                                                   node
                                                                   (java_memory new_state node)"
      using memory_link_old unfolding memory_link_def by (simp add: new_state_eq)
    show "node_role (java_memory new_state node) \<noteq> Master_Eligible \<Longrightarrow>
        \<not> election_won (java_memory new_state node)
        \<and> join_votes (java_memory new_state node) = {}
        \<and> publish_votes (java_memory new_state node) = {}"
      using linkedD(7)[OF link alive not_master] linkedD(9)[OF link alive not_master] linkedD(10)[OF link alive not_master]
      by (simp add: new_state_eq)
    show "node_role (java_memory new_state node) \<noteq> Master_Eligible \<Longrightarrow>
        persisted_state_link
            initial_configuration
            abstract_state
            node
            (java_memory new_state node)
            (java_persisted_state new_state node)"
      using new_catch_up old(2) c(2) new_term_link new_state_link data unfolding persisted_state_link_def by (simp add: new_state_eq)
    show "java_messages state \<subseteq> java_messages new_state" by (simp add: new_state_eq)
    show "\<And>message. message \<in> java_messages new_state \<Longrightarrow> message \<notin> java_messages state \<Longrightarrow> wire_link abstract_state message"
      by (simp add: new_state_eq)
    show "wire_unique (java_messages new_state)" using linkedD(4)[OF link] by (simp add: new_state_eq)
    show "\<And>other_node. other_node \<noteq> node \<Longrightarrow> java_node new_state other_node = java_node state other_node"
      by (simp add: new_state_eq)
    show "\<not> java_decommissioned new_state node" by (simp add: new_state_eq)
  qed
  then show ?thesis unfolding new_state_def by (intro exI[of _ abstract_state]) simp
qed

end

end
