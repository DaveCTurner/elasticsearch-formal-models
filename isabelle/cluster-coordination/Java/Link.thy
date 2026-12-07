theory Link
  imports Caller_Contract "../Abstract/Current_History"
begin


section \<open>Relating the Java transcription to the abstract model\<close>

text \<open>
  The Java transcription of \<open>Model\<close> refines the abstract model of the abstract theories (\<open>State\<close> and the theories that import it).
  The relation \<open>linked initial_configuration state abstract_state\<close> holds between a Java state
  \<open>state\<close> and an abstract state \<open>abstract_state\<close> when the abstract state describes each node
  (\<open>node_link\<close>), the in-memory state and the persisted state of each node that is not master-eligible are related
  to it (\<open>memory_link\<close>, \<open>persisted_state_link\<close>), and each message (\<open>wire_link\<close>) corresponds to it.

  The abstract node of a master-eligible node is its state on disk, which its in-memory state writes
  through to. The abstract node of any other node is frozen: nobody counts its votes or its acceptances,
  so the abstract model need not follow what the worker of its \<open>AsyncPersistedState\<close> writes to disk, nor
  the replacement of the persisted state of a coordinating-only node. The persisted state of such a node only has to be one that the
  abstract node could catch up with (\<open>persisted_state_catch_up\<close>), because a node votes from its on-disk state after a restart:
  a restart makes the abstract node catch up with the on-disk state that is read (\<open>simulate_restart_node\<close>).

  Every Java call is simulated by at most one abstract transition, or by a chain of silent
  transitions (\<open>abstract_moves\<close>), so the safety properties of the abstract model hold in the Java
  model.
  Everything in this theory is a proof aid with no counterpart in the Java code.
\<close>

text \<open>
  \<open>has_quorum\<close> of \<open>Model\<close>, which follows \<open>VotingConfiguration.hasQuorum\<close>, is the \<open>quorum\<close> of
  the abstract model.
\<close>

lemma has_quorum_eq[simp]: "has_quorum configuration votes = quorum configuration votes"
  unfolding has_quorum_def quorum_def majority_def by auto

lemma quorum_nonempty: "quorum initial_configuration votes \<Longrightarrow> initial_configuration \<noteq> {}"
  unfolding quorum_def majority_def voting_nodes_of_def by auto

text \<open>A superset of a quorum is a quorum.\<close>

lemma quorum_grow:
  assumes quorate: "quorum initial_configuration votes"
  assumes subset: "votes \<subseteq> more_votes"
  shows "quorum initial_configuration more_votes"
proof -
  have finite_voters: "finite (voting_nodes_of initial_configuration)"
    using quorate unfolding quorum_def majority_def by simp
  have "card (voting_nodes_of initial_configuration \<inter> votes) \<le> card (voting_nodes_of initial_configuration \<inter> more_votes)"
    by (rule card_mono) (use finite_voters subset in auto)
  with quorate finite_voters show ?thesis unfolding quorum_def majority_def by auto
qed

lemma is_election_quorum_insert:
  "java_is_election_quorum node_memory_state votes \<Longrightarrow>
    java_is_election_quorum node_memory_state (insert voter votes)"
  unfolding java_is_election_quorum_def by (auto intro: quorum_grow)

text \<open>
  The marker configuration \<open>stale_config\<close> has no real node in it, so no set of votes is a quorum of it.
  A node that has won an election therefore has real configurations: nobody votes as the stale
  marker.
\<close>

lemma quorum_stale: "\<not> quorum stale_config votes"
  unfolding quorum_def majority_def stale_config_def voting_nodes_of_def by simp

lemma quorum_not_stale:
  assumes "quorum configuration votes"
  shows "configuration \<noteq> stale_config"
  using assms quorum_stale by blast

text \<open>
  What a leader has published. Either it has won its election but not yet
  published, so the abstract tip is behind the term and equals its durable
  history, or it has published its tip, which is in \<open>publications_sent\<close> and matches
  its last published position and configuration.
\<close>

definition known_tip :: "config \<Rightarrow> abstract_state \<Rightarrow> node \<Rightarrow> node_memory_state \<Rightarrow> bool" where
  "known_tip initial_configuration abstract_state node node_memory_state \<longleftrightarrow>
    (term_of_tip_of (abstract_model.current_published_history abstract_state node) < current_term node_memory_state
     \<and> abstract_model.current_published_history abstract_state node = publications_accepted abstract_state node
     \<and> last_published_version node_memory_state = position_version (last_accepted_position node_memory_state))
    \<or> (abstract_model.current_published_history abstract_state node \<in> publications_sent abstract_state
       \<and> position_of_tip_of (abstract_model.current_published_history abstract_state node) = last_published_position node_memory_state
       \<and> owner_of_tip_of (abstract_model.current_published_history abstract_state node) = node
       \<and> last_published_configuration node_memory_state = config_of_tip_of initial_configuration (abstract_model.current_published_history abstract_state node)
       \<and> quorum (previous_config_of_tip_of initial_configuration (abstract_model.current_published_history abstract_state node)) (join_votes node_memory_state)
       \<and> quorum (config_of_tip_of initial_configuration (abstract_model.current_published_history abstract_state node)) (join_votes node_memory_state)
       \<and> (last_published_version node_memory_state = position_version (last_accepted_position node_memory_state) \<longrightarrow>
           abstract_model.current_published_history abstract_state node = publications_accepted abstract_state node))"

text \<open>
  The correspondence for one master-eligible node, between the abstract state and the node's in-memory state,
  which its persisted state equals (\<open>persisted_state_of\<close>): what the node has on disk, together with its transient state. The
  abstract model describes the state on disk, since that is what the node votes from after a
  restart. The term is that of the abstract node. The last accepted position and configuration
  are those of the tip of its durable history, and an empty last accepted configuration means that
  there is no history. The last committed configuration is that of the abstract node, with the
  empty configuration standing for the initial one. The persisted configurations can instead both
  be the stale marker, in which case the abstract committed configuration is unconstrained: such a
  node cannot win an election, because the marker's node never votes (\<open>quorum_stale\<close>).

  For a master-eligible node that has started a join since its last restart, the term is positive and
  \<open>election_won\<close> holds exactly when the abstract node is an active leader. The abstract model does
  not record restarts, so after a restart \<open>election_won\<close> may be false for an active leader, and then
  the node cannot win again in its term. Whenever \<open>election_won\<close> holds, the node has started a join, its
  last committed configuration is effective for its current published history, and its election was won
  by a quorum of its join votes. A master-eligible node's join votes were cast for it in this term, with
  positions no later than its last accepted position. A node that has won an election is
  master-eligible, and a node that is not has no votes.\<close>

text \<open>
  The correspondence has two parts. \<open>memory_persisted_state_link\<close> relates the node's state on disk to the
  abstract node, and depends only on the persisted fields of the node. \<open>transient_link\<close> relates the
  transient state of the node.
\<close>

definition memory_persisted_state_link :: "config \<Rightarrow> abstract_state \<Rightarrow> node \<Rightarrow> node_memory_state \<Rightarrow> bool" where
  "memory_persisted_state_link initial_configuration abstract_state node node_memory_state \<longleftrightarrow>
    current_term node_memory_state = current_term_of abstract_state node
    \<and> last_accepted_position node_memory_state = position_of_tip_of (publications_accepted abstract_state node)
    \<and> (if last_accepted_configuration node_memory_state = {}
       then publications_accepted abstract_state node = []
            \<and> last_committed_configuration node_memory_state = {}
       else last_accepted_configuration node_memory_state = config_of_tip_of initial_configuration (publications_accepted abstract_state node)
            \<or> last_accepted_configuration node_memory_state = stale_config
              \<and> last_committed_configuration node_memory_state = stale_config)
    \<and> (last_committed_configuration node_memory_state = stale_config
       \<or> last_committed_configuration_of abstract_state node =
           (if last_committed_configuration node_memory_state = {} then initial_configuration
            else last_committed_configuration node_memory_state))"

definition transient_link :: "config \<Rightarrow> abstract_state \<Rightarrow> node \<Rightarrow> node_memory_state \<Rightarrow> bool" where
  "transient_link initial_configuration abstract_state node node_memory_state \<longleftrightarrow>
    (node_role node_memory_state = Master_Eligible \<longrightarrow>
      (started_join_since_last_reboot node_memory_state \<longrightarrow> 0 < current_term_of abstract_state node
                                                          \<and> election_won node_memory_state = abstract_model.active_leader abstract_state node)
      \<and> (election_won node_memory_state \<longrightarrow> started_join_since_last_reboot node_memory_state
                                          \<and> abstract_model.effective_config
                                                initial_configuration
                                                (publications_committed abstract_state)
                                                (abstract_model.current_published_history abstract_state node)
                                                (last_committed_configuration_of abstract_state node)))
    \<and> abstract_model.fresh_votes
          abstract_state
          node
          (current_term_of abstract_state node)
          (publications_accepted abstract_state node)
          (join_votes node_memory_state)
    \<and> (election_won node_memory_state \<longrightarrow>
        java_is_election_quorum node_memory_state (join_votes node_memory_state)
        \<and> known_tip initial_configuration abstract_state node node_memory_state)
    \<and> (election_won node_memory_state \<longrightarrow> node_role node_memory_state = Master_Eligible)
    \<and> (node_role node_memory_state = Master_Eligible
       \<or> join_votes node_memory_state = {} \<and> publish_votes node_memory_state = {})"

definition node_link :: "config \<Rightarrow> abstract_state \<Rightarrow> node \<Rightarrow> node_memory_state \<Rightarrow> bool" where
  "node_link initial_configuration abstract_state node node_memory_state \<longleftrightarrow>
    memory_persisted_state_link initial_configuration abstract_state node node_memory_state
    \<and> transient_link initial_configuration abstract_state node node_memory_state"

lemmas node_link_defs = node_link_def memory_persisted_state_link_def transient_link_def

lemma node_linkD:
  assumes "node_link initial_configuration abstract_state node node_memory_state"
  shows "current_term node_memory_state = current_term_of abstract_state node"
    "node_role node_memory_state = Master_Eligible \<Longrightarrow> started_join_since_last_reboot node_memory_state \<Longrightarrow>
      0 < current_term_of abstract_state node"
    "node_role node_memory_state = Master_Eligible \<Longrightarrow> election_won node_memory_state \<Longrightarrow>
      abstract_model.active_leader abstract_state node"
    "last_accepted_position node_memory_state =
      position_of_tip_of (publications_accepted abstract_state node)"
    "last_accepted_configuration node_memory_state = {} \<Longrightarrow> publications_accepted abstract_state node = []
                                                          \<and> last_committed_configuration node_memory_state = {}"
    "last_accepted_configuration node_memory_state \<noteq> {} \<Longrightarrow>
      last_accepted_configuration node_memory_state \<noteq> stale_config \<Longrightarrow>
      last_accepted_configuration node_memory_state =
        config_of_tip_of initial_configuration (publications_accepted abstract_state node)"
    "last_committed_configuration node_memory_state \<noteq> stale_config \<Longrightarrow>
      last_committed_configuration_of abstract_state node =
        (if last_committed_configuration node_memory_state = {} then initial_configuration
         else last_committed_configuration node_memory_state)"
    "abstract_model.fresh_votes
         abstract_state
         node
         (current_term_of abstract_state node)
         (publications_accepted abstract_state node)
         (join_votes node_memory_state)"
    "election_won node_memory_state \<Longrightarrow>
      java_is_election_quorum node_memory_state (join_votes node_memory_state)"
    "election_won node_memory_state \<Longrightarrow>
      known_tip initial_configuration abstract_state node node_memory_state"
    "election_won node_memory_state \<Longrightarrow> node_role node_memory_state = Master_Eligible"
    "node_role node_memory_state \<noteq> Master_Eligible \<Longrightarrow> join_votes node_memory_state = {}"
    "node_role node_memory_state \<noteq> Master_Eligible \<Longrightarrow> publish_votes node_memory_state = {}"
    "node_role node_memory_state = Master_Eligible \<Longrightarrow> election_won node_memory_state \<Longrightarrow>
      abstract_model.effective_config
          initial_configuration
          (publications_committed abstract_state)
          (abstract_model.current_published_history abstract_state node)
          (last_committed_configuration_of abstract_state node)"
    "node_role node_memory_state = Master_Eligible \<Longrightarrow> started_join_since_last_reboot node_memory_state \<Longrightarrow>
      election_won node_memory_state = abstract_model.active_leader abstract_state node"
    "node_role node_memory_state = Master_Eligible \<Longrightarrow> election_won node_memory_state \<Longrightarrow>
      started_join_since_last_reboot node_memory_state"
  using assms unfolding node_link_defs by (auto split: if_splits)

lemma node_link_won_configurations:
  assumes "node_link initial_configuration abstract_state node node_memory_state"
    "election_won node_memory_state"
  shows "last_accepted_configuration node_memory_state \<noteq> stale_config"
    "last_committed_configuration node_memory_state \<noteq> stale_config"
proof -
  have "quorum (last_committed_configuration node_memory_state) (join_votes node_memory_state)"
    "quorum (last_accepted_configuration node_memory_state) (join_votes node_memory_state)"
    using node_linkD(9)[OF assms(1) assms(2)] unfolding java_is_election_quorum_def has_quorum_eq by simp_all
  hence "last_committed_configuration node_memory_state \<noteq> stale_config
         \<and> last_accepted_configuration node_memory_state \<noteq> stale_config"
    using quorum_not_stale by blast
  then show "last_accepted_configuration node_memory_state \<noteq> stale_config"
    "last_committed_configuration node_memory_state \<noteq> stale_config"
    by simp_all
qed

text \<open>
  The publish votes of a master-eligible node are not part of the link to the abstract state. They
  are related to the messages by \<open>linked\<close>.
\<close>

lemma node_link_publish_votes[simp]:
  "node_role node_memory_state = Master_Eligible \<Longrightarrow>
    node_link initial_configuration abstract_state node (node_memory_state\<lparr>publish_votes := votes\<rparr>)
    \<longleftrightarrow> node_link initial_configuration abstract_state node node_memory_state"
  by (simp add: node_link_defs known_tip_def java_is_election_quorum_def has_quorum_eq)

text \<open>A published history has a positive term: no publication is made at term zero.\<close>

lemma publication_positive:
  assumes "single_state.empty_history_unpublished abstract_state"
    "single_state.published_terms_positive abstract_state"
    "publication_history \<in> publications_sent abstract_state"
  shows "0 < term_of_tip_of publication_history"
  using single_state.empty_history_unpublished[OF assms(1)] single_state.published_terms_positive[OF assms(2)] assms(3)
  by (cases publication_history) (auto simp: abstract_model.edge_term_positive_def)

lemma linked_position_equal:
  assumes "node_link initial_configuration abstract_state node node_memory_state"
    "election_won node_memory_state"
    "last_published_version node_memory_state = position_version (last_accepted_position node_memory_state)"
  shows "abstract_model.current_published_history abstract_state node = publications_accepted abstract_state node"
proof -
  show ?thesis using node_linkD(10)[OF assms(1,2)] assms(3) unfolding known_tip_def by auto
qed

lemma linked_boot_versions:
  assumes "node_link initial_configuration abstract_state node node_memory_state"
    "position_version (last_accepted_position node_memory_state) < version"
  shows "position_version (position_of_tip_of (publications_accepted abstract_state node)) < version"
proof -
  show ?thesis using node_linkD(4)[OF assms(1)] assms(2) by simp
qed

text \<open>
  The correspondence for messages. A \<open>Join_Msg\<close> was sent, a \<open>Publish_Msg\<close> carries
  a publication that was made, a \<open>Response_Msg\<close> is an acknowledgement of one, and
  a \<open>Commit_Msg\<close> is for a quorum commit. A publish request is determined by its
  position (\<open>wire_unique\<close>).
\<close>

fun wire_link :: "abstract_state \<Rightarrow> message \<Rightarrow> bool" where
  "wire_link abstract_state (Join_Msg voter voter_role candidate join_term voter_position) =
    (voter_role = Master_Eligible \<longrightarrow>
      (voter, candidate, join_term, voter_position) \<in> joins_sent abstract_state)"
| "wire_link abstract_state (Publish_Msg sender destination request new_value) =
    (publication_config request \<noteq> {}
     \<and> publication_previous_config request \<noteq> {}
     \<and> (\<exists>parent. request # parent \<in> publications_sent abstract_state))"
| "wire_link abstract_state (Response_Msg voter voter_role leader position) =
    (voter_role = Master_Eligible \<longrightarrow>
      (\<exists>publication_history\<in>publications_sent abstract_state. (voter, publication_history) \<in> publish_responses_sent abstract_state
                                                              \<and> owner_of_tip_of publication_history = address_node leader
                                                              \<and> position_of_tip_of publication_history = position))"
| "wire_link abstract_state (Commit_Msg leader destination position) =
    (\<exists>publication_history\<in>publications_committed abstract_state. owner_of_tip_of publication_history = leader
                                                                 \<and> position_of_tip_of publication_history = position)"

text \<open>
  Two publish requests in the messages with the same position are the same request, with the same
  value.
\<close>

definition wire_unique :: "message set \<Rightarrow> bool" where
  "wire_unique msgs \<longleftrightarrow>
    (\<forall>destination sender destination' sender'
                      request
                      request'
                      new_value
                      new_value'.
                      Publish_Msg sender destination request new_value \<in> msgs \<longrightarrow> Publish_Msg
                                                                                    sender'
                                                                                    destination'
                                                                                    request'
                                                                                    new_value' \<in> msgs \<longrightarrow>
      publication_position request = publication_position request' \<longrightarrow> request = request'
                                                                     \<and> new_value = new_value')"

text \<open>
  \<^bold>\<open>Copies stay legitimate as the persisted state advances.\<close> A copy on a path is either strictly earlier than
  the persisted state in the order of copies, or ahead of it in a way that a write of the node could have left
  (\<open>ahead_any\<close>). When the node persists a persisted state that is a legitimate step from the old one (\<open>persisted_state_step\<close>), every
  copy that was legitimate for the old on-disk state is still legitimate for the new one. The order does not include the term,
  so a step that only raises the term keeps the rank of the persisted state.
\<close>

lemma on_disk_state_order_stale_greater:
  assumes "on_disk_position first \<le> on_disk_position second"
    "on_disk_accepted_configuration second = stale_config" "on_disk_committed_configuration second = stale_config"
    "on_disk_accepted_configuration first \<noteq> stale_config"
  shows "on_disk_state_order first < on_disk_state_order second"
proof (cases "on_disk_position first < on_disk_position second")
  case True
  then show ?thesis by (rule on_disk_state_order_less)
next
  case False
  with assms(1) have "on_disk_position first = on_disk_position second" by simp
  then show ?thesis using assms(2,3,4) unfolding on_disk_state_order_def by (auto simp: less_le)
qed

text \<open>
  A persisted state that is ahead of a persisted state (\<open>ahead_ok\<close>), whose position is no later than its term, is not behind it in term
  or in position, and its position is no later than its term. This is what a coordinating-only node
  that reads such an on-disk state at startup relies on (\<open>persisted_state_link\<close>).
\<close>

lemma ahead_ok_bounds:
  assumes "ahead_ok initial_configuration messages persisted_state on_disk_state"
    "position_term (on_disk_position persisted_state) \<le> on_disk_term persisted_state"
  shows "on_disk_term persisted_state \<le> on_disk_term on_disk_state"
    "on_disk_position persisted_state \<le> on_disk_position on_disk_state"
    "position_term (on_disk_position on_disk_state) \<le> on_disk_term persisted_state"
proof -
  from assms(1) obtain base later where hb: "ahead_base
                                                 initial_configuration
                                                 messages
                                                 persisted_state
                                                 base"
    and le: "on_disk_term persisted_state \<le> later" and persisted_state_eq: "on_disk_state = base\<lparr>on_disk_term := later\<rparr>"
    unfolding ahead_ok_def by blast
  show "on_disk_term persisted_state \<le> on_disk_term on_disk_state" using le persisted_state_eq by simp
  have "on_disk_position persisted_state \<le> on_disk_position base
        \<and> position_term (on_disk_position base) \<le> on_disk_term persisted_state"
    using hb
  proof (cases rule: ahead_base_cases)
    case same
    then show ?thesis using assms(2) by simp
  next
    case (publish sender destination request payload)
    then show ?thesis using publish(2,3,4) by (simp add: less_imp_le)
  next
    case (commit leader destination commit_position)
    then show ?thesis using assms(2) by simp
  next
    case bootstrap
    then show ?thesis using assms(2) by simp
  next
    case (stale_write other_position other_value)
    then show ?thesis by simp
  qed
  then show "on_disk_position persisted_state \<le> on_disk_position on_disk_state"
    "position_term (on_disk_position on_disk_state) \<le> on_disk_term persisted_state"
    using le persisted_state_eq by (simp_all add: order_trans)
qed

lemma ahead_any_same:
  assumes "copy = persisted_state\<lparr>on_disk_term := later\<rparr>"
  shows "ahead_any initial_configuration messages persisted_state copy"
proof -
  have "ahead_base initial_configuration messages persisted_state persisted_state" unfolding ahead_base_def by simp
  then show ?thesis using assms unfolding ahead_any_def by blast
qed

lemma ahead_any_stale_write:
  assumes "position_term other_position \<le> on_disk_term persisted_state"
    "on_disk_position persisted_state \<le> other_position"
    "claim_pair messages other_position other_value"
  assumes "copy = persisted_state\<lparr>
    on_disk_term                    := later,
    on_disk_position                := other_position,
    on_disk_value                   := other_value,
    on_disk_accepted_configuration  := stale_config,
    on_disk_committed_configuration := stale_config
  \<rparr>"
  shows "ahead_any initial_configuration messages persisted_state copy"
proof -
  have "ahead_base
            initial_configuration
            messages
            persisted_state
            (persisted_state\<lparr>
              on_disk_position                := other_position,
              on_disk_value                   := other_value,
              on_disk_accepted_configuration  := stale_config,
              on_disk_committed_configuration := stale_config
            \<rparr>)"
    unfolding ahead_base_def using assms(1,2,3)
    by (intro disjI2 exI[of _ other_position] exI[of _ other_value]) auto
  moreover have "copy = persisted_state\<lparr>
    on_disk_position                := other_position,
    on_disk_value                   := other_value,
    on_disk_accepted_configuration  := stale_config,
    on_disk_committed_configuration := stale_config
  \<rparr>\<lparr>on_disk_term := later\<rparr>"
    using assms(4) by simp
  ultimately show ?thesis unfolding ahead_any_def by blast
qed

lemma ahead_base_term_up:
  assumes "ahead_base initial_configuration messages persisted_state base"
  assumes "on_disk_term persisted_state \<le> new_term"
  shows "ahead_base
             initial_configuration
             messages
             (persisted_state\<lparr>on_disk_term := new_term\<rparr>)
             (base\<lparr>on_disk_term := new_term\<rparr>)"
  using assms(1)
proof (cases rule: ahead_base_cases)
  case same
  then show ?thesis unfolding ahead_base_def by simp
next
  case (publish sender destination request payload)
  show ?thesis unfolding ahead_base_def
    by (rule disjI2, rule disjI1, rule exI[of _ sender], rule exI[of _ destination], rule exI[of _ request],
        rule exI[of _ payload]) (use publish assms(2) in auto)
next
  case (commit leader destination commit_position)
  show ?thesis unfolding ahead_base_def
    by (rule disjI2, rule disjI2, rule disjI1, rule exI[of _ leader], rule exI[of _ destination],
        rule exI[of _ commit_position]) (use commit assms(2) in auto)
next
  case bootstrap
  show ?thesis unfolding ahead_base_def
    by (rule disjI2, rule disjI2, rule disjI2, rule disjI1) (use bootstrap assms(2) in auto)
next
  case (stale_write other_position other_value)
  show ?thesis unfolding ahead_base_def
    by (rule disjI2, rule disjI2, rule disjI2, rule disjI2)
       (use stale_write assms(2) in \<open>auto intro!: exI[where x = other_position] exI[where x = other_value]\<close>)
qed

lemma ahead_any_term_up:
  assumes "ahead_any initial_configuration messages persisted_state copy"
  assumes "on_disk_term persisted_state \<le> new_term"
  shows "ahead_any initial_configuration messages (persisted_state\<lparr>on_disk_term := new_term\<rparr>) copy"
proof -
  from assms(1) obtain base other where hb: "ahead_base
                                                 initial_configuration
                                                 messages
                                                 persisted_state
                                                 base"
    and copy_eq: "copy = base\<lparr>on_disk_term := other\<rparr>"
    unfolding ahead_any_def by blast
  have "ahead_base
            initial_configuration
            messages
            (persisted_state\<lparr>on_disk_term := new_term\<rparr>)
            (base\<lparr>on_disk_term := new_term\<rparr>)"
    by (rule ahead_base_term_up[OF hb assms(2)])
  moreover have "copy = base\<lparr>on_disk_term := new_term\<rparr>\<lparr>on_disk_term := other\<rparr>" using copy_eq by simp
  ultimately show ?thesis unfolding ahead_any_def by blast
qed

lemma ahead_any_publish:
  assumes "Publish_Msg sender destination request payload \<in> messages"
  assumes "position_term (publication_position request) \<le> on_disk_term persisted_state"
  assumes "on_disk_position persisted_state < publication_position request"
  assumes "0 < position_term (publication_position request)" "publication_config request \<noteq> stale_config"
  assumes "copy = \<lparr>
    on_disk_term                    = other,
    on_disk_position                = publication_position request,
    on_disk_value                   = payload,
    on_disk_accepted_configuration  = publication_config request,
    on_disk_committed_configuration = publication_previous_config request
  \<rparr>"
  shows "ahead_any initial_configuration messages persisted_state copy"
proof -
  let ?base = "copy\<lparr>on_disk_term := on_disk_term persisted_state\<rparr>"
  have "ahead_base initial_configuration messages persisted_state ?base"
    unfolding ahead_base_def
    by (rule disjI2, rule disjI1, rule exI[of _ sender], rule exI[of _ destination], rule exI[of _ request],
        rule exI[of _ payload]) (use assms in auto)
  moreover have "copy = ?base\<lparr>on_disk_term := other\<rparr>" using assms(6) by simp
  ultimately show ?thesis unfolding ahead_any_def by blast
qed

text \<open>
  A step that only the node can take: a stale write of a worker, or the replacement of the persisted state of a coordinating-only
  node. The new persisted state has the stale configurations, and its position is not behind the old one and its term is not
  either. Every copy that was legitimate for the old on-disk state is legitimate for the new one.
\<close>

lemma ahead_trans_stale_step:
  assumes held: "claim_pair
                     messages
                     (on_disk_position persisted_state)
                     (on_disk_value persisted_state)"
  assumes wf: "on_disk_state_wf persisted_state"
  assumes next_stale: "on_disk_accepted_configuration next_persisted_state = stale_config"
    "on_disk_committed_configuration next_persisted_state = stale_config"
  assumes position_le: "on_disk_position persisted_state \<le> on_disk_position next_persisted_state"
  assumes term_le: "on_disk_term persisted_state \<le> on_disk_term next_persisted_state"
  assumes nonstale_boot: "initial_configuration \<noteq> stale_config"
  assumes copy: "on_disk_state_order copy < on_disk_state_order persisted_state
                 \<or> ahead_any initial_configuration messages persisted_state copy"
  shows "on_disk_state_order copy < on_disk_state_order next_persisted_state
         \<or> ahead_any initial_configuration messages next_persisted_state copy"
proof -
  have rank_le: "on_disk_state_order persisted_state \<le> on_disk_state_order next_persisted_state"
    by (rule on_disk_state_order_le_stale[OF position_le next_stale])
  have persisted_state_term: "position_term (on_disk_position persisted_state) \<le> on_disk_term persisted_state" using wf unfolding on_disk_state_wf_def by simp
  show ?thesis
  proof (cases "on_disk_state_order copy < on_disk_state_order persisted_state")
    case True
    then show ?thesis using rank_le by (auto intro: less_le_trans)
  next
    case False
    with copy obtain base2 other where hb2: "ahead_base
                                                 initial_configuration
                                                 messages
                                                 persisted_state
                                                 base2"
      and copy_eq: "copy = base2\<lparr>on_disk_term := other\<rparr>"
      unfolding ahead_any_def by blast
    from hb2 show ?thesis
    proof (cases rule: ahead_base_cases)
      case same
      show ?thesis
      proof (cases "on_disk_state_order persisted_state < on_disk_state_order next_persisted_state")
        case True
        then show ?thesis using same copy_eq by simp
      next
        case not_less: False
        with rank_le have rank_eq: "on_disk_state_order persisted_state = on_disk_state_order next_persisted_state" by simp
        from rank_eq have persisted_state_stale: "on_disk_accepted_configuration persisted_state = stale_config"
          "on_disk_committed_configuration persisted_state = stale_config"
          and norm_eq: "on_disk_position persisted_state = on_disk_position next_persisted_state"
          using next_stale unfolding on_disk_state_order_def by auto
        have "copy = next_persisted_state\<lparr>
          on_disk_term                    := other,
          on_disk_position                := on_disk_position persisted_state,
          on_disk_value                   := on_disk_value persisted_state,
          on_disk_accepted_configuration  := stale_config,
          on_disk_committed_configuration := stale_config
        \<rparr>"
          using same copy_eq persisted_state_stale by (cases persisted_state; cases next_persisted_state) simp
        then show ?thesis
          by (intro disjI2 ahead_any_stale_write[OF _ _ held])
             (use persisted_state_term term_le norm_eq in simp_all)
      qed
    next
      case (publish sender2 destination2 request2 payload2)
      have copy_publish: "copy = \<lparr>
        on_disk_term                    = other,
        on_disk_position                = publication_position request2,
        on_disk_value                   = payload2,
        on_disk_accepted_configuration  = publication_config request2,
        on_disk_committed_configuration = publication_previous_config request2
      \<rparr>"
        using copy_eq publish(4) by simp
      show ?thesis
      proof (cases "on_disk_position next_persisted_state < publication_position request2")
        case True
        have term_bound: "position_term (publication_position request2) \<le> on_disk_term next_persisted_state"
          using publish(2) term_le by simp
        show ?thesis
          by (intro disjI2 ahead_any_publish[OF publish(1) term_bound True publish(5,6) copy_publish])
      next
        case False
        have "on_disk_position copy \<le> on_disk_position next_persisted_state"
          using False copy_publish by simp
        then have "on_disk_state_order copy < on_disk_state_order next_persisted_state"
          by (rule on_disk_state_order_stale_greater[OF _ next_stale]) (use copy_publish publish(6) in simp)
        then show ?thesis by simp
      qed
    next
      case (commit leader2 destination2 commit_position2)
      have "on_disk_position copy \<le> on_disk_position next_persisted_state"
        using copy_eq commit(6) position_le by simp
      then have "on_disk_state_order copy < on_disk_state_order next_persisted_state"
        by (rule on_disk_state_order_stale_greater[OF _ next_stale]) (use copy_eq commit(5,6) in simp)
      then show ?thesis by simp
    next
      case bootstrap
      have "on_disk_position copy \<le> on_disk_position next_persisted_state"
        using copy_eq bootstrap(3) position_le by simp
      then have "on_disk_state_order copy < on_disk_state_order next_persisted_state"
        by (rule on_disk_state_order_stale_greater[OF _ next_stale]) (use copy_eq bootstrap(3) nonstale_boot in simp)
      then show ?thesis by simp
    next
      case (stale_write other_position2 other_value2)
      show ?thesis
      proof (cases "other_position2 < on_disk_position next_persisted_state")
        case True
        then have "on_disk_state_order copy < on_disk_state_order next_persisted_state"
          using copy_eq stale_write(4) by (intro on_disk_state_order_less) simp
        then show ?thesis by simp
      next
        case False
        then have "on_disk_position next_persisted_state \<le> other_position2" by simp
        moreover have "position_term other_position2 \<le> on_disk_term next_persisted_state" using stale_write(1) term_le by simp
        moreover have "copy = next_persisted_state\<lparr>
          on_disk_term                    := other,
          on_disk_position                := other_position2,
          on_disk_value                   := other_value2,
          on_disk_accepted_configuration  := stale_config,
          on_disk_committed_configuration := stale_config
        \<rparr>"
          using stale_write(4) copy_eq next_stale by (cases next_persisted_state) simp
        ultimately show ?thesis
          by (intro disjI2 ahead_any_stale_write[OF _ _ stale_write(3)]) simp_all
      qed
    qed
  qed
qed

lemma ahead_trans_publish:
  assumes unique: "wire_unique messages"
  assumes publish: "Publish_Msg sender destination request payload \<in> messages"
    "position_term (publication_position request) \<le> on_disk_term persisted_state"
    "on_disk_position persisted_state < publication_position request"
    "0 < position_term (publication_position request)" "publication_config request \<noteq> stale_config"
  assumes next_eq: "next_persisted_state = \<lparr>
    on_disk_term                    = later,
    on_disk_position                = publication_position request,
    on_disk_value                   = payload,
    on_disk_accepted_configuration  = publication_config request,
    on_disk_committed_configuration = publication_previous_config request
  \<rparr>"
  assumes persisted_state_le: "on_disk_term persisted_state \<le> later"
  assumes hb2: "ahead_base initial_configuration messages persisted_state base2"
  assumes copy_eq: "copy = base2\<lparr>on_disk_term := other\<rparr>"
  shows "on_disk_state_order copy < on_disk_state_order next_persisted_state
         \<or> ahead_any initial_configuration messages next_persisted_state copy"
proof -
  have below: "on_disk_position persisted_state < on_disk_position next_persisted_state"
    using publish(3) next_eq by simp
  from hb2 show ?thesis
  proof (cases rule: ahead_base_cases)
    case same
    have "on_disk_position copy < on_disk_position next_persisted_state" using same copy_eq below by simp
    then show ?thesis by (intro disjI1 on_disk_state_order_less)
  next
    case (publish sender2 destination2 request2 payload2)
    note pub2 = publish
    show ?thesis
    proof (cases "publication_position request2 < publication_position request")
      case True
      have "on_disk_position copy < on_disk_position next_persisted_state"
        using True pub2(4) copy_eq next_eq by simp
      then show ?thesis by (intro disjI1 on_disk_state_order_less)
    next
      case not_less: False
      show ?thesis
      proof (cases "publication_position request2 = publication_position request")
        case True
        from unique assms(2) pub2(1) True have "request2 = request \<and> payload2 = payload"
          unfolding wire_unique_def by blast
        then have "copy = next_persisted_state\<lparr>on_disk_term := other\<rparr>" using copy_eq pub2(4) next_eq by simp
        then show ?thesis by (intro disjI2 ahead_any_same)
      next
        case False
        with not_less have gt: "publication_position request < publication_position request2" by simp
        have copy_publish: "copy = \<lparr>
          on_disk_term                    = other,
          on_disk_position                = publication_position request2,
          on_disk_value                   = payload2,
          on_disk_accepted_configuration  = publication_config request2,
          on_disk_committed_configuration = publication_previous_config request2
        \<rparr>"
          using copy_eq pub2(4) by simp
        have "position_term (publication_position request2) \<le> on_disk_term next_persisted_state"
          using pub2(2) persisted_state_le next_eq by simp
        moreover have "on_disk_position next_persisted_state < publication_position request2" using next_eq gt by simp
        ultimately show ?thesis
          by (intro disjI2 ahead_any_publish[OF pub2(1) _ _ pub2(5,6) copy_publish])
      qed
    qed
  next
    case (commit leader2 destination2 commit_position2)
    have "on_disk_position copy < on_disk_position next_persisted_state"
      using commit(6) copy_eq below by simp
    then show ?thesis by (intro disjI1 on_disk_state_order_less)
  next
    case bootstrap
    have "on_disk_position copy < on_disk_position next_persisted_state"
      using bootstrap(3) copy_eq below by simp
    then show ?thesis by (intro disjI1 on_disk_state_order_less)
  next
    case (stale_write other_position2 other_value2)
    show ?thesis
    proof (cases "other_position2 < on_disk_position next_persisted_state")
      case True
      then have "on_disk_state_order copy < on_disk_state_order next_persisted_state"
        using copy_eq stale_write(4) by (intro on_disk_state_order_less) simp
      then show ?thesis by simp
    next
      case False
      then have "on_disk_position next_persisted_state \<le> other_position2" by simp
      moreover have "position_term other_position2 \<le> on_disk_term next_persisted_state"
        using stale_write(1) persisted_state_le next_eq by simp
      moreover have "copy = next_persisted_state\<lparr>
        on_disk_term                    := other,
        on_disk_position                := other_position2,
        on_disk_value                   := other_value2,
        on_disk_accepted_configuration  := stale_config,
        on_disk_committed_configuration := stale_config
      \<rparr>"
        using stale_write(4) copy_eq next_eq by simp
      ultimately show ?thesis
        by (intro disjI2 ahead_any_stale_write[OF _ _ stale_write(3)]) simp_all
    qed
  qed
qed

lemma ahead_trans_commit:
  assumes commit: "on_disk_accepted_configuration persisted_state \<noteq> {}"
  assumes commit_stale: "on_disk_accepted_configuration persisted_state \<noteq> stale_config"
  assumes next_eq: "next_persisted_state = persisted_state\<lparr>
    on_disk_term                    := later,
    on_disk_committed_configuration := on_disk_accepted_configuration persisted_state
  \<rparr>"
  assumes persisted_state_le: "on_disk_term persisted_state \<le> later"
  assumes hb2: "ahead_base initial_configuration messages persisted_state base2"
  assumes copy_eq: "copy = base2\<lparr>on_disk_term := other\<rparr>"
  shows "on_disk_state_order copy < on_disk_state_order next_persisted_state
         \<or> ahead_any initial_configuration messages next_persisted_state copy"
  using hb2
proof (cases rule: ahead_base_cases)
  case same
  show ?thesis
  proof (cases "on_disk_committed_configuration persisted_state = on_disk_accepted_configuration persisted_state")
    case True
    then have "copy = next_persisted_state\<lparr>on_disk_term := other\<rparr>" using same copy_eq next_eq by simp
    then show ?thesis by (intro disjI2 ahead_any_same)
  next
    case False
    then have "on_disk_state_order copy < on_disk_state_order next_persisted_state"
      using same copy_eq next_eq unfolding on_disk_state_order_def by simp
    then show ?thesis by simp
  qed
next
  case (publish sender2 destination2 request2 payload2)
  have copy_publish: "copy = \<lparr>
    on_disk_term                    = other,
    on_disk_position                = publication_position request2,
    on_disk_value                   = payload2,
    on_disk_accepted_configuration  = publication_config request2,
    on_disk_committed_configuration = publication_previous_config request2
  \<rparr>"
    using copy_eq publish(4) by simp
  have "position_term (publication_position request2) \<le> on_disk_term next_persisted_state"
    using publish(2) persisted_state_le next_eq by simp
  moreover have "on_disk_position next_persisted_state < publication_position request2" using next_eq publish(3) by simp
  ultimately show ?thesis
    by (intro disjI2 ahead_any_publish[OF publish(1) _ _ publish(5,6) copy_publish])
next
  case (commit leader2 destination2 commit_position2)
  then have "copy = next_persisted_state\<lparr>on_disk_term := other\<rparr>" using copy_eq next_eq by simp
  then show ?thesis by (intro disjI2 ahead_any_same)
next
  case bootstrap
  then show ?thesis using commit by simp
next
  case (stale_write other_position2 other_value2)
  have "position_term other_position2 \<le> on_disk_term next_persisted_state" using stale_write(1) persisted_state_le next_eq by simp
  moreover have "on_disk_position next_persisted_state \<le> other_position2"
    using stale_write(2) next_eq by simp
  moreover have "copy = next_persisted_state\<lparr>
    on_disk_term                    := other,
    on_disk_position                := other_position2,
    on_disk_value                   := other_value2,
    on_disk_accepted_configuration  := stale_config,
    on_disk_committed_configuration := stale_config
  \<rparr>"
    using stale_write(4) copy_eq next_eq by simp
  ultimately show ?thesis by (intro disjI2 ahead_any_stale_write[OF _ _ stale_write(3)]) simp_all
qed

lemma ahead_trans_bootstrap:
  assumes nonempty: "initial_configuration \<noteq> {}"
  assumes boot: "on_disk_accepted_configuration persisted_state = {}"
  assumes next_eq: "next_persisted_state = persisted_state\<lparr>
    on_disk_term                    := later,
    on_disk_value                   := initial_value,
    on_disk_accepted_configuration  := initial_configuration,
    on_disk_committed_configuration := initial_configuration
  \<rparr>"
  assumes persisted_state_le: "on_disk_term persisted_state \<le> later"
  assumes hb2: "ahead_base initial_configuration messages persisted_state base2"
  assumes copy_eq: "copy = base2\<lparr>on_disk_term := other\<rparr>"
  shows "on_disk_state_order copy < on_disk_state_order next_persisted_state
         \<or> ahead_any initial_configuration messages next_persisted_state copy"
  using hb2
proof (cases rule: ahead_base_cases)
  case same
  have "on_disk_state_order copy < on_disk_state_order next_persisted_state"
    using same copy_eq boot nonempty next_eq unfolding on_disk_state_order_def by simp
  then show ?thesis by simp
next
  case (publish sender2 destination2 request2 payload2)
  have copy_publish: "copy = \<lparr>
    on_disk_term                    = other,
    on_disk_position                = publication_position request2,
    on_disk_value                   = payload2,
    on_disk_accepted_configuration  = publication_config request2,
    on_disk_committed_configuration = publication_previous_config request2
  \<rparr>"
    using copy_eq publish(4) by simp
  have "position_term (publication_position request2) \<le> on_disk_term next_persisted_state"
    using publish(2) persisted_state_le next_eq by simp
  moreover have "on_disk_position next_persisted_state < publication_position request2" using next_eq publish(3) by simp
  ultimately show ?thesis
    by (intro disjI2 ahead_any_publish[OF publish(1) _ _ publish(5,6) copy_publish])
next
  case (commit leader2 destination2 commit_position2)
  then show ?thesis using boot by simp
next
  case bootstrap
  then have "copy = next_persisted_state\<lparr>on_disk_term := other\<rparr>" using copy_eq next_eq by simp
  then show ?thesis by (intro disjI2 ahead_any_same)
next
  case (stale_write other_position2 other_value2)
  have "position_term other_position2 \<le> on_disk_term next_persisted_state" using stale_write(1) persisted_state_le next_eq by simp
  moreover have "on_disk_position next_persisted_state \<le> other_position2"
    using stale_write(2) next_eq by simp
  moreover have "copy = next_persisted_state\<lparr>
    on_disk_term                    := other,
    on_disk_position                := other_position2,
    on_disk_value                   := other_value2,
    on_disk_accepted_configuration  := stale_config,
    on_disk_committed_configuration := stale_config
  \<rparr>"
    using stale_write(4) copy_eq next_eq by simp
  ultimately show ?thesis by (intro disjI2 ahead_any_stale_write[OF _ _ stale_write(3)]) simp_all
qed

text \<open>
  The steps that the persisted state of a node can take: a legitimate step of a write (\<open>ahead_ok\<close>), or a stale step
  (\<open>stale_step\<close>).
\<close>

lemma ahead_trans:
  assumes unique: "wire_unique messages"
  assumes nonempty: "initial_configuration \<noteq> {}"
  assumes nonstale_boot: "initial_configuration \<noteq> stale_config"
  assumes held: "claim_pair
                     messages
                     (on_disk_position persisted_state)
                     (on_disk_value persisted_state)"
  assumes wf: "on_disk_state_wf persisted_state"
  assumes step: "persisted_state_step
                     initial_configuration
                     messages
                     persisted_state
                     next_persisted_state"
  assumes copy: "on_disk_state_order copy < on_disk_state_order persisted_state
                 \<or> ahead_any initial_configuration messages persisted_state copy"
  shows "on_disk_state_order copy < on_disk_state_order next_persisted_state
         \<or> ahead_any initial_configuration messages next_persisted_state copy"
proof (cases "stale_step persisted_state next_persisted_state")
  case True
  then have s1: "on_disk_accepted_configuration next_persisted_state = stale_config"
    and s2: "on_disk_committed_configuration next_persisted_state = stale_config"
    and s3: "on_disk_position persisted_state \<le> on_disk_position next_persisted_state"
    and s4: "on_disk_term persisted_state \<le> on_disk_term next_persisted_state"
    unfolding stale_step_def by simp_all
  from ahead_trans_stale_step[OF held wf s1 s2 s3 s4 nonstale_boot copy]
  show ?thesis .
next
  case not_stale: False
  with step have step': "ahead_ok
                             initial_configuration
                             messages
                             persisted_state
                             next_persisted_state" unfolding persisted_state_step_def by blast
  from step' obtain base later where hb: "ahead_base
                                              initial_configuration
                                              messages
                                              persisted_state
                                              base"
    and persisted_state_le: "on_disk_term persisted_state \<le> later" and next_eq: "next_persisted_state = base\<lparr>on_disk_term := later\<rparr>"
    unfolding ahead_ok_def by blast
  have rank_next: "on_disk_state_order next_persisted_state = on_disk_state_order base" using next_eq by simp
  have rank_le: "on_disk_state_order persisted_state \<le> on_disk_state_order base" by (rule ahead_base_rank_le[OF hb])
  show ?thesis
  proof (cases "on_disk_state_order copy < on_disk_state_order persisted_state")
    case True
    then have "on_disk_state_order copy < on_disk_state_order next_persisted_state" using rank_le rank_next by (metis less_le_trans)
    then show ?thesis by simp
  next
    case False
    with copy obtain base2 other where hb2: "ahead_base
                                                 initial_configuration
                                                 messages
                                                 persisted_state
                                                 base2"
      and copy_eq: "copy = base2\<lparr>on_disk_term := other\<rparr>"
      unfolding ahead_any_def by blast
    from hb show ?thesis
    proof (cases rule: ahead_base_cases)
      case same
      with next_eq have next_eq': "next_persisted_state = persisted_state\<lparr>on_disk_term := later\<rparr>" by simp
      have "ahead_any initial_configuration messages persisted_state copy" using False copy by simp
      from ahead_any_term_up[OF this persisted_state_le]
      show ?thesis using next_eq' by simp
    next
      case (publish sender destination request payload)
      have "next_persisted_state = \<lparr>
        on_disk_term                    = later,
        on_disk_position                = publication_position request,
        on_disk_value                   = payload,
        on_disk_accepted_configuration  = publication_config request,
        on_disk_committed_configuration = publication_previous_config request
      \<rparr>"
        using publish(4) next_eq by simp
      from ahead_trans_publish[OF unique publish(1,2,3,5,6) this persisted_state_le hb2 copy_eq]
      show ?thesis .
    next
      case (commit leader destination commit_position)
      have "next_persisted_state = persisted_state\<lparr>
        on_disk_term                    := later,
        on_disk_committed_configuration := on_disk_accepted_configuration persisted_state
      \<rparr>"
        using commit(6) next_eq by simp
      from ahead_trans_commit[OF commit(4,5) this persisted_state_le hb2 copy_eq]
      show ?thesis .
    next
      case bootstrap
      have "next_persisted_state = persisted_state\<lparr>
        on_disk_term                    := later,
        on_disk_value                   := initial_value,
        on_disk_accepted_configuration  := initial_configuration,
        on_disk_committed_configuration := initial_configuration
      \<rparr>"
        using bootstrap(3) next_eq by simp
      from ahead_trans_bootstrap[OF nonempty bootstrap(1) this persisted_state_le hb2 copy_eq]
      show ?thesis .
    next
      case (stale_write other_position other_value)
      have "stale_step persisted_state next_persisted_state"
        unfolding stale_step_def using stale_write next_eq persisted_state_le by simp
      with not_stale show ?thesis by blast
    qed
  qed
qed

text \<open>
  The abstract model describes a node that is master-eligible by its state on disk, which its in-memory
  state is written through to (\<open>node_link\<close>). It describes any other node by the state that the node
  read when it last started, and does not follow what the node does after that: nobody counts the
  votes of a node that is not master-eligible (\<open>VoteCollection.addVote\<close>), so they do not matter while
  the node is not. The Java state does not need to remember that state. The abstract node is it.

  That state matters again when the node restarts, because a node votes from what is on its on-disk state then.
  The restart simulation (\<open>simulate_restart_node\<close>) makes the abstract node catch up with the persisted state, and what
  it needs to know about the persisted state is \<open>persisted_state_catch_up\<close>.

  \<open>persisted_state_configs_ok initial_configuration abstract_state node node_persisted_state\<close>: what a persisted state says about the
  configurations is what the abstract node says, or is the stale marker. These are the conjuncts of
  \<open>memory_persisted_state_link\<close> that concern configurations, in terms of the persisted state.
\<close>

definition persisted_state_configs_ok :: "config \<Rightarrow> abstract_state \<Rightarrow> node \<Rightarrow> on_disk_state \<Rightarrow> bool" where
  "persisted_state_configs_ok initial_configuration abstract_state node node_persisted_state \<longleftrightarrow>
    (if on_disk_accepted_configuration node_persisted_state = {}
     then publications_accepted abstract_state node = []
          \<and> on_disk_committed_configuration node_persisted_state = {}
     else on_disk_accepted_configuration node_persisted_state = config_of_tip_of initial_configuration (publications_accepted abstract_state node)
          \<or> on_disk_accepted_configuration node_persisted_state = stale_config
            \<and> on_disk_committed_configuration node_persisted_state = stale_config)
    \<and> (on_disk_committed_configuration node_persisted_state = stale_config
       \<or> last_committed_configuration_of abstract_state node =
           (if on_disk_committed_configuration node_persisted_state = {} then initial_configuration
            else on_disk_committed_configuration node_persisted_state))"

lemma memory_persisted_state_link_configs_ok:
  "memory_persisted_state_link initial_configuration abstract_state node memory_node \<longleftrightarrow>
    current_term memory_node = current_term_of abstract_state node
    \<and> last_accepted_position memory_node = position_of_tip_of (publications_accepted abstract_state node)
    \<and> persisted_state_configs_ok
          initial_configuration
          abstract_state
          node
          (persisted_state_of memory_node)"
  unfolding memory_persisted_state_link_def persisted_state_configs_ok_def persisted_state_of_def by simp

lemma persisted_state_configs_ok_stale:
  "on_disk_accepted_configuration node_persisted_state = stale_config \<Longrightarrow> on_disk_committed_configuration node_persisted_state = stale_config \<Longrightarrow>
    persisted_state_configs_ok initial_configuration abstract_state node node_persisted_state"
  unfolding persisted_state_configs_ok_def by simp

text \<open>
  What the abstract model needs to know about the in-memory state of a data node, because its worker
  will write that state to disk, in terms of the abstract node of the node: the position that it has
  accepted is that of a publication, is not behind the position of the abstract node, and is no later
  than its current term. Its term is not behind that of the abstract node, and if it has accepted a
  position other than the abstract node's then that position is from a term that is no earlier than
  the abstract node's: the node accepts a publication only in its current term, and its term only grows.
\<close>

definition memory_link :: "abstract_state \<Rightarrow> node \<Rightarrow> node_memory_state \<Rightarrow> bool" where
  "memory_link abstract_state node memory_node \<longleftrightarrow>
    (last_accepted_position memory_node = position_zero
     \<or> (\<exists>publication_history\<in>publications_sent abstract_state. position_of_tip_of publication_history = last_accepted_position memory_node))
    \<and> position_of_tip_of (publications_accepted abstract_state node) \<le> last_accepted_position memory_node
    \<and> position_term (last_accepted_position memory_node) \<le> current_term memory_node
    \<and> current_term_of abstract_state node \<le> current_term memory_node
    \<and> (last_accepted_position memory_node = position_of_tip_of (publications_accepted abstract_state node)
       \<or> current_term_of abstract_state node \<le> position_term (last_accepted_position memory_node))"

text \<open>
  How the persisted state of a node that is not master-eligible may differ from the abstract node of the node:
  \<open>persisted_state_catch_up initial_configuration abstract_state node node_persisted_state\<close>. The restart simulation makes the
  abstract node catch up with \<open>node_persisted_state\<close> using abstract transitions, and the conjuncts are what that needs:
  a join raises a term, and an acceptance needs a publication that was sent, from the current term.

  The worker of a data node writes its term and then its last accepted state, from its in-memory
  state, which has only moved forward from the state that the abstract node describes. So:

  \<^item> The term on disk is not behind the term of the abstract node.
  \<^item> The term of the position on disk is not ahead of the term on disk: the worker writes the term
    before the state.
  \<^item> The position on disk is not behind the position of the abstract node.
  \<^item> Either the position on disk is the abstract node's, or it is that of a publication that was
    sent, from a term that is no earlier than the abstract node's. A node that accepts a
    publication is in its term, and its term does not go backwards.
  \<^item> The state that the worker writes carries the stale configurations, so if the position on disk is
    not the abstract node's then both configurations on disk are the stale marker.
  \<^item> The configurations on disk are those of the abstract node, or the stale marker.
\<close>

definition persisted_state_catch_up :: "config \<Rightarrow> abstract_state \<Rightarrow> node \<Rightarrow> on_disk_state \<Rightarrow> bool" where
  "persisted_state_catch_up initial_configuration abstract_state node node_persisted_state \<longleftrightarrow>
    current_term_of abstract_state node \<le> on_disk_term node_persisted_state
    \<and> position_term (on_disk_position node_persisted_state) \<le> on_disk_term node_persisted_state
    \<and> position_of_tip_of (publications_accepted abstract_state node) \<le> on_disk_position node_persisted_state
    \<and> (on_disk_position node_persisted_state = position_of_tip_of (publications_accepted abstract_state node)
       \<or> ((\<exists>publication_history\<in>publications_sent abstract_state.
              position_of_tip_of publication_history = on_disk_position node_persisted_state)
          \<and> current_term_of abstract_state node \<le> position_term (on_disk_position node_persisted_state)))
    \<and> (on_disk_position node_persisted_state \<noteq> position_of_tip_of (publications_accepted abstract_state node) \<longrightarrow>
        on_disk_accepted_configuration node_persisted_state = stale_config
        \<and> on_disk_committed_configuration node_persisted_state = stale_config)
    \<and> persisted_state_configs_ok initial_configuration abstract_state node node_persisted_state"

text \<open>
  What the persisted state of a node that is not master-eligible may hold. The persisted state of a master-eligible node
  is what its in-memory state writes through to it, and \<open>linked\<close> says so separately.

  The persisted state catches up with the abstract node (\<open>persisted_state_catch_up\<close>), and is not ahead of the node's in-memory
  state in term or position, where the worker of a data node gets what it writes.

  A coordinating-only node that has not yet replaced its persisted state (\<open>startup_persisted\<close> is \<open>Some\<close>) remembers
  the term and the position that it read at startup. Its start wrote nothing, so its persisted state is whatever it was
  before the start, and what it read is not below that on-disk state: the remembered term and position are no earlier than the
  persisted state's, and the term of the position is no later than the term of the persisted state. The node's in-memory term and position
  have not moved back from them. The abstract node describes the persisted state
  (\<open>persisted_state_catch_up\<close>), and not the startup state, which the node's first commit makes durable. The position of
  its in-memory state is no later than its term.

  The worker of a data node claims the term and the state that it writes (\<open>Java_AsyncPersistedState_doRun_claim\<close>), so the
  persisted state also relates to the claims, which are snapshots of the in-memory state that the node has moved
  on from.

  \<^item> A claimed term is not behind the term on disk, and not ahead of the term in memory. If the node has
    not joined a later term since then, the term in memory is the claimed term.
  \<^item> If the worker has no claimed term then every term that the node has joined has been written, unless
    the node has queued a write of the term since.
  \<^item> A claimed state is not behind the position on disk and not ahead of the position in memory. The term
    of its position is not ahead of the term that will be on disk when it is written: the claimed term,
    if there is one, because the worker writes it first, and otherwise the term on disk. It is
    the position of a publication that was sent, or the zero position, and, if it is not the position of the
    abstract node, it is from a term that is no earlier than the abstract node's.
\<close>

definition claimed_term_link :: "node_memory_state \<Rightarrow> on_disk_state \<Rightarrow> bool" where
  "claimed_term_link memory_node node_persisted_state \<longleftrightarrow>
    (case claimed_term memory_node of
       None \<Rightarrow> True
     | Some claimed \<Rightarrow> on_disk_term node_persisted_state \<le> claimed
       \<and> claimed \<le> current_term memory_node
       \<and> (\<not> new_current_term_queued memory_node \<longrightarrow> current_term memory_node \<le> claimed))
    \<and> (claimed_term memory_node = None \<and> \<not> new_current_term_queued memory_node \<longrightarrow>
        current_term memory_node \<le> on_disk_term node_persisted_state)"

definition claimed_state_link ::
  "abstract_state \<Rightarrow> node \<Rightarrow> node_memory_state \<Rightarrow> on_disk_state \<Rightarrow> bool" where
  "claimed_state_link abstract_state node memory_node node_persisted_state \<longleftrightarrow>
    (case claimed_state memory_node of
       None \<Rightarrow> True
     | Some (claimed_position, claimed_value) \<Rightarrow>
         on_disk_position node_persisted_state \<le> claimed_position
       \<and> claimed_position \<le> last_accepted_position memory_node
       \<and> position_term claimed_position
         \<le> (case claimed_term memory_node of None \<Rightarrow> on_disk_term node_persisted_state | Some claimed \<Rightarrow> claimed)
       \<and> (claimed_position = position_zero
          \<or> (\<exists>publication_history\<in>publications_sent abstract_state.
                 position_of_tip_of publication_history = claimed_position))
       \<and> (claimed_position = position_of_tip_of (publications_accepted abstract_state node)
          \<or> current_term_of abstract_state node \<le> position_term claimed_position))"

definition persisted_state_link ::
  "config \<Rightarrow> abstract_state \<Rightarrow> node \<Rightarrow> node_memory_state \<Rightarrow> on_disk_state \<Rightarrow> bool" where
  "persisted_state_link initial_configuration abstract_state node memory_node node_persisted_state \<longleftrightarrow>
    (node_role memory_node \<noteq> Master_Eligible \<longrightarrow>
        persisted_state_catch_up initial_configuration abstract_state node node_persisted_state
        \<and> on_disk_term node_persisted_state \<le> current_term memory_node
        \<and> on_disk_position node_persisted_state \<le> last_accepted_position memory_node)
    \<and> (node_role memory_node = Coordinating_Only \<longrightarrow>
        position_term (last_accepted_position memory_node) \<le> current_term memory_node
        \<and> (case startup_persisted memory_node of
             None \<Rightarrow> True
           | Some (startup_term, startup_position) \<Rightarrow>
               on_disk_term node_persisted_state \<le> startup_term
             \<and> on_disk_position node_persisted_state \<le> startup_position
             \<and> position_term startup_position \<le> on_disk_term node_persisted_state
             \<and> startup_term \<le> current_term memory_node
             \<and> startup_position \<le> last_accepted_position memory_node))
    \<and> (node_role memory_node = Data_Only \<longrightarrow>
        claimed_term_link memory_node node_persisted_state
        \<and> claimed_state_link abstract_state node memory_node node_persisted_state)"

text \<open>
  The ephemeral ID of a node is not something that the abstract model describes, so none of the links to a node's
  in-memory state depends on it.
\<close>

lemma ephemeral_id_fields[simp]:
  "current_term (memory\<lparr>ephemeral_id := i\<rparr>) = current_term memory"
  "new_current_term_queued (memory\<lparr>ephemeral_id := i\<rparr>) = new_current_term_queued memory"
  "new_state_queued (memory\<lparr>ephemeral_id := i\<rparr>) = new_state_queued memory"
  "claimed_term (memory\<lparr>ephemeral_id := i\<rparr>) = claimed_term memory"
  "claimed_state (memory\<lparr>ephemeral_id := i\<rparr>) = claimed_state memory"
  "last_accepted_position (memory\<lparr>ephemeral_id := i\<rparr>) = last_accepted_position memory"
  "startup_persisted (memory\<lparr>ephemeral_id := i\<rparr>) = startup_persisted memory"
  "node_role (memory\<lparr>ephemeral_id := i\<rparr>) = node_role memory"
  by simp_all

lemma memory_persisted_state_link_ephemeral_id[simp]:
  "memory_persisted_state_link initial_configuration abstract_state node (memory\<lparr>ephemeral_id := i\<rparr>)
   = memory_persisted_state_link initial_configuration abstract_state node memory"
  by (simp add: memory_persisted_state_link_def)

lemma transient_link_ephemeral_id[simp]:
  "transient_link initial_configuration abstract_state node (memory\<lparr>ephemeral_id := i\<rparr>)
   = transient_link initial_configuration abstract_state node memory"
  unfolding transient_link_def known_tip_def java_is_election_quorum_def by (simp add: Let_def)

lemma node_link_ephemeral_id[simp]:
  "node_link initial_configuration abstract_state node (memory\<lparr>ephemeral_id := i\<rparr>)
   = node_link initial_configuration abstract_state node memory"
  by (simp add: node_link_def)

lemma memory_link_ephemeral_id[simp]:
  "memory_link abstract_state node (memory\<lparr>ephemeral_id := i\<rparr>)
   = memory_link abstract_state node memory"
  by (simp add: memory_link_def)

lemma claimed_term_link_ephemeral_id[simp]:
  "claimed_term_link (memory\<lparr>ephemeral_id := i\<rparr>) on_disk_state = claimed_term_link memory on_disk_state"
  by (simp add: claimed_term_link_def split: option.splits)

lemma claimed_state_link_ephemeral_id[simp]:
  "claimed_state_link abstract_state node (memory\<lparr>ephemeral_id := i\<rparr>) on_disk_state
   = claimed_state_link abstract_state node memory on_disk_state"
  by (simp add: claimed_state_link_def split: option.splits prod.splits)

lemma persisted_state_link_ephemeral_id[simp]:
  "persisted_state_link
       initial_configuration
       abstract_state
       node
       (memory\<lparr>ephemeral_id := i\<rparr>)
       on_disk_state
   =
    persisted_state_link initial_configuration abstract_state node memory on_disk_state"
  by (simp add: persisted_state_link_def split: option.splits prod.splits)

text \<open>
  The relation between a Java state and an abstract state. The abstract model describes every node
  that has not been decommissioned. A node that has not started is described as a node that has
  accepted nothing: its abstract node is the one of the bootstrapped state. A decommissioned node
  never does anything again, so the abstract node of a decommissioned node is whatever it was when
  the node was decommissioned: its votes and acceptances stay in the abstract state, and the link says
  nothing more about it. The conjuncts are, in order:
  \<^item> A master-eligible node is linked to the abstract node (\<open>node_link\<close>).
  \<^item> A master-eligible node's publish votes were responses, which are in the messages.
  \<^item> A master-eligible node's persisted state is what its in-memory state writes through to it. This now holds by the
    definition of \<open>java_persisted_state\<close> (a running master-eligible node's persisted state is \<open>persisted_state_of\<close> its memory), so
    the conjunct is trivial.
  \<^item> A data node's in-memory state is linked to the abstract node (\<open>memory_link\<close>).
  \<^item> A node that is not master-eligible has not won an election, and has no votes.
  \<^item> Every message is linked to the abstract state (\<open>wire_link\<close>), and publish requests are unique
    by position (\<open>wire_unique\<close>).
  \<^item> The persisted state of a node that is not master-eligible is related to the abstract node and to its
    in-memory state (\<open>persisted_state_link\<close>). The stored persisted state of a node that is starting up, or running as a
    coordinating-only node, follows what the recorded paths guarantee (\<open>java_with_guarantee\<close>, \<open>java_with_stored\<close>): a step of a
    write that is not the last raises it, and the abstract node catches up with it silently, as with a restart that
    reads it (\<open>simulate_stored_rise\<close> in \<open>Disk\<close>, used in \<open>Refinement\<close>). A node that is starting up has an in-memory state that is built once from the state that its start reads and does not move (\<open>starting_memory\<close>), so the link bounds the stored state by it (\<open>bounds_starting\<close>).
\<close>

definition linked :: "config \<Rightarrow> java_state \<Rightarrow> abstract_state \<Rightarrow> bool" where
  "linked initial_configuration state abstract_state \<longleftrightarrow>
    (\<forall>node. \<not> java_decommissioned state node \<longrightarrow> node_role (java_memory state node) = Master_Eligible \<longrightarrow>
        node_link initial_configuration abstract_state node (java_memory state node))
    \<and> (\<forall>leader voter. \<not> java_decommissioned state leader \<longrightarrow> node_role (java_memory state leader) = Master_Eligible \<longrightarrow>
        voter \<in> publish_votes (java_memory state leader) \<longrightarrow>
        Response_Msg
            voter
            Master_Eligible
            (address_of state leader)
            (last_published_position (java_memory state leader))
          \<in> java_messages state)
    \<and> (\<forall>node. \<not> java_decommissioned state node \<longrightarrow> node_role (java_memory state node) = Master_Eligible \<longrightarrow>
        java_persisted_state state node = persisted_state_of (java_memory state node))
    \<and> (\<forall>node. \<not> java_decommissioned state node \<longrightarrow> node_role (java_memory state node) = Data_Only \<longrightarrow>
        memory_link abstract_state node (java_memory state node))
    \<and> (\<forall>node. \<not> java_decommissioned state node \<longrightarrow> node_role (java_memory state node) \<noteq> Master_Eligible \<longrightarrow>
        \<not> election_won (java_memory state node)
        \<and> join_votes (java_memory state node) = {}
        \<and> publish_votes (java_memory state node) = {})
    \<and> (\<forall>message\<in>java_messages state. wire_link abstract_state message)
    \<and> wire_unique (java_messages state)
    \<and> (\<forall>node. \<not> java_decommissioned state node \<longrightarrow> node_role (java_memory state node) \<noteq> Master_Eligible \<longrightarrow>
        persisted_state_link
            initial_configuration
            abstract_state
            node
            (java_memory state node)
            (java_persisted_state state node))"

lemma linkedD:
  assumes "linked initial_configuration state abstract_state"
  shows "\<not> java_decommissioned state node \<Longrightarrow> node_role (java_memory state node) = Master_Eligible \<Longrightarrow>
      node_link initial_configuration abstract_state node (java_memory state node)"
    "\<not> java_decommissioned state node \<Longrightarrow> node_role (java_memory state node) = Master_Eligible \<Longrightarrow>
      voter \<in> publish_votes (java_memory state node) \<Longrightarrow>
      Response_Msg
          voter
          Master_Eligible
          (address_of state node)
          (last_published_position (java_memory state node))
        \<in> java_messages state"
    "message \<in> java_messages state \<Longrightarrow> wire_link abstract_state message"
    "wire_unique (java_messages state)"
    "\<not> java_decommissioned state node \<Longrightarrow> node_role (java_memory state node) = Master_Eligible \<Longrightarrow>
      java_persisted_state state node = persisted_state_of (java_memory state node)"
    "\<not> java_decommissioned state node \<Longrightarrow> node_role (java_memory state node) = Data_Only \<Longrightarrow>
      memory_link abstract_state node (java_memory state node)"
    "\<not> java_decommissioned state node \<Longrightarrow> node_role (java_memory state node) \<noteq> Master_Eligible \<Longrightarrow>
      \<not> election_won (java_memory state node)"
    "\<not> java_decommissioned state node \<Longrightarrow> node_role (java_memory state node) \<noteq> Master_Eligible \<Longrightarrow>
      persisted_state_link
          initial_configuration
          abstract_state
          node
          (java_memory state node)
          (java_persisted_state state node)"
    "\<not> java_decommissioned state node \<Longrightarrow> node_role (java_memory state node) \<noteq> Master_Eligible \<Longrightarrow>
      join_votes (java_memory state node) = {}"
    "\<not> java_decommissioned state node \<Longrightarrow> node_role (java_memory state node) \<noteq> Master_Eligible \<Longrightarrow>
      publish_votes (java_memory state node) = {}"
  using assms unfolding linked_def by auto

text \<open>
  The paths of a node are not something that the link describes, so changing what the paths of a node hold,
  without changing its on-disk state, preserves it.
\<close>

text \<open>
  The link does not depend on the ephemeral ID of a node, except through the address of the master-eligible nodes (see
  \<open>ephemeral_id_fields\<close>). So two states that differ only in the ephemeral IDs of nodes that are not master-eligible are linked
  to the same abstract states.
\<close>

lemma linked_same_except_ephemeral:
  fixes eph :: "node \<Rightarrow> nat"
  assumes "java_messages first = java_messages second"
    "\<And>n. java_decommissioned first n = java_decommissioned second n"
    "\<And>n. java_persisted_state first n = java_persisted_state second n"
    "\<And>n. java_memory first n = (java_memory second n)\<lparr>ephemeral_id := eph n\<rparr>"
    "\<And>n. node_role (java_memory second n) = Master_Eligible \<Longrightarrow> eph n = java_ephemeral_id second n"
  shows "linked initial_configuration first abstract_state
         = linked initial_configuration second abstract_state"
  unfolding linked_def using assms by simp

text \<open>
  The in-memory state of a node that is starting up (\<open>starting_memory\<close>) is that of a coordinating-only node that has read the state that the start reads, except that it does not remember
  its startup state (\<open>startup_persisted\<close> is \<open>None\<close>), so the clause of \<open>persisted_state_link\<close> that bounds the persisted state by the startup state does not apply to it. What is left of the link of the persisted state
  to such a memory (the catch-up of the abstract node, the bounds by the term and the position that the memory holds, and the position of the memory being no later than its term) is
  that of a coordinating-only node that has just read the same state.
\<close>

lemma persisted_state_link_starting_memory:
  assumes "persisted_state_link
               initial_configuration
               abstract_state
               node
               ((memory_of_persisted_state Coordinating_Only loaded)\<lparr>ephemeral_id := eph\<rparr>)
               node_persisted_state"
  shows "persisted_state_link
             initial_configuration
             abstract_state
             node
             (starting_memory loaded ephemeral)
             node_persisted_state"
  using assms unfolding persisted_state_link_def by (simp add: memory_of_persisted_state_def)

text \<open>
  A change to the in-memory state of one node, which is and stays not master-eligible and has not won an election and has no votes, with no change to the messages, to the persisted states, to which nodes
  are decommissioned or to any other node, keeps the link, if the link of the persisted state to the new in-memory state of the node holds. The nodes whose links mention the node itself are master-eligible
  ones only, so the ephemeral ID of the node does not matter.
\<close>

lemma linked_memory_of_node:
  assumes old: "linked initial_configuration first abstract_state"
  assumes messages: "java_messages second = java_messages first"
  assumes decommissioned: "\<And>n. java_decommissioned second n = java_decommissioned first n"
  assumes persisted: "\<And>n. java_persisted_state second n = java_persisted_state first n"
  assumes other: "\<And>n. n \<noteq> node \<Longrightarrow> java_memory second n = java_memory first n"
  assumes role_new: "node_role (java_memory second node) = Coordinating_Only"
  assumes quiet: "\<not> election_won (java_memory second node)" "join_votes (java_memory second node) = {}"
    "publish_votes (java_memory second node) = {}"
  assumes link: "\<not> java_decommissioned first node \<Longrightarrow>
    persisted_state_link
        initial_configuration
        abstract_state
        node
        (java_memory second node)
        (java_persisted_state first node)"
  shows "linked initial_configuration second abstract_state"
proof -
  have master_other: "\<And>n. node_role (java_memory second n) = Master_Eligible \<Longrightarrow> n \<noteq> node"
    using role_new by auto
  have c1: "\<forall>n. \<not> java_decommissioned second n \<longrightarrow> node_role (java_memory second n) = Master_Eligible \<longrightarrow>
        node_link initial_configuration abstract_state n (java_memory second n)"
  proof (intro allI impI)
    fix n
    assume alive: "\<not> java_decommissioned second n" and role: "node_role (java_memory second n) = Master_Eligible"
    from master_other[OF role] have ne: "n \<noteq> node" .
    show "node_link initial_configuration abstract_state n (java_memory second n)"
      using linkedD(1)[OF old, of n] alive role other[OF ne] decommissioned by simp
  qed
  have c2: "\<forall>leader voter. \<not> java_decommissioned second leader \<longrightarrow> node_role (java_memory second leader) = Master_Eligible \<longrightarrow>
        voter \<in> publish_votes (java_memory second leader) \<longrightarrow>
        Response_Msg
            voter
            Master_Eligible
            (address_of second leader)
            (last_published_position (java_memory second leader))
          \<in> java_messages second"
  proof (intro allI impI)
    fix leader voter
    assume "\<not> java_decommissioned second leader" "node_role (java_memory second leader) = Master_Eligible"
      "voter \<in> publish_votes (java_memory second leader)"
    then show "Response_Msg
                   voter
                   Master_Eligible
                   (address_of second leader)
                   (last_published_position (java_memory second leader))
                 \<in> java_messages second"
      using linkedD(2)[OF old, of leader voter] master_other[of leader] other decommissioned messages by simp
  qed
  have c3: "\<forall>n. \<not> java_decommissioned second n \<longrightarrow> node_role (java_memory second n) = Master_Eligible \<longrightarrow>
        java_persisted_state second n = persisted_state_of (java_memory second n)"
  proof (intro allI impI)
    fix n
    assume alive: "\<not> java_decommissioned second n" and role: "node_role (java_memory second n) = Master_Eligible"
    from master_other[OF role] have ne: "n \<noteq> node" .
    show "java_persisted_state second n = persisted_state_of (java_memory second n)"
      using linkedD(5)[OF old, of n] alive role other[OF ne] decommissioned persisted by simp
  qed
  have c4: "\<forall>n. \<not> java_decommissioned second n \<longrightarrow> node_role (java_memory second n) = Data_Only \<longrightarrow>
        memory_link abstract_state n (java_memory second n)"
  proof (intro allI impI)
    fix n
    assume "\<not> java_decommissioned second n" "node_role (java_memory second n) = Data_Only"
    then show "memory_link abstract_state n (java_memory second n)"
      using linkedD(6)[OF old, of n] other decommissioned role_new by (cases "n = node") simp_all
  qed
  have c5: "\<forall>n. \<not> java_decommissioned second n \<longrightarrow> node_role (java_memory second n) \<noteq> Master_Eligible \<longrightarrow>
        \<not> election_won (java_memory second n)
        \<and> join_votes (java_memory second n) = {}
        \<and> publish_votes (java_memory second n) = {}"
  proof (intro allI impI)
    fix n
    assume "\<not> java_decommissioned second n" "node_role (java_memory second n) \<noteq> Master_Eligible"
    then show "\<not> election_won (java_memory second n)
               \<and> join_votes (java_memory second n) = {}
               \<and> publish_votes (java_memory second n) = {}"
      using linkedD(7,9,10)[OF old, of n] other decommissioned quiet by (cases "n = node") simp_all
  qed
  have c6: "\<forall>message\<in>java_messages second. wire_link abstract_state message"
    using linkedD(3)[OF old] messages by simp
  have c7: "wire_unique (java_messages second)" using linkedD(4)[OF old] messages by simp
  have c8: "\<forall>n. \<not> java_decommissioned second n \<longrightarrow> node_role (java_memory second n) \<noteq> Master_Eligible \<longrightarrow>
        persisted_state_link
            initial_configuration
            abstract_state
            n
            (java_memory second n)
            (java_persisted_state second n)"
  proof (intro allI impI)
    fix n
    assume alive: "\<not> java_decommissioned second n" "node_role (java_memory second n) \<noteq> Master_Eligible"
    show "persisted_state_link
              initial_configuration
              abstract_state
              n
              (java_memory second n)
              (java_persisted_state second n)"
    proof (cases "n = node")
      case True
      then show ?thesis using link alive decommissioned persisted by simp
    next
      case False
      then show ?thesis using linkedD(8)[OF old, of n] other decommissioned persisted alive by simp
    qed
  qed
  show ?thesis
    unfolding linked_def using c1 c2 c3 c4 c5 c6 c7 c8 by (intro conjI) (assumption+)
qed

text \<open>
  A node that starts up again is linked in the same way as the node that has just started as a coordinating-only node from the on-disk state that the start reads: the paths and the persisted state are those of
  the node, its role is not master-eligible, and its in-memory state differs from that of the restarted node only in its ephemeral ID and in not remembering its startup state.
\<close>

lemma linked_to_starting_keep:
  assumes started: "java_started state node"
  assumes read: "start_on_disk_state action = read_state"
  assumes "linked
               initial_configuration
               (java_start
                    state
                    node
                    (java_persisted_state state node)
                    ((memory_of_persisted_state Coordinating_Only read_state)\<lparr>ephemeral_id := ephemeral\<rparr>)
                    paths
                    recorded)
               abstract_state"
  shows "linked
             initial_configuration
             (java_to_starting_keep state node action remaining)
             abstract_state"
proof -
  let ?started = "java_start
                      state
                      node
                      (java_persisted_state state node)
                      ((memory_of_persisted_state Coordinating_Only read_state)\<lparr>ephemeral_id := ephemeral\<rparr>)
                      paths
                      recorded"
  have same: "java_memory (java_to_starting_keep state node action remaining) node
              = starting_memory read_state (Suc (ephemeral_id (java_memory state node)))"
    "java_persisted_state (java_to_starting_keep state node action remaining) node = java_persisted_state state node"
    "\<not> java_decommissioned (java_to_starting_keep state node action remaining) node"
    using java_to_starting_keep_same[OF started, of action remaining] read by simp_all
  have alive: "\<not> java_decommissioned ?started node" using started by (simp add: java_start_def java_decommissioned_def)
  have mem_started: "java_memory ?started node = (memory_of_persisted_state Coordinating_Only read_state)\<lparr>ephemeral_id := ephemeral\<rparr>"
    by (simp add: java_start_def java_memory_def)
  have pers_started: "java_persisted_state ?started node = java_persisted_state state node"
    by (simp add: java_start_def java_persisted_state_def java_with_persisted_state_def running_persisted_state_def)
  show ?thesis
  proof (rule linked_memory_of_node[OF assms(3)])
    show "java_messages (java_to_starting_keep state node action remaining) = java_messages ?started" by simp
  next
    fix n
    show "java_decommissioned (java_to_starting_keep state node action remaining) n = java_decommissioned ?started n"
      using same by (cases "n = node") simp_all
  next
    fix n
    show "java_persisted_state (java_to_starting_keep state node action remaining) n = java_persisted_state ?started n"
      using same pers_started by (cases "n = node") simp_all
  next
    fix n
    assume "n \<noteq> node"
    then show "java_memory (java_to_starting_keep state node action remaining) n = java_memory ?started n" by simp
  next
    show "node_role (java_memory (java_to_starting_keep state node action remaining) node) = Coordinating_Only" by (simp add: same)
    show "\<not> election_won (java_memory (java_to_starting_keep state node action remaining) node)"
      "join_votes (java_memory (java_to_starting_keep state node action remaining) node) = {}"
      "publish_votes (java_memory (java_to_starting_keep state node action remaining) node) = {}" by (simp_all add: same)
  next
    assume "\<not> java_decommissioned ?started node"
    have "persisted_state_link
              initial_configuration
              abstract_state
              node
              (java_memory ?started node)
              (java_persisted_state ?started node)"
      using linkedD(8)[OF assms(3) alive] mem_started by simp
    then show "persisted_state_link
                   initial_configuration
                   abstract_state
                   node
                   (java_memory (java_to_starting_keep state node action remaining) node)
                   (java_persisted_state ?started node)"
      unfolding same pers_started mem_started
      by (rule persisted_state_link_starting_memory)
  qed
qed

lemma linked_with_copies[simp]:
  "linked initial_configuration (java_with_copies other_state node copies) other_abstract
   = linked initial_configuration other_state other_abstract"
  unfolding linked_def by simp

lemma linked_with_recorded[simp]:
  "linked initial_configuration (java_with_recorded other_state node recorded) other_abstract
   = linked initial_configuration other_state other_abstract"
  unfolding linked_def by simp

lemma linked_with_write[simp]:
  "linked
       initial_configuration
       (java_with_write other_state node pending remaining failed)
       other_abstract
   =
    linked initial_configuration other_state other_abstract"
  unfolding linked_def by simp

text \<open>
  \<open>grows before after\<close>: the sets of messages that the abstract model records only gain elements. A
  link to \<open>before\<close> that only mentions these sets in the positive direction carries over to \<open>after\<close>.
\<close>

definition grows :: "abstract_state \<Rightarrow> abstract_state \<Rightarrow> bool" where
  "grows before after \<longleftrightarrow>
    joins_sent before \<subseteq> joins_sent after
    \<and> publications_sent before \<subseteq> publications_sent after
    \<and> publish_responses_sent before \<subseteq> publish_responses_sent after
    \<and> publications_committed before \<subseteq> publications_committed after"

text \<open>
  A call that changes the in-memory state of a node that is not master-eligible, but not its role, its
  claims, what it remembers of its startup or its persisted state, keeps \<open>persisted_state_link\<close> if the term and the position of a
  data node do not go backwards, and its term only changes when it queues a write of the term; and if the
  position of a coordinating-only node does not go backwards, and its position is no later than its term.
\<close>

lemma claimed_term_link_update:
  assumes "claimed_term_link memory_node node_persisted_state"
    "claimed_term new_memory_node = claimed_term memory_node"
    "current_term memory_node \<le> current_term new_memory_node"
    "\<not> new_current_term_queued new_memory_node \<longrightarrow> \<not> new_current_term_queued memory_node
                                                 \<and> current_term new_memory_node = current_term memory_node"
  shows "claimed_term_link new_memory_node node_persisted_state"
  using assms unfolding claimed_term_link_def by (cases "claimed_term memory_node") (auto intro: order_trans)

lemma claimed_state_link_update:
  assumes "claimed_state_link abstract_state node memory_node node_persisted_state"
    "claimed_state new_memory_node = claimed_state memory_node"
    "claimed_term new_memory_node = claimed_term memory_node"
    "last_accepted_position memory_node \<le> last_accepted_position new_memory_node"
  shows "claimed_state_link abstract_state node new_memory_node node_persisted_state"
  using assms unfolding claimed_state_link_def
  by (cases "claimed_state memory_node") (auto split: prod.splits intro: order_trans)

lemma persisted_state_link_memory_update:
  assumes "persisted_state_link
               initial_configuration
               abstract_state
               node
               memory_node
               node_persisted_state"
    "node_role new_memory_node = node_role memory_node"
    "startup_persisted new_memory_node = startup_persisted memory_node"
    "claimed_term new_memory_node = claimed_term memory_node"
    "claimed_state new_memory_node = claimed_state memory_node"
    "node_role memory_node = Data_Only \<Longrightarrow>
      current_term memory_node \<le> current_term new_memory_node
      \<and> last_accepted_position memory_node \<le> last_accepted_position new_memory_node
      \<and> (\<not> new_current_term_queued new_memory_node \<longrightarrow> \<not> new_current_term_queued memory_node
                                                     \<and> current_term new_memory_node = current_term memory_node)"
    "node_role memory_node = Coordinating_Only \<Longrightarrow>
      current_term memory_node \<le> current_term new_memory_node
      \<and> last_accepted_position memory_node \<le> last_accepted_position new_memory_node
      \<and> position_term (last_accepted_position new_memory_node) \<le> current_term new_memory_node"
  shows "persisted_state_link
             initial_configuration
             abstract_state
             node
             new_memory_node
             node_persisted_state"
proof (cases "node_role memory_node = Master_Eligible")
  case True
  then show ?thesis using assms(2) unfolding persisted_state_link_def by simp
next
  case not_master: False
  from assms(1) not_master have old:
    "persisted_state_catch_up initial_configuration abstract_state node node_persisted_state"
    "on_disk_term node_persisted_state \<le> current_term memory_node"
    "on_disk_position node_persisted_state \<le> last_accepted_position memory_node"
    unfolding persisted_state_link_def by simp_all
  show ?thesis
  proof (cases "node_role memory_node = Data_Only")
    case data: True
    note facts = assms(6)[OF data]
    from assms(1) data have claims: "claimed_term_link memory_node node_persisted_state"
      "claimed_state_link abstract_state node memory_node node_persisted_state"
      unfolding persisted_state_link_def by simp_all
    have "claimed_term_link new_memory_node node_persisted_state"
      by (rule claimed_term_link_update[OF claims(1) assms(4)]) (use facts in blast)+
    moreover have "claimed_state_link abstract_state node new_memory_node node_persisted_state"
      by (rule claimed_state_link_update[OF claims(2) assms(5,4)]) (use facts in blast)
    moreover have "on_disk_term node_persisted_state \<le> current_term new_memory_node"
      using old(2) facts by (blast intro: order_trans)
    moreover have "on_disk_position node_persisted_state \<le> last_accepted_position new_memory_node"
      using old(3) facts by (blast intro: order_trans)
    ultimately show ?thesis using old(1) assms(2) data unfolding persisted_state_link_def by simp
  next
    case not_data: False
    with not_master have coordinating: "node_role memory_node = Coordinating_Only"
      by (cases "node_role memory_node") simp_all
    note facts = assms(7)[OF coordinating]
    from assms(1) coordinating have extra:
      "position_term (last_accepted_position memory_node) \<le> current_term memory_node"
      "case startup_persisted memory_node of
         None \<Rightarrow> True
       | Some (startup_term, startup_position) \<Rightarrow>
           on_disk_term node_persisted_state \<le> startup_term
         \<and> on_disk_position node_persisted_state \<le> startup_position
         \<and> position_term startup_position \<le> on_disk_term node_persisted_state
         \<and> startup_term \<le> current_term memory_node
         \<and> startup_position \<le> last_accepted_position memory_node"
      unfolding persisted_state_link_def by simp_all
    show ?thesis
      using old extra facts assms(2,3) coordinating unfolding persisted_state_link_def
      by (auto split: option.splits prod.splits intro: order_trans)
  qed
qed

lemma wire_frame:
  "grows abstract_state next_abstract_state \<Longrightarrow> wire_link abstract_state message \<Longrightarrow>
    wire_link next_abstract_state message"
  by (cases message) (auto simp: grows_def)

lemma fresh_frame:
  assumes "grows abstract_state next_abstract_state"
    "abstract_model.fresh_votes abstract_state node vote_term publication_history votes"
    "position_of_tip_of publication_history \<le> position_of_tip_of later_history"
    "fewer_votes \<subseteq> votes"
  shows "abstract_model.fresh_votes next_abstract_state node vote_term later_history fewer_votes"
proof (unfold abstract_model.fresh_votes_def, intro ballI)
  fix voter
  assume "voter \<in> fewer_votes"
  then have "voter \<in> votes" using assms(4) by blast
  then obtain position where "position \<le> position_of_tip_of publication_history"
    "(voter, node, vote_term, position) \<in> joins_sent abstract_state"
    using assms(2) unfolding abstract_model.fresh_votes_def by blast
  then have "position \<le> position_of_tip_of later_history" using assms(3) by order
  moreover have "(voter, node, vote_term, position) \<in> joins_sent next_abstract_state"
    using \<open>(voter, node, vote_term, position) \<in> joins_sent abstract_state\<close> assms(1) unfolding grows_def by blast
  ultimately show "\<exists>position\<le>position_of_tip_of later_history.
      (voter, node, vote_term, position) \<in> joins_sent next_abstract_state" by blast
qed

text \<open>
  \<open>node_frame before after node\<close>: the abstract node is the same in both abstract states, as far as
  the link to its in-memory state is concerned.
\<close>

definition node_frame :: "abstract_state \<Rightarrow> abstract_state \<Rightarrow> node \<Rightarrow> bool" where
  "node_frame before after node \<longleftrightarrow>
    current_term_of before node = current_term_of after node
    \<and> publications_accepted before node = publications_accepted after node
    \<and> last_committed_configuration_of before node = last_committed_configuration_of after node
    \<and> abstract_model.active_leader before node = abstract_model.active_leader after node
    \<and> abstract_model.current_published_history before node = abstract_model.current_published_history after node"

lemma known_tip_frame:
  assumes "known_tip initial_configuration abstract_state node node_memory_state"
    "grows abstract_state next_abstract_state" "node_frame abstract_state next_abstract_state node"
  shows "known_tip initial_configuration next_abstract_state node node_memory_state"
proof -
  have published_same: "abstract_model.current_published_history next_abstract_state node
      = abstract_model.current_published_history abstract_state node"
    using assms(3) unfolding node_frame_def by metis
  have accepted_same: "publications_accepted next_abstract_state node = publications_accepted abstract_state node"
    using assms(3) unfolding node_frame_def by metis
  have sent_grows: "publications_sent abstract_state \<subseteq> publications_sent next_abstract_state"
    using assms(2) unfolding grows_def by blast
  show ?thesis using assms(1) sent_grows unfolding known_tip_def published_same accepted_same by blast
qed

lemma node_link_frame:
  assumes linked_node: "node_link initial_configuration abstract_state node node_memory_state"
  assumes grown: "grows abstract_state next_abstract_state"
  assumes framed: "node_frame abstract_state next_abstract_state node"
  shows "node_link initial_configuration next_abstract_state node node_memory_state"
proof -
  from framed have eqs: "current_term_of next_abstract_state node = current_term_of abstract_state node"
    "publications_accepted next_abstract_state node = publications_accepted abstract_state node"
    "last_committed_configuration_of next_abstract_state node = last_committed_configuration_of abstract_state node"
    "abstract_model.active_leader next_abstract_state node = abstract_model.active_leader abstract_state node"
    "abstract_model.current_published_history next_abstract_state node
      = abstract_model.current_published_history abstract_state node"
    unfolding node_frame_def by metis+
  have committed: "publications_committed abstract_state \<subseteq> publications_committed next_abstract_state"
    using grown unfolding grows_def by blast
  have effective: "election_won node_memory_state \<Longrightarrow> node_role node_memory_state = Master_Eligible \<Longrightarrow>
      abstract_model.effective_config
          initial_configuration
          (publications_committed next_abstract_state)
          (abstract_model.current_published_history next_abstract_state node)
          (last_committed_configuration_of next_abstract_state node)"
    using abstract_model.effective_config_mono[OF node_linkD(14)[OF linked_node] committed] eqs by auto
  have fresh: "abstract_model.fresh_votes
                   next_abstract_state
                   node
                   (current_term_of next_abstract_state node)
                   (publications_accepted next_abstract_state node)
                   (join_votes node_memory_state)"
    using fresh_frame[OF grown node_linkD(8)[OF linked_node], of
        "publications_accepted abstract_state node" "join_votes node_memory_state"] framed
    unfolding node_frame_def by simp
  have known: "election_won node_memory_state \<Longrightarrow>
      known_tip initial_configuration next_abstract_state node node_memory_state"
    using known_tip_frame[OF node_linkD(10)[OF linked_node] grown framed] by blast
  show ?thesis using linked_node known fresh effective unfolding node_link_defs by (simp add: eqs)
qed

text \<open>
  The links of the persisted state and the memory of a node that is not master-eligible carry over to a later
  abstract state in which the abstract node is the same.
\<close>

lemma memory_link_frame:
  assumes "memory_link abstract_state node memory_node" "grows abstract_state next_abstract_state"
    "node_frame abstract_state next_abstract_state node"
  shows "memory_link next_abstract_state node memory_node"
proof -
  from assms(3) have eqs: "current_term_of next_abstract_state node = current_term_of abstract_state node"
    "publications_accepted next_abstract_state node = publications_accepted abstract_state node"
    unfolding node_frame_def by metis+
  show ?thesis using assms(1,2) unfolding memory_link_def grows_def eqs by blast
qed

lemma persisted_state_configs_ok_frame:
  assumes "persisted_state_configs_ok initial_configuration abstract_state node node_persisted_state"
    "node_frame abstract_state next_abstract_state node"
  shows "persisted_state_configs_ok
             initial_configuration
             next_abstract_state
             node
             node_persisted_state"
proof -
  from assms(2) have eqs: "publications_accepted next_abstract_state node = publications_accepted abstract_state node"
    "last_committed_configuration_of next_abstract_state node = last_committed_configuration_of abstract_state node"
    unfolding node_frame_def by metis+
  show ?thesis using assms(1) unfolding persisted_state_configs_ok_def eqs by blast
qed

lemma persisted_state_catch_up_frame:
  assumes "persisted_state_catch_up initial_configuration abstract_state node node_persisted_state" "grows abstract_state next_abstract_state"
    "node_frame abstract_state next_abstract_state node"
  shows "persisted_state_catch_up
             initial_configuration
             next_abstract_state
             node
             node_persisted_state"
proof -
  from assms(3) have eqs: "current_term_of next_abstract_state node = current_term_of abstract_state node"
    "publications_accepted next_abstract_state node = publications_accepted abstract_state node"
    unfolding node_frame_def by metis+
  have "persisted_state_configs_ok
            initial_configuration
            next_abstract_state
            node
            node_persisted_state"
    using assms(1) assms(3) persisted_state_configs_ok_frame unfolding persisted_state_catch_up_def by blast
  then show ?thesis using assms(1,2) unfolding persisted_state_catch_up_def grows_def eqs by blast
qed

lemma claimed_state_link_frame:
  assumes "claimed_state_link abstract_state node memory_node node_persisted_state" "grows abstract_state next_abstract_state"
    "node_frame abstract_state next_abstract_state node"
  shows "claimed_state_link next_abstract_state node memory_node node_persisted_state"
proof -
  from assms(3) have eqs: "current_term_of next_abstract_state node = current_term_of abstract_state node"
    "publications_accepted next_abstract_state node = publications_accepted abstract_state node"
    unfolding node_frame_def by metis+
  show ?thesis using assms(1,2) unfolding claimed_state_link_def grows_def eqs
    by (cases "claimed_state memory_node") (auto split: prod.splits)
qed

lemma persisted_state_link_frame:
  assumes "persisted_state_link
               initial_configuration
               abstract_state
               node
               memory_node
               node_persisted_state"
    "grows abstract_state next_abstract_state" "node_frame abstract_state next_abstract_state node"
  shows "persisted_state_link
             initial_configuration
             next_abstract_state
             node
             memory_node
             node_persisted_state"
proof -
  from assms(3) have eqs: "current_term_of next_abstract_state node = current_term_of abstract_state node"
    "publications_accepted next_abstract_state node = publications_accepted abstract_state node"
    unfolding node_frame_def by metis+
  have catch_up: "node_role memory_node \<noteq> Master_Eligible \<Longrightarrow>
      persisted_state_catch_up initial_configuration next_abstract_state node node_persisted_state"
    using assms(1) persisted_state_catch_up_frame[OF _ assms(2,3)] unfolding persisted_state_link_def by blast
  have claims: "node_role memory_node = Data_Only \<Longrightarrow>
      claimed_state_link next_abstract_state node memory_node node_persisted_state"
    using assms(1) claimed_state_link_frame[OF _ assms(2,3)] unfolding persisted_state_link_def by blast
  show ?thesis using assms(1) catch_up claims unfolding persisted_state_link_def eqs by blast
qed

lemma node_link_quorum_commits:
  assumes "node_link initial_configuration abstract_state node node_memory_state"
    "publications_committed abstract_state \<subseteq> commits"
  shows "node_link
             initial_configuration
             (abstract_state\<lparr>publications_committed := commits\<rparr>)
             node
             node_memory_state"
proof (rule node_link_frame[OF assms(1)])
  show "grows abstract_state (abstract_state\<lparr>publications_committed := commits\<rparr>)"
    using assms(2) unfolding grows_def by simp
  show "node_frame abstract_state (abstract_state\<lparr>publications_committed := commits\<rparr>) node"
    unfolding node_frame_def abstract_model.active_leader_def by simp
qed

lemma transition_grows:
  "abstract_model.transition initial_configuration abstract_state next_abstract_state \<Longrightarrow>
    grows abstract_state next_abstract_state"
  by (erule abstract_model.transition.cases) (auto simp: grows_def)

lemma grows_refl[simp]: "grows abstract_state abstract_state"
  by (simp add: grows_def)

text \<open>
  A silent transition publishes and commits nothing. A node that restarts catches up with its on-disk state by
  a chain of silent transitions (\<open>simulate_restart_node\<close>). \<open>abstract_moves\<close> is how one Java call moves
  the abstract state: not at all, by one transition, or by a chain of silent transitions.
\<close>

definition silent_transition :: "config \<Rightarrow> abstract_state \<Rightarrow> abstract_state \<Rightarrow> bool" where
  "silent_transition initial_configuration abstract_state next_abstract_state \<longleftrightarrow>
    abstract_model.transition initial_configuration abstract_state next_abstract_state
    \<and> publications_sent next_abstract_state = publications_sent abstract_state
    \<and> publications_committed next_abstract_state = publications_committed abstract_state"

definition abstract_moves :: "config \<Rightarrow> abstract_state \<Rightarrow> abstract_state \<Rightarrow> bool" where
  "abstract_moves initial_configuration abstract_state next_abstract_state \<longleftrightarrow>
    next_abstract_state = abstract_state
    \<or> abstract_model.transition initial_configuration abstract_state next_abstract_state
    \<or> (silent_transition initial_configuration)\<^sup>*\<^sup>* abstract_state next_abstract_state"

lemma silent_transition_grows:
  "(silent_transition initial_configuration)\<^sup>*\<^sup>* abstract_state next_abstract_state \<Longrightarrow> grows abstract_state next_abstract_state"
proof (induction rule: rtranclp.induct)
  case (rtrancl_refl a)
  show ?case by simp
next
  case (rtrancl_into_rtrancl a b c)
  then show ?case using transition_grows unfolding silent_transition_def grows_def by blast
qed

lemma silent_transitions_reachable:
  assumes "abstract_model.abstract_reachable initial_configuration abstract_state"
    "(silent_transition initial_configuration)\<^sup>*\<^sup>* abstract_state next_abstract_state"
  shows "abstract_model.abstract_reachable initial_configuration next_abstract_state"
  using assms(2,1)
  by (induction rule: rtranclp.induct) (auto intro: abstract_model.abstract_reachable.advance simp: silent_transition_def)

lemma silent_transitions_unchanged:
  "(silent_transition initial_configuration)\<^sup>*\<^sup>* abstract_state next_abstract_state \<Longrightarrow>
    publications_sent next_abstract_state = publications_sent abstract_state
    \<and> publications_committed next_abstract_state = publications_committed abstract_state"
  by (induction rule: rtranclp.induct) (auto simp: silent_transition_def)

lemma abstract_moves_reachable:
  assumes "abstract_model.abstract_reachable initial_configuration abstract_state"
    "abstract_moves initial_configuration abstract_state next_abstract_state"
  shows "abstract_model.abstract_reachable initial_configuration next_abstract_state"
  using assms unfolding abstract_moves_def
  by (auto intro: abstract_model.abstract_reachable.advance silent_transitions_reachable)

lemma abstract_moves_grows:
  "abstract_moves initial_configuration abstract_state next_abstract_state \<Longrightarrow> grows abstract_state next_abstract_state"
  unfolding abstract_moves_def by (auto intro: transition_grows silent_transition_grows)

lemma node_frame_refl[simp]: "node_frame abstract_state abstract_state node"
  by (simp add: node_frame_def)

lemma wire_unique_control:
  assumes "wire_unique messages" "\<And>destination sender publication payload_value. Publish_Msg
                                                                                     sender
                                                                                     destination
                                                                                     publication
                                                                                     payload_value \<notin> new_messages"
  shows "wire_unique (messages \<union> new_messages)"
  using assms unfolding wire_unique_def by blast

lemma fresh_vote_insert:
  assumes fresh: "abstract_model.fresh_votes
                      abstract_state
                      candidate
                      vote_term
                      publication_history
                      votes"
  assumes message: "(voter, candidate, vote_term, position) \<in> joins_sent abstract_state"
    "position \<le> position_of_tip_of publication_history"
  shows "abstract_model.fresh_votes
             abstract_state
             candidate
             vote_term
             publication_history
             (insert voter votes)"
proof (unfold abstract_model.fresh_votes_def, intro ballI)
  fix other_voter
  assume "other_voter \<in> insert voter votes"
  then show "\<exists>position\<le>position_of_tip_of publication_history.
      (other_voter, candidate, vote_term, position) \<in> joins_sent abstract_state"
    using fresh message unfolding abstract_model.fresh_votes_def by blast
qed

text \<open>No election has been won in a term that a node has not reached.\<close>

lemma certificate_future:
  assumes reaches: "abstract_model.abstract_reachable initial_configuration abstract_state"
  assumes newer: "current_term_of abstract_state node < vote_term"
  shows "elections_won abstract_state (node, vote_term) = None"
proof (rule ccontr)
  assume "elections_won abstract_state (node, vote_term) \<noteq> None"
  then have "vote_term \<le> current_term_of abstract_state node"
    using single_state.elections_term_bounded[OF single_state.current_published_history_ok_elections_term_bounded[OF
        single_state.current_published_history_ok_invariant[OF reaches]]] by blast
  with newer show False by simp
qed

lemma known_tip_insert_join:
  assumes "known_tip initial_configuration abstract_state node node_memory_state"
  shows "known_tip
             initial_configuration
             abstract_state
             node
             (node_memory_state\<lparr>join_votes := insert voter (join_votes node_memory_state)\<rparr>)"
  using assms unfolding known_tip_def by (auto simp: Let_def intro: quorum_grow)

lemma no_wire_collision:
  assumes unique: "wire_unique messages"
  assumes fresh: "\<And>destination sender publication payload_value.
    Publish_Msg sender destination publication payload_value \<in> messages \<Longrightarrow>
    publication_position publication \<noteq> publication_position new_publication"
  assumes new: "\<And>message. message \<in> new_messages \<Longrightarrow> \<exists>destination sender. message = Publish_Msg
                                                                                      sender
                                                                                      destination
                                                                                      new_publication
                                                                                      new_value"
  shows "wire_unique (messages \<union> new_messages)"
  unfolding wire_unique_def
proof (intro allI impI)
  fix destination sender other_destination other_sender publication other_publication payload_value other_payload_value
  let ?messages = "messages \<union> new_messages"
  assume first: "Publish_Msg sender destination publication payload_value \<in> ?messages"
    and second: "Publish_Msg other_sender other_destination other_publication other_payload_value \<in> ?messages"
    and position: "publication_position publication = publication_position other_publication"
  from first new have first': "Publish_Msg sender destination publication payload_value \<in> messages
                               \<or> publication = new_publication \<and> payload_value = new_value" by auto
  from second new have second': "Publish_Msg
                                     other_sender
                                     other_destination
                                     other_publication
                                     other_payload_value \<in> messages
                                 \<or> other_publication = new_publication
                                   \<and> other_payload_value = new_value" by auto
  have uniq: "\<And>destination sender destination' sender' request request' value value'.
      Publish_Msg sender destination request value \<in> messages \<Longrightarrow> Publish_Msg
                                                                    sender'
                                                                    destination'
                                                                    request'
                                                                    value' \<in> messages \<Longrightarrow>
      publication_position request = publication_position request' \<Longrightarrow> request = request'
                                                                     \<and> value = value'"
    using unique unfolding wire_unique_def by blast
  show "publication = other_publication \<and> payload_value = other_payload_value"
  proof (cases "Publish_Msg sender destination publication payload_value \<in> messages")
    case old1: True
    show ?thesis
    proof (cases "Publish_Msg other_sender other_destination other_publication other_payload_value \<in> messages")
      case old2: True
      then show ?thesis using uniq[OF old1 old2 position] by simp
    next
      case False
      with second' have "other_publication = new_publication \<and> other_payload_value = new_value" by blast
      with fresh[OF old1] position show ?thesis by simp
    qed
  next
    case False
    with first' have n1: "publication = new_publication \<and> payload_value = new_value" by blast
    show ?thesis
    proof (cases "Publish_Msg other_sender other_destination other_publication other_payload_value \<in> messages")
      case old2: True
      with fresh[OF old2] position n1 show ?thesis by simp
    next
      case False
      with second' have "other_publication = new_publication \<and> other_payload_value = new_value" by blast
      with n1 show ?thesis by simp
    qed
  qed
qed

text \<open>
  The update of one node. \<open>new_state\<close> is a state that differs from \<open>state\<close> in the memory and the
  persisted state of node \<open>node\<close>, and in having more messages. The abstract state \<open>next_abstract_state\<close> follows
  \<open>abstract_state\<close>.
\<close>

lemma link_update:
  assumes old: "linked initial_configuration state abstract_state"
  assumes grown: "grows abstract_state next_abstract_state"
  assumes same: "\<And>other_node. other_node \<noteq> node \<Longrightarrow>
    java_memory new_state other_node = java_memory state other_node
    \<and> java_persisted_state new_state other_node = java_persisted_state state other_node"
  assumes linked_node: "node_role (java_memory new_state node) = Master_Eligible \<Longrightarrow>
    node_link initial_configuration next_abstract_state node (java_memory new_state node)"
  assumes frame: "\<And>other_node. other_node \<noteq> node \<Longrightarrow> node_frame
                                                       abstract_state
                                                       next_abstract_state
                                                       other_node"
  assumes on_disk_state: "node_role (java_memory new_state node) = Master_Eligible \<Longrightarrow>
    java_persisted_state new_state node = persisted_state_of (java_memory new_state node)"
  assumes replies: "node_role (java_memory new_state node) = Master_Eligible \<Longrightarrow>
    \<forall>voter\<in>publish_votes (java_memory new_state node).
      Response_Msg
          voter
          Master_Eligible
          (address_of new_state node)
          (last_published_position (java_memory new_state node))
        \<in> java_messages new_state"
  assumes mem_link: "node_role (java_memory new_state node) = Data_Only \<Longrightarrow>
    memory_link next_abstract_state node (java_memory new_state node)"
  assumes no_won: "node_role (java_memory new_state node) \<noteq> Master_Eligible \<Longrightarrow>
    \<not> election_won (java_memory new_state node)
    \<and> join_votes (java_memory new_state node) = {}
    \<and> publish_votes (java_memory new_state node) = {}"
  assumes persisted_state_link: "node_role (java_memory new_state node) \<noteq> Master_Eligible \<Longrightarrow>
    persisted_state_link
        initial_configuration
        next_abstract_state
        node
        (java_memory new_state node)
        (java_persisted_state new_state node)"
  assumes messages: "java_messages state \<subseteq> java_messages new_state"
  assumes news: "\<And>message. message \<in> java_messages new_state \<Longrightarrow> message \<notin> java_messages state \<Longrightarrow>
    wire_link next_abstract_state message"
  assumes unique: "wire_unique (java_messages new_state)"
  assumes lifecycle: "\<And>other_node. other_node \<noteq> node \<Longrightarrow> java_node new_state other_node = java_node state other_node"
  assumes alive: "\<not> java_decommissioned new_state node"
  shows "linked initial_configuration new_state next_abstract_state"
proof -
  have alive_other: "\<not> java_decommissioned new_state other_node \<Longrightarrow> \<not> java_decommissioned state other_node"
    if "other_node \<noteq> node" for other_node
    using lifecycle[OF that] by (simp add: java_decommissioned_def)
  have "\<not> java_decommissioned new_state other_node \<longrightarrow> node_role (java_memory new_state other_node) = Master_Eligible \<longrightarrow>
      node_link
          initial_configuration
          next_abstract_state
          other_node
          (java_memory new_state other_node)"
    for other_node
  proof (cases "other_node = node")
    case True
    then show ?thesis using linked_node by simp
  next
    case False
    then show ?thesis
      using node_link_frame[OF linkedD(1)[OF old, of other_node] grown] frame[of other_node] same[of other_node]
        alive_other[of other_node] by auto
  qed
  moreover have "\<not> java_decommissioned new_state leader \<longrightarrow> node_role (java_memory new_state leader) = Master_Eligible \<longrightarrow>
      voter \<in> publish_votes (java_memory new_state leader) \<longrightarrow>
      Response_Msg
          voter
          Master_Eligible
          (address_of new_state leader)
          (last_published_position (java_memory new_state leader))
        \<in> java_messages new_state" for voter leader
  proof (cases "leader = node")
    case True
    then show ?thesis using replies by simp
  next
    case False
    then show ?thesis
      using linkedD(2)[OF old, of leader voter] messages same[of leader] alive_other[of leader] by auto
  qed
  moreover have "\<not> java_decommissioned new_state other_node \<longrightarrow>
      node_role (java_memory new_state other_node) = Master_Eligible \<longrightarrow>
      java_persisted_state new_state other_node = persisted_state_of (java_memory new_state other_node)" for other_node
  proof (cases "other_node = node")
    case True
    then show ?thesis using on_disk_state by simp
  next
    case False
    then show ?thesis using linkedD(5)[OF old, of other_node] same[of other_node] alive_other[of other_node] by auto
  qed
  moreover have "\<not> java_decommissioned new_state other_node \<longrightarrow>
      node_role (java_memory new_state other_node) = Data_Only \<longrightarrow>
      memory_link next_abstract_state other_node (java_memory new_state other_node)"
    for other_node
  proof (cases "other_node = node")
    case True
    then show ?thesis using mem_link by simp
  next
    case False
    then show ?thesis
      using linkedD(6)[OF old, of other_node] memory_link_frame[OF _ grown frame[of other_node]]
        same[of other_node] alive_other[of other_node] by auto
  qed
  moreover have "\<not> java_decommissioned new_state other_node \<longrightarrow>
      node_role (java_memory new_state other_node) \<noteq> Master_Eligible \<longrightarrow>
      \<not> election_won (java_memory new_state other_node)
      \<and> join_votes (java_memory new_state other_node) = {}
      \<and> publish_votes (java_memory new_state other_node) = {}" for other_node
  proof (cases "other_node = node")
    case True
    then show ?thesis using no_won by simp
  next
    case False
    then show ?thesis
      using linkedD(7)[OF old, of other_node] linkedD(9)[OF old, of other_node] linkedD(10)[OF old, of other_node]
        same[of other_node] alive_other[of other_node] by auto
  qed
  moreover have "\<not> java_decommissioned new_state other_node \<longrightarrow>
      node_role (java_memory new_state other_node) \<noteq> Master_Eligible \<longrightarrow>
      persisted_state_link
          initial_configuration
          next_abstract_state
          other_node
          (java_memory new_state other_node)
          (java_persisted_state new_state other_node)"
    for other_node
  proof (cases "other_node = node")
    case True
    then show ?thesis using persisted_state_link by simp
  next
    case False
    then show ?thesis
      using linkedD(8)[OF old, of other_node] persisted_state_link_frame[OF _ grown frame[of other_node]]
        same[of other_node] alive_other[of other_node] by auto
  qed
  moreover have "wire_link next_abstract_state message" if "message \<in> java_messages new_state" for message
    using that news[of message] wire_frame[OF grown linkedD(3)[OF old, of message]] by blast
  ultimately show ?thesis using unique unfolding linked_def by blast
qed

lemma linked_initial:
  "linked initial_configuration java_initial (abstract_model.bootstrapped initial_configuration)"
  unfolding linked_def wire_unique_def
  by (simp add: java_initial_def java_memory_def java_persisted_state_def java_decommissioned_def unstarted_memory_def unstarted_persisted_state_def
      persisted_state_link_def persisted_state_catch_up_def persisted_state_configs_ok_def abstract_model.bootstrapped_def stale_config_def)

text \<open>
  \<open>java_put\<close> unfolded for a condition that fails, and one that holds.
\<close>

lemma java_put_rejected: "\<not> (java_running state node \<and> condition) \<Longrightarrow> java_put
                                                                        state
                                                                        node
                                                                        condition
                                                                        new_node_memory_state
                                                                        new_messages
                                                                    =
                                         state"
  unfolding java_put_def by (rule if_not_P)

lemma java_put_accepted:
  "java_running state node \<Longrightarrow> condition \<Longrightarrow> java_put
                                             state
                                             node
                                             condition
                                             new_node_memory_state
                                             new_messages
                                         =
    (java_set
         state
         node
         (if node_role new_node_memory_state = Master_Eligible then persisted_state_of new_node_memory_state else java_persisted_state state node)
         new_node_memory_state)
      \<lparr>java_messages := java_messages state \<union> new_messages\<rparr>"
  by (simp add: java_put_def)

section \<open>Simulation of each call\<close>

text \<open>
  Each simulation lemma, in the theories that import this one, shows that, from linked states, a call
  that respects the caller contract gives a Java state that is linked to the same abstract state or
  to one that follows it by one transition. A call that the class rejects changes nothing, and
  stutters.
\<close>

locale simulation =
  fixes initial_configuration :: config and state :: "java_state" and abstract_state :: abstract_state
  assumes boot: "initial_configuration \<noteq> {}"
  assumes reach: "abstract_model.abstract_reachable initial_configuration abstract_state"
  assumes link: "linked initial_configuration state abstract_state"

context simulation
begin

text \<open>
  A proof aid, which has no equivalent in Java: the update of one master-eligible node, which \<open>java_put\<close>
  writes through to the persisted state. It specialises \<open>link_update\<close> to a new in-memory state
  \<open>new_node_state\<close> for \<open>node\<close>, which has started and whose persisted state is \<open>persisted_state_of new_node_state\<close>, and to a new set of messages
  \<open>new_messages\<close>. \<open>next_abstract_state\<close> is the abstract state that the update is simulated by.
\<close>

lemma master_node_update:
  assumes grown: "grows abstract_state next_abstract_state"
  assumes master: "node_role new_node_state = Master_Eligible"
    "node_role (java_memory state node) = Master_Eligible"
  assumes node_linked: "node_link initial_configuration next_abstract_state node new_node_state"
  assumes frame: "\<And>other_node. other_node \<noteq> node \<Longrightarrow> node_frame
                                                       abstract_state
                                                       next_abstract_state
                                                       other_node"
  assumes replies: "\<forall>publish_voter\<in>publish_votes new_node_state.
    Response_Msg
        publish_voter
        Master_Eligible
        (address_of state node)
        (last_published_position new_node_state)
      \<in> new_messages"
  assumes messages: "java_messages state \<subseteq> new_messages"
  assumes news: "\<And>message. message \<in> new_messages \<Longrightarrow> message \<notin> java_messages state \<Longrightarrow>
    wire_link next_abstract_state message"
  assumes unique: "wire_unique new_messages"
  assumes same_ephemeral_id: "ephemeral_id new_node_state = ephemeral_id (java_memory state node)"
  shows "linked
             initial_configuration
             ((java_set state node (persisted_state_of new_node_state) new_node_state)\<lparr>java_messages := new_messages\<rparr>)
             next_abstract_state"
proof (rule link_update[OF link grown _ _ frame])
  show "\<And>other_node. other_node \<noteq> node \<Longrightarrow>
      java_memory ((java_set state node (persisted_state_of new_node_state) new_node_state)\<lparr>java_messages := new_messages\<rparr>) other_node
        = java_memory state other_node
      \<and> java_persisted_state ((java_set
                                   state
                                   node
                                   (persisted_state_of new_node_state)
                                   new_node_state)\<lparr>java_messages := new_messages\<rparr>) other_node
        =
         java_persisted_state state other_node"
    by simp
  show "node_role (java_memory ((java_set
                                     state
                                     node
                                     (persisted_state_of new_node_state)
                                     new_node_state)\<lparr>java_messages := new_messages\<rparr>) node)
        =
         Master_Eligible \<Longrightarrow>
        node_link
            initial_configuration
            next_abstract_state
            node
            (java_memory ((java_set state node (persisted_state_of new_node_state) new_node_state)\<lparr>java_messages := new_messages\<rparr>) node)"
    using node_linked master(1) by simp
qed (use master replies messages news unique same_ephemeral_id in \<open>simp_all\<close>)

text \<open>
  A publication history that was published in the current term of an active leader was published
  by that leader, and is an ancestor of the history that the leader is currently extending.
\<close>

lemma current_publication_ancestor:
  assumes active: "abstract_model.active_leader abstract_state node"
  assumes published: "history \<in> publications_sent abstract_state"
  assumes same_term: "term_of_tip_of history = current_term_of abstract_state node"
  shows "owner_of_tip_of history = node"
    "ancestor_of history (abstract_model.current_published_history abstract_state node)"
proof -
  obtain owner_election leader_election where votes:
    "elections_won abstract_state (owner_of_tip_of history, current_term_of abstract_state node) = Some owner_election"
    "elections_won abstract_state (node, current_term_of abstract_state node) = Some leader_election"
    using single_state.published_after_election[OF single_state.published_after_election_invariant[OF reach] published] active same_term
    unfolding abstract_model.active_leader_def by auto
  show "owner_of_tip_of history = node"
    by (rule single_state.one_election_candidate_per_term[OF reach votes])
  with single_state.published_ancestor_of_last_published[OF single_state.finite_publications_invariant[OF reach] single_state.published_chain_invariant[OF reach] single_state.published_after_election_invariant[OF reach] published] same_term
  show "ancestor_of history (abstract_model.current_published_history abstract_state node)" by simp
qed

text \<open>
  A leader that is still extending the history that it accepted before it won its election, which
  ends in an earlier term, has published nothing in its current term.
\<close>

lemma older_tip_impossible:
  assumes active: "abstract_model.active_leader abstract_state node"
  assumes published: "history \<in> publications_sent abstract_state"
  assumes same_term: "term_of_tip_of history = current_term_of abstract_state node"
  assumes older: "term_of_tip_of (abstract_model.current_published_history abstract_state node)
                  < current_term_of abstract_state node"
  assumes base: "abstract_model.current_published_history abstract_state node
                 = publications_accepted abstract_state node"
  shows False
proof -
  have member: "abstract_model.current_published_history abstract_state node
                \<in> insert [] (publications_sent abstract_state)"
    using base single_state.accepted_history_published[OF single_state.accepted_history_published_invariant[OF reach], of node] by simp
  have "position_of_tip_of history
        \<le> position_of_tip_of (abstract_model.current_published_history abstract_state node)"
    using single_state.ancestor_of_sent[OF single_state.publications_parent_closed_invariant[OF reach]
        single_state.published_positions_advance_invariant[OF reach] member
        current_publication_ancestor(2)[OF active published same_term]] by auto
  from position_term_mono[OF this] older same_term
  show False by simp
qed

end

end
