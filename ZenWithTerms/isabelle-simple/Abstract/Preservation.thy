theory Preservation
  imports Invariants
begin

section \<open>Preservation of the invariants\<close>

text \<open>
  Each transition changes only some of the fields of \<open>abstract_state\<close>, so it can only affect the clauses that
  mention them. The lemmas below re-establish those clauses, and \<open>dynamic_invariants\<close> assembles the
  invariants of the next state from them. A lemma that re-establishes a clause assumes only that clause, and the
  facts about the transition that the new state needs.

  The lemmas about a transition are proved in a locale that fixes the state before the transition (\<open>old_state\<close>), the
  state after it (\<open>new_state\<close>) and the arguments of the transition, and assumes the guard of the transition. The
  clauses of the two states come from two instances of \<open>single_state\<close>, named \<open>old\<close> and \<open>new\<close>, so
  \<open>old.accepted_term_current\<close> is the clause for \<open>old_state\<close> and \<open>new.accepted_term_current\<close> is the clause for \<open>new_state\<close>.
\<close>

locale transition_step = abstract_model +
  fixes old_state :: abstract_state
  fixes new_state :: abstract_state

sublocale transition_step \<subseteq> old: single_state initial_configuration old_state
  by unfold_locales

sublocale transition_step \<subseteq> new: single_state initial_configuration new_state
  by unfold_locales

subsection \<open>Starting a join\<close>

text \<open>
  \<open>start_join\<close> changes \<open>current_term_of\<close> and \<open>joins_sent\<close>.
\<close>

locale start_join_step = transition_step +
  fixes node :: node
  fixes candidate :: node
  fixes vote_term :: nat
  assumes newer: "current_term_of old_state node < vote_term"
  defines new_state_def: "new_state \<equiv> old_state\<lparr>
    current_term_of := (current_term_of old_state)(node := vote_term),
    joins_sent      := insert (node,candidate,vote_term,position_of_tip_of (publications_accepted old_state node)) (joins_sent old_state)
  \<rparr>"

context start_join_step
begin

text \<open>
  The join that the transition sends: \<open>node\<close> joins \<open>candidate\<close> for \<open>vote_term\<close>, carrying the position of its accepted
  history.
\<close>

abbreviation new_join :: "node \<times> node \<times> nat \<times> position" where
  "new_join \<equiv> (node,candidate,vote_term,position_of_tip_of (publications_accepted old_state node))"

lemma current_term_of_next: "current_term_of new_state = (current_term_of old_state)(node := vote_term)"
  by (simp add: new_state_def)

lemma current_term_of_node[simp]: "current_term_of new_state node = vote_term"
  by (simp add: current_term_of_next)

lemma current_term_of_other[simp]: "other_node \<noteq> node \<Longrightarrow> current_term_of new_state other_node = current_term_of old_state other_node"
  by (simp add: current_term_of_next)

lemma joins_sent_next[simp]: "joins_sent new_state = insert new_join (joins_sent old_state)"
  by (simp add: new_state_def)

lemma unchanged_by_start_join[simp]:
  "elections_won new_state = elections_won old_state"
  "publications_sent new_state = publications_sent old_state"
  "publications_accepted new_state = publications_accepted old_state"
  "last_committed_configuration_of new_state = last_committed_configuration_of old_state"
  "publish_responses_sent new_state = publish_responses_sent old_state"
  "publications_committed new_state = publications_committed old_state"
  "last_published_history_of new_state key = last_published_history_of old_state key"
  by (simp_all add: new_state_def)

lemma term_mono: "current_term_of old_state other_node \<le> current_term_of new_state other_node"
  using newer by (cases "other_node = node") simp_all

lemma no_prior_join:
  assumes "old.join_term_current"
  shows "(node,other_candidate,vote_term,join_position) \<notin> joins_sent old_state"
  using newer old.join_term_current[OF assms, of node other_candidate vote_term join_position] by auto

text \<open>
  Of the clauses of \<open>messages_ok\<close>, \<open>accepted_history_published\<close>, \<open>committed_configuration_effective\<close> and
  \<open>response_position_accepted\<close> mention neither \<open>current_term_of\<close> nor \<open>joins_sent\<close>, so they are unchanged. The
  others are re-established by the lemmas below. The node's term only increases, so the clauses that bound things by
  a term survive. The new join is for a term that the node has not joined, which follows from the bound on the
  terms of its joins, and it carries the position of what the node has accepted, which covers every response that
  it has sent.
\<close>

lemma accepted_term_current_start_join:
  assumes ok: "old.accepted_term_current"
  shows "new.accepted_term_current"
proof (unfold new.accepted_term_current_def, intro allI)
  fix other_node
  show "term_of_tip_of (publications_accepted new_state other_node) \<le> current_term_of new_state other_node"
    using order_trans[OF old.accepted_term_current[OF ok, of other_node] term_mono] by simp
qed

lemma join_term_current_start_join:
  assumes ok: "old.join_term_current"
  shows "new.join_term_current"
  using ok term_mono unfolding old.join_term_current_def new.join_term_current_def by (fastforce intro: order_trans)

lemma join_position_covers_responses_start_join:
  assumes ok: "old.join_position_covers_responses"
  assumes responses: "old.response_position_accepted"
  shows "new.join_position_covers_responses"
proof (unfold new.join_position_covers_responses_def, intro allI impI)
  fix voter other_candidate join_term other_position publication_history
  assume "(voter,other_candidate,join_term,other_position) \<in> joins_sent new_state
          \<and> (voter,publication_history) \<in> publish_responses_sent new_state
          \<and> term_of_tip_of publication_history < join_term"
  then show "position_of_tip_of publication_history \<le> other_position"
    using old.join_position_covers_responses[OF ok, of voter other_candidate join_term other_position publication_history]
      old.response_position_accepted[OF responses, of voter publication_history] by auto
qed

lemma join_one_candidate_per_term_start_join:
  assumes ok: "old.join_one_candidate_per_term"
  assumes current: "old.join_term_current"
  shows "new.join_one_candidate_per_term"
proof -
  have same_candidate: "\<And>voter first_candidate second_candidate join_term first_position second_position.
      (voter,first_candidate,join_term,first_position) \<in> joins_sent old_state \<Longrightarrow>
      (voter,second_candidate,join_term,second_position) \<in> joins_sent old_state \<Longrightarrow> first_candidate = second_candidate"
    using ok unfolding old.join_one_candidate_per_term_def by blast
  show ?thesis
  proof (unfold new.join_one_candidate_per_term_def, intro allI impI)
    fix voter first_candidate second_candidate join_term first_position second_position
    assume h: "(voter,first_candidate,join_term,first_position) \<in> joins_sent new_state
               \<and> (voter,second_candidate,join_term,second_position) \<in> joins_sent new_state"
    then have "(voter,first_candidate,join_term,first_position) \<in> insert new_join (joins_sent old_state)"
      "(voter,second_candidate,join_term,second_position) \<in> insert new_join (joins_sent old_state)"
      by simp_all
    then show "first_candidate = second_candidate"
      using same_candidate no_prior_join[OF current] by blast
  qed
qed

lemma election_term_positive_start_join:
  assumes ok: "old.election_term_positive"
  shows "new.election_term_positive"
proof (unfold new.election_term_positive_def, intro allI impI)
  fix other_node other_term
  assume "elections_won new_state (other_node,other_term) \<noteq> None"
  then have "0 < current_term_of old_state other_node" using old.election_term_positive[OF ok, of other_node other_term] by simp
  then show "0 < current_term_of new_state other_node" using term_mono[of other_node] by linarith
qed

text \<open>
  A \<open>start_join\<close> adds a join, so it can only add voters that joined. Of the clauses of \<open>leadership_ok\<close>, two
  mention \<open>joins_sent\<close>: \<open>election_votes_fresh\<close> and \<open>published_voted_quorum\<close>.
\<close>

lemma election_votes_fresh_start_join:
  assumes ok: "old.election_votes_fresh"
  shows "new.election_votes_fresh"
  using ok unfolding old.election_votes_fresh_def new.election_votes_fresh_def fresh_votes_def by force

lemma published_voted_quorum_start_join:
  assumes ok: "old.published_voted_quorum"
  shows "new.published_voted_quorum"
proof (unfold new.published_voted_quorum_def, intro ballI)
  fix publication_history
  assume "publication_history \<in> publications_sent new_state"
  then have sent: "publication_history \<in> publications_sent old_state" by simp
  show "\<exists>voters. quorum (config_of_tip_of publication_history) voters
                 \<and> voted
                       new_state
                       (owner_of_tip_of publication_history)
                       (term_of_tip_of publication_history)
                       voters"
    using old.published_voted_quorum[OF ok sent] unfolding voted_def by force
qed

end

subsection \<open>Winning an election\<close>

text \<open>
  \<open>win_election\<close> changes \<open>elections_won\<close>.
\<close>

context single_state
begin

text \<open>
  Two voters sets that are quorums of the same configuration intersect, so if each set joined a candidate in one term,
  and a voter joins only one candidate in each term, the two candidates are the same.
\<close>

lemma same_config_vote:
  assumes one_candidate: "join_one_candidate_per_term"
  assumes quorum_fact: "quorum new_configuration voters" "quorum new_configuration other_voters"
  assumes votes: "voted current_state candidate vote_term voters" "voted
                                                                       current_state
                                                                       other_candidate
                                                                       vote_term
                                                                       other_voters"
  shows "candidate = other_candidate"
proof -
  obtain node where "node \<in> voters" "node \<in> other_voters" using quorum_intersects[OF quorum_fact] by blast
  with votes obtain join_position other_join_position where "(node,candidate,vote_term,join_position) \<in> joins_sent current_state"
    "(node,other_candidate,vote_term,other_join_position) \<in> joins_sent current_state"
    unfolding voted_def by blast
  then show ?thesis by (rule join_one_candidate_per_term[OF one_candidate])
qed

end

locale win_election_step = transition_step +
  fixes candidate :: node
  fixes voters :: "node set"
  assumes started: "0 < current_term_of old_state candidate"
  assumes none: "elections_won old_state (candidate,current_term_of old_state candidate) = None"
  assumes committed_quorum: "quorum (last_committed_configuration_of old_state candidate) voters"
  assumes accepted_quorum: "quorum (config_of_tip_of (publications_accepted old_state candidate)) voters"
  assumes fresh: "fresh_votes
                      old_state
                      candidate
                      (current_term_of old_state candidate)
                      (publications_accepted old_state candidate)
                      voters"
  defines new_state_def: "new_state \<equiv> old_state\<lparr>
    elections_won := (elections_won old_state)((candidate,current_term_of old_state candidate) :=
      Some \<lparr>
        election_votes                   = voters,
        election_last_accepted_history   = publications_accepted old_state candidate,
        election_committed_configuration = last_committed_configuration_of old_state candidate
      \<rparr>)
  \<rparr>"

context win_election_step
begin

lemma elections_won_next[simp]:
  "elections_won new_state (other_node,other_term) =
    (if (other_node,other_term) = (candidate,current_term_of old_state candidate)
     then Some \<lparr>
       election_votes                   = voters,
       election_last_accepted_history   = publications_accepted old_state candidate,
       election_committed_configuration = last_committed_configuration_of old_state candidate
     \<rparr>
     else elections_won old_state (other_node,other_term))"
  by (simp add: new_state_def)

lemma unchanged_by_win[simp]:
  "current_term_of new_state = current_term_of old_state"
  "joins_sent new_state = joins_sent old_state"
  "publications_sent new_state = publications_sent old_state"
  "publications_accepted new_state = publications_accepted old_state"
  "last_committed_configuration_of new_state = last_committed_configuration_of old_state"
  "publish_responses_sent new_state = publish_responses_sent old_state"
  "publications_committed new_state = publications_committed old_state"
  by (simp_all add: new_state_def)

text \<open>
  The new leader's accepted history ends in an earlier term than the one that it has just won. Otherwise some
  publication of the term would have been made already, by the owner of that history, and its voters, who joined
  the owner, would be a quorum that intersects the voters of the new election, which joined the candidate. A voter
  joins only one candidate in each term, so the candidate is the owner, and has already won the term.
\<close>

lemma new_election_base:
  assumes accepted_published: "old.accepted_history_published"
  assumes accepted_current: "old.accepted_term_current"
  assumes one_candidate: "old.join_one_candidate_per_term"
  assumes voted_quorum: "old.published_voted_quorum"
  assumes elected: "old.published_after_election"
  shows "term_of_tip_of (publications_accepted old_state candidate) < current_term_of old_state candidate"
proof (rule ccontr)
  let ?publication_history = "publications_accepted old_state candidate"
  let ?vote_term = "current_term_of old_state candidate"
  assume "\<not> term_of_tip_of ?publication_history < ?vote_term"
  then have eq: "term_of_tip_of ?publication_history = ?vote_term" using old.accepted_term_current[OF accepted_current, of candidate] by simp
  have pub: "?publication_history \<in> publications_sent old_state" using old.accepted_history_published[OF accepted_published, of candidate] started eq by auto
  obtain other_voters where "quorum (config_of_tip_of ?publication_history) other_voters" "voted old_state (owner_of_tip_of ?publication_history) ?vote_term other_voters"
    using old.published_voted_quorum[OF voted_quorum pub] eq by auto
  then have "candidate = owner_of_tip_of ?publication_history" by (rule old.same_config_vote[OF one_candidate accepted_quorum _ fresh_votes_voted[OF fresh]])
  with old.published_after_election[OF elected pub] eq none
  show False by auto
qed

text \<open>
  Of the clauses of \<open>messages_ok\<close>, \<open>election_term_positive\<close> is the only one that mentions \<open>elections_won\<close>.
\<close>

lemma election_term_positive_win:
  assumes ok: "old.election_term_positive"
  shows "new.election_term_positive"
proof (unfold new.election_term_positive_def, intro allI impI)
  fix other_node other_term
  assume that: "elections_won new_state (other_node,other_term) \<noteq> None"
  show "0 < current_term_of new_state other_node"
  proof (cases "(other_node,other_term) = (candidate,current_term_of old_state candidate)")
    case True
    then show ?thesis using started by simp
  next
    case False
    have "elections_won old_state (other_node,other_term) \<noteq> None" using that False by (auto split: if_splits)
    then show ?thesis using old.election_term_positive[OF ok] by simp
  qed
qed

text \<open>
  Winning an election records one new election and changes nothing else. Of the clauses of \<open>leadership_ok\<close>, the
  six about elections and \<open>published_after_election\<close> mention \<open>elections_won\<close>. For each, the old clause covers the
  old elections and the new election needs a fact of its own, which is what the extra hypothesis of each lemma
  provides. The other clauses (\<open>finite_publications\<close>, \<open>published_voted_quorum\<close> and \<open>published_chain\<close>) do not
  mention \<open>elections_won\<close> and are unchanged.
\<close>

lemma election_history_published_win:
  assumes ok: "old.election_history_published"
  assumes accepted: "old.accepted_history_published"
  shows "new.election_history_published"
  using ok accepted unfolding old.election_history_published_def new.election_history_published_def old.accepted_history_published_def
  by (auto split: if_splits)

lemma election_history_older_win:
  assumes ok: "old.election_history_older"
  assumes base: "term_of_tip_of (publications_accepted old_state candidate) < current_term_of old_state candidate"
  shows "new.election_history_older"
  using ok base unfolding old.election_history_older_def new.election_history_older_def by (auto split: if_splits)

lemma election_committed_configuration_effective_win:
  assumes ok: "old.election_committed_configuration_effective"
  assumes effective: "old.committed_configuration_effective"
  shows "new.election_committed_configuration_effective"
  using ok effective
  unfolding old.election_committed_configuration_effective_def new.election_committed_configuration_effective_def
    old.committed_configuration_effective_def
  by (auto split: if_splits)

lemma election_votes_committed_quorum_win:
  assumes ok: "old.election_votes_committed_quorum"
  shows "new.election_votes_committed_quorum"
  using ok committed_quorum unfolding old.election_votes_committed_quorum_def new.election_votes_committed_quorum_def
  by (auto split: if_splits)

lemma election_votes_accepted_quorum_win:
  assumes ok: "old.election_votes_accepted_quorum"
  shows "new.election_votes_accepted_quorum"
  using ok accepted_quorum unfolding old.election_votes_accepted_quorum_def new.election_votes_accepted_quorum_def
  by (auto split: if_splits)

lemma election_votes_fresh_win:
  assumes ok: "old.election_votes_fresh"
  shows "new.election_votes_fresh"
  using ok fresh unfolding old.election_votes_fresh_def new.election_votes_fresh_def fresh_votes_def by (auto split: if_splits)

lemma published_after_election_win:
  assumes ok: "old.published_after_election"
  shows "new.published_after_election"
proof (unfold new.published_after_election_def, intro ballI)
  fix publication_history
  assume "publication_history \<in> publications_sent new_state"
  then have "publication_history \<in> publications_sent old_state" by simp
  from old.published_after_election[OF ok this] obtain election where
    old: "elections_won old_state (owner_of_tip_of publication_history,term_of_tip_of publication_history) = Some election"
    "ancestor_of (election_last_accepted_history election) publication_history" by blast
  then have "(owner_of_tip_of publication_history,term_of_tip_of publication_history) \<noteq> (candidate,current_term_of old_state candidate)" using none by auto
  then show "\<exists>election. elections_won new_state (owner_of_tip_of publication_history,term_of_tip_of publication_history) = Some election
                        \<and> ancestor_of (election_last_accepted_history election) publication_history"
    using old by auto
qed

end

subsection \<open>Publishing\<close>

text \<open>
  \<open>publish\<close> changes \<open>publications_sent\<close>. Of the clauses of \<open>messages_ok\<close> it affects only
  \<open>accepted_history_published\<close>, which can only gain histories, so that needs no lemma.
\<close>

locale publish_step = transition_step +
  fixes leader :: node
  fixes version :: nat
  fixes new_configuration :: config
  fixes voters :: "node set"
  fixes new_publication :: publication
  fixes publication_history :: publication_history
  assumes active: "active_leader old_state leader"
  assumes tip: "last_published_history_of old_state (leader,current_term_of old_state leader) = publications_accepted old_state leader"
  assumes inc: "position_version (position_of_tip_of (publications_accepted old_state leader)) < version"
  assumes guard: "new_configuration \<noteq> config_of_tip_of (publications_accepted old_state leader) \<longrightarrow>
      last_committed_configuration_of old_state leader = config_of_tip_of (publications_accepted old_state leader)"
  assumes quorum: "quorum new_configuration voters"
  assumes fresh: "fresh_votes
                      old_state
                      leader
                      (current_term_of old_state leader)
                      (publications_accepted old_state leader)
                      voters"
  defines new_publication_def: "new_publication \<equiv> \<lparr>
    publication_position        = \<lparr>
      position_term    = current_term_of old_state leader,
      position_version = version
    \<rparr>,
    publication_owner           = leader,
    publication_config          = new_configuration,
    publication_previous_config = last_committed_configuration_of old_state leader
  \<rparr>"
  defines publication_history_def: "publication_history \<equiv> new_publication # publications_accepted old_state leader"
  defines new_state_def: "new_state \<equiv> old_state\<lparr>publications_sent := insert publication_history (publications_sent old_state)\<rparr>"

context publish_step
begin

lemma publications_sent_next[simp]: "publications_sent new_state = insert publication_history (publications_sent old_state)"
  by (simp add: new_state_def)

lemma unchanged_by_publish[simp]:
  "current_term_of new_state = current_term_of old_state"
  "joins_sent new_state = joins_sent old_state"
  "elections_won new_state = elections_won old_state"
  "publications_accepted new_state = publications_accepted old_state"
  "last_committed_configuration_of new_state = last_committed_configuration_of old_state"
  "publish_responses_sent new_state = publish_responses_sent old_state"
  "publications_committed new_state = publications_committed old_state"
  by (simp_all add: new_state_def)

lemma published_meta: "owner_of_tip_of publication_history = leader"
  "term_of_tip_of publication_history = current_term_of old_state leader"
  "config_of_tip_of publication_history = new_configuration"
  by (simp_all add: publication_history_def new_publication_def)

lemma extends:
  "ancestor_of earlier_history (last_published_history_of old_state (leader,current_term_of old_state leader)) \<Longrightarrow>
    ancestor_of earlier_history publication_history"
  using tip by (simp add: publication_history_def suffix_Cons)

text \<open>
  Of the clauses of \<open>publications_ok\<close>, \<open>finite_publications\<close> (see below), \<open>committed_published\<close> and
  \<open>committed_acknowledged\<close> only need the new history to be added or nothing to change. The others need the new
  publication to be a valid extension of the leader's accepted history. That follows from the guard of the transition and
  from the clauses of \<open>messages_ok\<close> that relate the leader's accepted history to its term and its committed
  configuration.
\<close>

lemma empty_history_unpublished_publish:
  assumes ok: "old.empty_history_unpublished"
  shows "new.empty_history_unpublished"
  using ok unfolding old.empty_history_unpublished_def new.empty_history_unpublished_def
  by (simp add: publication_history_def)

lemma publications_parent_closed_publish:
  assumes ok: "old.publications_parent_closed"
  assumes accepted: "old.accepted_history_published"
  shows "new.publications_parent_closed"
proof (unfold new.publications_parent_closed_def parent_closed_def, intro allI impI)
  fix parent request
  assume "request # parent \<in> publications_sent new_state"
  then have "request # parent = publication_history
             \<or> request # parent \<in> publications_sent old_state" by simp
  then show "parent \<in> insert [] (publications_sent new_state)"
  proof
    assume "request # parent = publication_history"
    then have "parent = publications_accepted old_state leader" by (simp add: publication_history_def)
    then show ?thesis using old.accepted_history_published[OF accepted, of leader] by auto
  next
    assume "request # parent \<in> publications_sent old_state"
    then show ?thesis using ok unfolding old.publications_parent_closed_def parent_closed_def by auto
  qed
qed

lemma published_positions_advance_publish:
  assumes ok: "old.published_positions_advance"
  assumes accepted_current: "old.accepted_term_current"
  shows "new.published_positions_advance"
proof (unfold new.published_positions_advance_def, intro allI impI)
  fix parent request
  assume "request # parent \<in> publications_sent new_state"
  then have "request # parent = publication_history
             \<or> request # parent \<in> publications_sent old_state" by simp
  then show "edge_advances_position parent request"
  proof
    assume "request # parent = publication_history"
    then have "parent = publications_accepted old_state leader \<and> request = new_publication" by (simp add: publication_history_def)
    then show ?thesis using old.accepted_term_current[OF accepted_current, of leader] inc
      unfolding edge_advances_position_def new_publication_def by simp
  next
    assume "request # parent \<in> publications_sent old_state"
    then show ?thesis using old.published_positions_advance[OF ok] by blast
  qed
qed

lemma published_terms_positive_publish:
  assumes ok: "old.published_terms_positive"
  assumes positive: "old.election_term_positive"
  shows "new.published_terms_positive"
proof (unfold new.published_terms_positive_def, intro allI impI)
  fix parent request
  assume "request # parent \<in> publications_sent new_state"
  then have "request # parent = publication_history
             \<or> request # parent \<in> publications_sent old_state" by simp
  then show "edge_term_positive request"
  proof
    assume "request # parent = publication_history"
    then have "request = new_publication" by (simp add: publication_history_def)
    moreover have "0 < current_term_of old_state leader"
      using active old.election_term_positive[OF positive] unfolding active_leader_def by blast
    ultimately show ?thesis unfolding edge_term_positive_def new_publication_def by simp
  next
    assume "request # parent \<in> publications_sent old_state"
    then show ?thesis using old.published_terms_positive[OF ok] by blast
  qed
qed

lemma published_configurations_handed_over_publish:
  assumes ok: "old.published_configurations_handed_over"
  assumes effective: "old.committed_configuration_effective"
  shows "new.published_configurations_handed_over"
proof (unfold new.published_configurations_handed_over_def, intro allI impI)
  fix parent request
  assume "request # parent \<in> publications_sent new_state"
  then have "request # parent = publication_history
             \<or> request # parent \<in> publications_sent old_state" by simp
  then show "edge_hands_over_configuration (publications_committed new_state) parent request"
  proof
    assume "request # parent = publication_history"
    then have "parent = publications_accepted old_state leader \<and> request = new_publication" by (simp add: publication_history_def)
    then show ?thesis
      using old.committed_configuration_effective[OF effective, of leader] guard
      unfolding edge_hands_over_configuration_def new_publication_def by simp
  next
    assume "request # parent \<in> publications_sent old_state"
    then show ?thesis using old.published_configurations_handed_over[OF ok] by simp
  qed
qed

lemma committed_published_publish:
  assumes ok: "old.committed_published"
  shows "new.committed_published"
  using ok unfolding old.committed_published_def new.committed_published_def by auto

lemma committed_acknowledged_publish:
  assumes ok: "old.committed_acknowledged"
  shows "new.committed_acknowledged"
proof (unfold new.committed_acknowledged_def, intro ballI)
  fix history
  assume "history \<in> publications_committed new_state"
  then have committed: "history \<in> publications_committed old_state" by simp
  show "acknowledged_by_joint_quorum new_state history"
    using old.committed_acknowledged[OF ok committed] unfolding acknowledged_by_joint_quorum_def by simp
qed

text \<open>
  Publishing adds one history to \<open>publications_sent\<close>. Of the clauses of \<open>leadership_ok\<close>, five mention it:
  \<open>election_history_published\<close> and \<open>finite_publications\<close>, which only need the new history to be added,
  and \<open>published_chain\<close>, \<open>published_after_election\<close> and \<open>published_voted_quorum\<close>, which need the new
  history to extend what its owner was already extending, to follow its owner's election, and to have a quorum of
  voters. The other clauses do not mention \<open>publications_sent\<close> and are unchanged.
\<close>

lemma election_history_published_publish:
  assumes ok: "old.election_history_published"
  shows "new.election_history_published"
  using ok unfolding old.election_history_published_def new.election_history_published_def by auto

lemma finite_publications_publish:
  assumes ok: "old.finite_publications"
  shows "new.finite_publications"
  using ok unfolding old.finite_publications_def new.finite_publications_def by simp

lemma published_chain_publish:
  assumes finite: "old.finite_publications"
  assumes chain: "old.published_chain"
  assumes elected: "old.published_after_election"
  shows "new.published_chain"
proof -
  have newest: "\<forall>other\<in>publications_sent old_state.
      owner_of_tip_of other = owner_of_tip_of publication_history
      \<and> term_of_tip_of other = term_of_tip_of publication_history \<longrightarrow>
      ancestor_of other publication_history"
  proof (intro ballI impI)
    fix other assume other_published: "other \<in> publications_sent old_state" and "owner_of_tip_of other = owner_of_tip_of publication_history
                                                                                 \<and> term_of_tip_of other = term_of_tip_of publication_history"
    then have "other \<in> published_by old_state leader (current_term_of old_state leader)"
      using published_meta unfolding published_by_def by simp
    from extends[OF old.last_published_history_publication(2)[OF finite chain elected this]]
    show "ancestor_of other publication_history" using tip by simp
  qed
  show ?thesis using chain newest unfolding old.published_chain_def new.published_chain_def by (auto simp del: split_paired_All)
qed

lemma published_after_election_publish:
  assumes finite: "old.finite_publications"
  assumes chain: "old.published_chain"
  assumes elected: "old.published_after_election"
  shows "new.published_after_election"
proof -
  obtain election where election_fact: "elections_won old_state (leader,current_term_of old_state leader) = Some election"
    using active unfolding active_leader_def by auto
  have base: "ancestor_of (election_last_accepted_history election) publication_history"
    by (rule extends[OF old.election_ancestor_of_last_published[OF finite chain elected election_fact]])
  show ?thesis using elected election_fact base published_meta
    unfolding old.published_after_election_def new.published_after_election_def by auto
qed

lemma published_voted_quorum_publish:
  assumes ok: "old.published_voted_quorum"
  shows "new.published_voted_quorum"
proof -
  have new_votes: "\<exists>other_voters. quorum (config_of_tip_of publication_history) other_voters
                                  \<and> voted
                                        old_state
                                        (owner_of_tip_of publication_history)
                                        (term_of_tip_of publication_history)
                                        other_voters"
    by (rule exI[of _ voters]) (simp add: published_meta quorum fresh_votes_voted[OF fresh])
  show ?thesis using ok new_votes unfolding old.published_voted_quorum_def new.published_voted_quorum_def voted_def by auto
qed

end

subsection \<open>Accepting a publication\<close>

text \<open>
  \<open>accept\<close> changes \<open>publications_accepted\<close>, \<open>last_committed_configuration_of\<close> and
  \<open>publish_responses_sent\<close>. It changes no clause of \<open>leadership_ok\<close>.
\<close>

locale accept_step = transition_step +
  fixes node :: node
  fixes publication_history :: publication_history
  assumes pub: "publication_history \<in> publications_sent old_state"
  assumes cur: "term_of_tip_of publication_history = current_term_of old_state node"
  assumes position: "position_of_tip_of (publications_accepted old_state node) < position_of_tip_of publication_history"
  defines new_state_def: "new_state \<equiv> old_state\<lparr>
    publications_accepted           := (publications_accepted old_state)(node := publication_history),
    last_committed_configuration_of := (last_committed_configuration_of old_state)(node := previous_config_of_tip_of publication_history),
    publish_responses_sent          := insert (node,publication_history) (publish_responses_sent old_state)
  \<rparr>"

context accept_step
begin

lemma unchanged_by_accept[simp]:
  "current_term_of new_state = current_term_of old_state"
  "joins_sent new_state = joins_sent old_state"
  "elections_won new_state = elections_won old_state"
  "publications_sent new_state = publications_sent old_state"
  "publications_committed new_state = publications_committed old_state"
  "last_published_history_of new_state key = last_published_history_of old_state key"
  by (simp_all add: new_state_def)

lemma changed_by_accept[simp]:
  "publications_accepted new_state = (publications_accepted old_state)(node := publication_history)"
  "last_committed_configuration_of new_state = (last_committed_configuration_of old_state)(node := previous_config_of_tip_of publication_history)"
  "publish_responses_sent new_state = insert (node,publication_history) (publish_responses_sent old_state)"
  by (simp_all add: new_state_def)

text \<open>
  Of the clauses of \<open>messages_ok\<close>, \<open>join_term_current\<close>, \<open>join_one_candidate_per_term\<close> and
  \<open>election_term_positive\<close> mention none of the fields that the transition changes, so they are unchanged. The others
  are re-established by the lemmas below. The node now has accepted a published history of its current term, and every
  response that it sent before was for a history at an earlier position. A join that its voter sent for a later term would
  contradict the term of the accepted history, which is the current one, so no join needs the new response to be covered.
\<close>

lemma accepted_history_published_accept:
  assumes ok: "old.accepted_history_published"
  shows "new.accepted_history_published"
proof (unfold new.accepted_history_published_def, intro allI)
  fix other_node
  show "publications_accepted new_state other_node \<in> insert [] (publications_sent new_state)"
    using old.accepted_history_published[OF ok, of other_node] pub by (cases "other_node = node") simp_all
qed

lemma accepted_term_current_accept:
  assumes ok: "old.accepted_term_current"
  shows "new.accepted_term_current"
proof (unfold new.accepted_term_current_def, intro allI)
  fix other_node
  show "term_of_tip_of (publications_accepted new_state other_node) \<le> current_term_of new_state other_node"
    using old.accepted_term_current[OF ok, of other_node] cur by (cases "other_node = node") simp_all
qed

lemma committed_configuration_effective_accept:
  assumes ok: "old.committed_configuration_effective"
  shows "new.committed_configuration_effective"
proof (unfold new.committed_configuration_effective_def, intro allI)
  fix other_node
  show "effective_config
            (publications_committed new_state)
            (publications_accepted new_state other_node)
            (last_committed_configuration_of new_state other_node)"
    using old.committed_configuration_effective[OF ok, of other_node] by (cases "other_node = node") (simp_all add: effective_config_def)
qed

lemma response_position_accepted_accept:
  assumes ok: "old.response_position_accepted"
  shows "new.response_position_accepted"
proof (unfold new.response_position_accepted_def, intro allI impI)
  fix other_node history
  assume "(other_node,history) \<in> publish_responses_sent new_state"
  then have "(other_node,history) = (node,publication_history)
             \<or> (other_node,history) \<in> publish_responses_sent old_state" by simp
  then show "position_of_tip_of history \<le> position_of_tip_of (publications_accepted new_state other_node)"
  proof
    assume "(other_node,history) = (node,publication_history)"
    then show ?thesis by simp
  next
    assume "(other_node,history) \<in> publish_responses_sent old_state"
    from old.response_position_accepted[OF ok this] position
    show ?thesis by (cases "other_node = node") (auto intro: order_trans less_imp_le)
  qed
qed

lemma join_position_covers_responses_accept:
  assumes ok: "old.join_position_covers_responses"
  assumes current: "old.join_term_current"
  shows "new.join_position_covers_responses"
proof (unfold new.join_position_covers_responses_def, intro allI impI)
  fix voter other_candidate join_term other_position history
  assume h: "(voter,other_candidate,join_term,other_position) \<in> joins_sent new_state
             \<and> (voter,history) \<in> publish_responses_sent new_state
             \<and> term_of_tip_of history < join_term"
  then have "(voter,history) = (node,publication_history)
             \<or> (voter,history) \<in> publish_responses_sent old_state" by simp
  then show "position_of_tip_of history \<le> other_position"
  proof
    assume "(voter,history) = (node,publication_history)"
    then show ?thesis
      using h cur old.join_term_current[OF current, of voter other_candidate join_term other_position] by simp
  next
    assume "(voter,history) \<in> publish_responses_sent old_state"
    then show ?thesis
      using h old.join_position_covers_responses[OF ok, of voter other_candidate join_term other_position history] by auto
  qed
qed

text \<open>
  Accepting a publication changes \<open>publications_accepted\<close>, \<open>last_committed_configuration_of\<close> and
  \<open>publish_responses_sent\<close>. Of the clauses of \<open>publications_ok\<close>, only \<open>committed_acknowledged\<close> mentions
  one of them, and it can only gain acknowledgements.
\<close>

lemma committed_acknowledged_accept:
  assumes ok: "old.committed_acknowledged"
  shows "new.committed_acknowledged"
proof (unfold new.committed_acknowledged_def, intro ballI)
  fix earlier_history
  assume "earlier_history \<in> publications_committed new_state"
  then have committed: "earlier_history \<in> publications_committed old_state" by simp
  show "acknowledged_by_joint_quorum new_state earlier_history"
    using old.committed_acknowledged[OF ok committed] unfolding acknowledged_by_joint_quorum_def by auto
qed

end

subsection \<open>Committing a history\<close>

text \<open>
  \<open>commit\<close> changes \<open>publications_committed\<close>.
\<close>

locale commit_step = transition_step +
  fixes leader :: node
  fixes publication_history :: publication_history
  assumes pub: "publication_history \<in> publications_sent old_state"
  assumes acknowledged: "acknowledged_by_joint_quorum old_state publication_history"
  defines new_state_def: "new_state \<equiv> old_state\<lparr>publications_committed := insert publication_history (publications_committed old_state)\<rparr>"

context commit_step
begin

lemma publications_committed_next[simp]:
  "publications_committed new_state = insert publication_history (publications_committed old_state)"
  by (simp add: new_state_def)

text \<open>
  Of the clauses of \<open>messages_ok\<close>, only \<open>committed_configuration_effective\<close> mentions \<open>publications_committed\<close>.
  Committing more histories only adds to what is effective.
\<close>

lemma committed_configuration_effective_certify:
  assumes ok: "old.committed_configuration_effective"
  shows "new.committed_configuration_effective"
  using ok unfolding old.committed_configuration_effective_def new.committed_configuration_effective_def effective_config_def
  by (auto simp: new_state_def)

text \<open>
  Committing a history changes only \<open>publications_committed\<close>. Three clauses of \<open>publications_ok\<close> mention it:
  \<open>published_configurations_handed_over\<close>, which can only gain committed parents, \<open>committed_published\<close>, which needs the
  newly committed history to have been published, and \<open>committed_acknowledged\<close>, which needs it to have
  been acknowledged by a joint quorum.
\<close>

lemma published_configurations_handed_over_certify:
  assumes ok: "old.published_configurations_handed_over"
  shows "new.published_configurations_handed_over"
  using ok unfolding old.published_configurations_handed_over_def new.published_configurations_handed_over_def
  by (auto intro: edge_hands_over_configuration_insert simp: new_state_def)

lemma committed_published_certify:
  assumes ok: "old.committed_published"
  shows "new.committed_published"
  using ok pub unfolding old.committed_published_def new.committed_published_def by (auto simp: new_state_def)

lemma committed_acknowledged_certify:
  assumes ok: "old.committed_acknowledged"
  shows "new.committed_acknowledged"
  using ok acknowledged unfolding old.committed_acknowledged_def new.committed_acknowledged_def acknowledged_by_joint_quorum_def
  by (auto simp: new_state_def)

lemma election_committed_configuration_effective_certify:
  assumes ok: "old.election_committed_configuration_effective"
  shows "new.election_committed_configuration_effective"
  using ok unfolding old.election_committed_configuration_effective_def new.election_committed_configuration_effective_def
  by (auto intro: effective_config_insert simp: new_state_def)

end

subsection \<open>Applying a commit\<close>

text \<open>
  \<open>apply_commit\<close> changes \<open>last_committed_configuration_of\<close>. It changes no clause of
  \<open>publications_ok\<close> or \<open>leadership_ok\<close>.
\<close>

locale apply_commit_step = transition_step +
  fixes node :: node
  assumes committed: "publications_accepted old_state node \<in> publications_committed old_state"
  defines new_state_def: "new_state \<equiv> old_state\<lparr>
    last_committed_configuration_of := (last_committed_configuration_of old_state)
      (node := config_of_tip_of (publications_accepted old_state node))
  \<rparr>"

context apply_commit_step
begin

text \<open>
  Of the clauses of \<open>messages_ok\<close>, only \<open>committed_configuration_effective\<close> mentions
  \<open>last_committed_configuration_of\<close>.
\<close>

lemma committed_configuration_effective_apply:
  assumes ok: "old.committed_configuration_effective"
  shows "new.committed_configuration_effective"
  using ok committed unfolding old.committed_configuration_effective_def new.committed_configuration_effective_def effective_config_def
  by (auto simp: new_state_def)

end

subsection \<open>Every reachable state satisfies the invariants\<close>

context abstract_model
begin

lemma dynamic_invariants:
  assumes "dynamic_reachable abstract_state"
  shows "single_state.messages_ok initial_configuration abstract_state
         \<and> single_state.publications_ok initial_configuration abstract_state
         \<and> single_state.leadership_ok initial_configuration abstract_state"
  using assms
proof (induction rule: dynamic_reachable.induct)
  case boot
  interpret now: single_state initial_configuration bootstrapped .
  show ?case
    unfolding now.messages_ok_defs now.publications_ok_defs now.leadership_ok_defs
    by (simp add: bootstrapped_def effective_config_def parent_closed_def)
next
  case (advance abstract_state next_abstract_state)
  interpret now: single_state initial_configuration abstract_state .
  from advance.IH have messages_ok_fact: "now.messages_ok" and publications_ok_fact: "now.publications_ok" and leadership_ok_fact: "now.leadership_ok" by auto
  from advance.hyps(2) show ?case
  proof (cases rule: transition.cases)
    case (start_join voter new_term candidate)
    interpret step: start_join_step initial_configuration abstract_state next_abstract_state voter candidate new_term
      by unfold_locales (rule start_join(2) | simp add: start_join(1))+
    have "step.new.leadership_ok"
      using start_join(1) leadership_ok_fact
        step.election_votes_fresh_start_join[OF now.leadership_ok_election_votes_fresh[OF leadership_ok_fact]]
        step.published_voted_quorum_start_join[OF now.leadership_ok_published_voted_quorum[OF leadership_ok_fact]]
      unfolding now.leadership_ok_defs step.new.leadership_ok_defs by auto
    moreover have "step.new.messages_ok"
      using start_join(1) messages_ok_fact
        step.accepted_term_current_start_join[OF now.messages_ok_accepted_term_current[OF messages_ok_fact]]
        step.join_term_current_start_join[OF now.messages_ok_join_term_current[OF messages_ok_fact]]
        step.join_position_covers_responses_start_join[OF now.messages_ok_join_position_covers_responses[OF messages_ok_fact]
          now.messages_ok_response_position_accepted[OF messages_ok_fact]]
        step.join_one_candidate_per_term_start_join[OF now.messages_ok_join_one_candidate_per_term[OF messages_ok_fact]
          now.messages_ok_join_term_current[OF messages_ok_fact]]
        step.election_term_positive_start_join[OF now.messages_ok_election_term_positive[OF messages_ok_fact]]
      unfolding now.messages_ok_def step.new.messages_ok_def now.accepted_history_published_def
        step.new.accepted_history_published_def now.committed_configuration_effective_def
        step.new.committed_configuration_effective_def now.response_position_accepted_def
        step.new.response_position_accepted_def by auto
    moreover have "step.new.publications_ok"
      using publications_ok_fact unfolding now.publications_ok_defs step.new.publications_ok_defs acknowledged_by_joint_quorum_def
      by (simp add: step.unchanged_by_start_join)
    ultimately show ?thesis by blast
  next
    case (win_election candidate voters)
    interpret step: win_election_step initial_configuration abstract_state next_abstract_state candidate voters
      by unfold_locales (rule win_election(2) win_election(3) win_election(4) win_election(5) win_election(6) | simp add: win_election(1))+
    have base: "term_of_tip_of (publications_accepted abstract_state candidate) < current_term_of abstract_state candidate"
      by (rule step.new_election_base[OF now.messages_ok_accepted_history_published[OF messages_ok_fact]
            now.messages_ok_accepted_term_current[OF messages_ok_fact] now.messages_ok_join_one_candidate_per_term[OF messages_ok_fact]
            now.leadership_ok_published_voted_quorum[OF leadership_ok_fact] now.leadership_ok_published_after_election[OF leadership_ok_fact]])
    have "step.new.messages_ok"
      using win_election(1) messages_ok_fact step.election_term_positive_win[OF now.messages_ok_election_term_positive[OF messages_ok_fact]]
      unfolding now.messages_ok_defs step.new.messages_ok_defs by auto
    moreover have "step.new.leadership_ok"
      using win_election(1) leadership_ok_fact
        step.election_history_published_win[OF now.leadership_ok_election_history_published[OF leadership_ok_fact]
          now.messages_ok_accepted_history_published[OF messages_ok_fact]]
        step.election_history_older_win[OF now.leadership_ok_election_history_older[OF leadership_ok_fact] base]
        step.election_committed_configuration_effective_win[OF now.leadership_ok_election_committed_configuration_effective[OF leadership_ok_fact]
          now.messages_ok_committed_configuration_effective[OF messages_ok_fact]]
        step.election_votes_committed_quorum_win[OF now.leadership_ok_election_votes_committed_quorum[OF leadership_ok_fact]]
        step.election_votes_accepted_quorum_win[OF now.leadership_ok_election_votes_accepted_quorum[OF leadership_ok_fact]]
        step.election_votes_fresh_win[OF now.leadership_ok_election_votes_fresh[OF leadership_ok_fact]]
        step.published_after_election_win[OF now.leadership_ok_published_after_election[OF leadership_ok_fact]]
      unfolding now.leadership_ok_defs step.new.leadership_ok_defs fresh_votes_def voted_def by auto
    moreover have "step.new.publications_ok"
      using publications_ok_fact unfolding now.publications_ok_defs step.new.publications_ok_defs acknowledged_by_joint_quorum_def
      by (simp add: step.unchanged_by_win)
    ultimately show ?thesis by blast
  next
    case (publish leader version new_config voters new_publication_history)
    interpret step: publish_step initial_configuration abstract_state next_abstract_state leader version new_config voters
        "hd new_publication_history" new_publication_history
      by unfold_locales (rule publish(2) publish(3) publish(4) publish(5) publish(6) publish(7) | simp add: publish(8) publish(1))+
    have "step.new.messages_ok"
      using publish(1) messages_ok_fact unfolding now.messages_ok_defs step.new.messages_ok_defs by auto
    moreover have "step.new.publications_ok"
      using step.finite_publications_publish[OF now.publications_ok_finite_publications[OF publications_ok_fact]]
        step.empty_history_unpublished_publish[OF now.publications_ok_empty_history_unpublished[OF publications_ok_fact]]
        step.publications_parent_closed_publish[OF now.publications_ok_publications_parent_closed[OF publications_ok_fact]
          now.messages_ok_accepted_history_published[OF messages_ok_fact]]
        step.published_positions_advance_publish[OF now.publications_ok_published_positions_advance[OF publications_ok_fact]
          now.messages_ok_accepted_term_current[OF messages_ok_fact]]
        step.published_terms_positive_publish[OF now.publications_ok_published_terms_positive[OF publications_ok_fact]
          now.messages_ok_election_term_positive[OF messages_ok_fact]]
        step.published_configurations_handed_over_publish[OF now.publications_ok_published_configurations_handed_over[OF publications_ok_fact]
          now.messages_ok_committed_configuration_effective[OF messages_ok_fact]]
        step.committed_published_publish[OF now.publications_ok_committed_published[OF publications_ok_fact]]
        step.committed_acknowledged_publish[OF now.publications_ok_committed_acknowledged[OF publications_ok_fact]]
      unfolding step.new.publications_ok_def by blast
    moreover have "step.new.leadership_ok"
      using publish(1) leadership_ok_fact
        step.election_history_published_publish[OF now.leadership_ok_election_history_published[OF leadership_ok_fact]]
        step.finite_publications_publish[OF now.leadership_ok_finite_publications[OF leadership_ok_fact]]
        step.published_chain_publish[OF now.leadership_ok_finite_publications[OF leadership_ok_fact]
          now.leadership_ok_published_chain[OF leadership_ok_fact] now.leadership_ok_published_after_election[OF leadership_ok_fact]]
        step.published_after_election_publish[OF now.leadership_ok_finite_publications[OF leadership_ok_fact]
          now.leadership_ok_published_chain[OF leadership_ok_fact] now.leadership_ok_published_after_election[OF leadership_ok_fact]]
        step.published_voted_quorum_publish[OF now.leadership_ok_published_voted_quorum[OF leadership_ok_fact]]
      unfolding now.leadership_ok_defs step.new.leadership_ok_defs fresh_votes_def voted_def by (auto simp del: split_paired_All)
    ultimately show ?thesis by blast
  next
    case (accept publication_history node)
    interpret step: accept_step initial_configuration abstract_state next_abstract_state node publication_history
      by unfold_locales (rule accept(2) accept(3) accept(4) | simp add: accept(1))+
    have "step.new.publications_ok"
      using publications_ok_fact
        step.committed_acknowledged_accept[OF now.publications_ok_committed_acknowledged[OF publications_ok_fact]]
      unfolding now.publications_ok_defs step.new.publications_ok_defs by auto
    moreover have "step.new.messages_ok"
      using messages_ok_fact
        step.accepted_history_published_accept[OF now.messages_ok_accepted_history_published[OF messages_ok_fact]]
        step.accepted_term_current_accept[OF now.messages_ok_accepted_term_current[OF messages_ok_fact]]
        step.committed_configuration_effective_accept[OF now.messages_ok_committed_configuration_effective[OF messages_ok_fact]]
        step.response_position_accepted_accept[OF now.messages_ok_response_position_accepted[OF messages_ok_fact]]
        step.join_position_covers_responses_accept[OF now.messages_ok_join_position_covers_responses[OF messages_ok_fact]
          now.messages_ok_join_term_current[OF messages_ok_fact]]
      unfolding now.messages_ok_def step.new.messages_ok_def now.accepted_history_published_def step.new.accepted_history_published_def
        now.join_term_current_def step.new.join_term_current_def now.join_one_candidate_per_term_def
        step.new.join_one_candidate_per_term_def now.election_term_positive_def step.new.election_term_positive_def
      by (auto simp: step.unchanged_by_accept)
    moreover have "step.new.leadership_ok"
      using leadership_ok_fact unfolding now.leadership_ok_defs step.new.leadership_ok_defs fresh_votes_def voted_def
      by (simp add: step.unchanged_by_accept)
    ultimately show ?thesis by blast
  next
    case (commit leader publication_history)
    interpret step: commit_step initial_configuration abstract_state next_abstract_state leader publication_history
      by unfold_locales (rule commit(4) commit(7) | simp add: commit(1))+
    have "step.new.messages_ok"
      using messages_ok_fact
        step.committed_configuration_effective_certify[OF now.messages_ok_committed_configuration_effective[OF messages_ok_fact]]
      unfolding now.messages_ok_def step.new.messages_ok_def now.committed_configuration_effective_def step.new.committed_configuration_effective_def
        now.accepted_history_published_def step.new.accepted_history_published_def now.accepted_term_current_def
        step.new.accepted_term_current_def now.response_position_accepted_def step.new.response_position_accepted_def
        now.join_term_current_def step.new.join_term_current_def now.join_position_covers_responses_def
        step.new.join_position_covers_responses_def now.join_one_candidate_per_term_def step.new.join_one_candidate_per_term_def
        now.election_term_positive_def step.new.election_term_positive_def
      by (auto simp: step.new_state_def)
    moreover have "step.new.leadership_ok"
      using leadership_ok_fact
        step.election_committed_configuration_effective_certify[OF now.leadership_ok_election_committed_configuration_effective[OF leadership_ok_fact]]
      unfolding now.leadership_ok_defs step.new.leadership_ok_defs fresh_votes_def voted_def by (auto simp: step.new_state_def)
    moreover have "step.new.publications_ok"
      using publications_ok_fact
        step.published_configurations_handed_over_certify[OF now.publications_ok_published_configurations_handed_over[OF publications_ok_fact]]
        step.committed_published_certify[OF now.publications_ok_committed_published[OF publications_ok_fact]]
        step.committed_acknowledged_certify[OF now.publications_ok_committed_acknowledged[OF publications_ok_fact]]
      unfolding now.publications_ok_defs step.new.publications_ok_defs by (auto simp: step.new_state_def)
    ultimately show ?thesis by blast
  next
    case (apply_commit node)
    interpret step: apply_commit_step initial_configuration abstract_state next_abstract_state node
      by unfold_locales (rule apply_commit(2) | simp add: apply_commit(1))+
    have "step.new.messages_ok"
      using messages_ok_fact
        step.committed_configuration_effective_apply[OF now.messages_ok_committed_configuration_effective[OF messages_ok_fact]]
      unfolding now.messages_ok_def step.new.messages_ok_def now.committed_configuration_effective_def step.new.committed_configuration_effective_def
        now.accepted_history_published_def step.new.accepted_history_published_def now.accepted_term_current_def
        step.new.accepted_term_current_def now.response_position_accepted_def step.new.response_position_accepted_def
        now.join_term_current_def step.new.join_term_current_def now.join_position_covers_responses_def
        step.new.join_position_covers_responses_def now.join_one_candidate_per_term_def step.new.join_one_candidate_per_term_def
        now.election_term_positive_def step.new.election_term_positive_def
      by (auto simp: step.new_state_def)
    moreover have "step.new.publications_ok"
      using publications_ok_fact unfolding now.publications_ok_defs step.new.publications_ok_defs acknowledged_by_joint_quorum_def
      by (auto simp: step.new_state_def)
    moreover have "step.new.leadership_ok"
      using leadership_ok_fact unfolding now.leadership_ok_defs step.new.leadership_ok_defs fresh_votes_def voted_def
      by (auto simp: step.new_state_def)
    ultimately show ?thesis by blast
  qed
qed


end

end
