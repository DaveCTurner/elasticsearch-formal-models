theory Preservation
  imports Invariants
begin

section \<open>Preservation of the invariants\<close>

text \<open>
  Each clause of the invariants is proved to hold in every reachable state, by its own induction (\<open>reachable_clause\<close>).
  The lemmas are in dependency order, so a proof can use the lemmas of the clauses that it needs.

  \<^item> \<open>dynamic_reachable_induct_steps\<close> is the induction principle for \<open>dynamic_reachable\<close>. It splits a reachable state into
    the base case and one case for each kind of transition, and each step case states the guard and the update of the
    transition in full, so a proof does not do a case analysis of \<open>transition\<close>.
  \<^item> Many clauses are preserved by every step with no more than the guard and the update, so they are proved by the
    induction principle alone, as a one-line induction that closes each case by unfolding the clause. These come first,
    and need none of the machinery below.
  \<^item> The remaining clauses need an argument for the steps that change what they mention. Those arguments are lemmas
    in locales, one for each kind of transition (\<open>start_join_step\<close> and the others). A locale fixes the state before the
    transition (\<open>old_state\<close>), the state after it (\<open>new_state\<close>) and the arguments of the transition, and assumes the guard
    and the update. The clauses of the two states come from two instances of \<open>single_state\<close>, named \<open>old\<close> and \<open>new\<close>,
    so \<open>old.accepted_term_current\<close> is the clause for \<open>old_state\<close> and \<open>new.accepted_term_current\<close> is the clause for
    \<open>new_state\<close>. A proof of a step case interprets the locale of the step from the premises of the case, and then uses
    its lemmas. The clauses that need each other (\<open>published_chain\<close> and \<open>published_after_election\<close>) are proved
    together, and \<open>election_history_older\<close> uses a fact derived from several other clauses.
  \<^item> \<open>dynamic_invariants\<close> collects the clauses into the three invariants.
\<close>

context abstract_model
begin

subsection \<open>Induction over the steps of a reachable state\<close>

text \<open>
  The induction principle for \<open>dynamic_reachable\<close> that splits into the base case and one case for each kind of
  transition, so a proof by induction does not have to do a case analysis of \<open>transition\<close> itself. A step case has the
  state before the step (\<open>old_state\<close>), which is reachable and has the property, the guard of the transition, and the
  state after the step (\<open>new_state\<close>), given by the update that the transition makes. These are the premises of the
  rules of \<open>transition\<close>. To use a lemma about a step (see the step locales below), a proof interprets the locale of the
  step from these premises.
\<close>

lemma dynamic_reachable_induct_steps
  [consumes 1, case_names boot start_join win_election publish accept commit apply_commit]:
  assumes reachable: "dynamic_reachable state"
  assumes on_boot: "initial_configuration \<noteq> {} \<Longrightarrow> P bootstrapped"
  assumes on_start_join: "\<And>old_state new_state node candidate vote_term.
    \<lbrakk>dynamic_reachable old_state;
     P old_state;
     current_term_of old_state node < vote_term;
     new_state = old_state\<lparr>
       current_term_of := (current_term_of old_state)(node := vote_term),
       joins_sent      := insert
                            (node, candidate, vote_term, position_of_tip_of (publications_accepted old_state node))
                            (joins_sent old_state)
     \<rparr>\<rbrakk> \<Longrightarrow> P new_state"
  assumes on_win_election: "\<And>old_state new_state candidate voters.
    \<lbrakk>dynamic_reachable old_state;
     P old_state;
     0 < current_term_of old_state candidate;
     elections_won old_state (candidate, current_term_of old_state candidate) = None;
     quorum (last_committed_configuration_of old_state candidate) voters;
     quorum (config_of_tip_of (publications_accepted old_state candidate)) voters;
     fresh_votes
         old_state
         candidate
         (current_term_of old_state candidate)
         (publications_accepted old_state candidate)
         voters;
     new_state = old_state\<lparr>
       elections_won := (elections_won old_state)((candidate, current_term_of old_state candidate) :=
         Some \<lparr>
           election_votes                   = voters,
           election_last_accepted_history   = publications_accepted old_state candidate,
           election_committed_configuration = last_committed_configuration_of old_state candidate
         \<rparr>)
     \<rparr>\<rbrakk> \<Longrightarrow> P new_state"
  assumes on_publish: "\<And>old_state new_state leader version new_config voters new_publication_history.
    \<lbrakk>dynamic_reachable old_state;
     P old_state;
     active_leader old_state leader;
     last_published_history_of old_state (leader, current_term_of old_state leader) = publications_accepted old_state leader;
     position_version (position_of_tip_of (publications_accepted old_state leader)) < version;
     new_config \<noteq> config_of_tip_of (publications_accepted old_state leader) \<longrightarrow>
       last_committed_configuration_of old_state leader = config_of_tip_of (publications_accepted old_state leader);
     quorum new_config voters;
     fresh_votes
         old_state
         leader
         (current_term_of old_state leader)
         (publications_accepted old_state leader)
         voters;
     new_publication_history = \<lparr>
       publication_position        = \<lparr>
         position_term    = current_term_of old_state leader,
         position_version = version
       \<rparr>,
       publication_owner           = leader,
       publication_config          = new_config,
       publication_previous_config = last_committed_configuration_of old_state leader
     \<rparr> # publications_accepted old_state leader;
     new_state = old_state\<lparr>publications_sent := insert new_publication_history (publications_sent old_state)\<rparr>\<rbrakk>
    \<Longrightarrow> P new_state"
  assumes on_accept: "\<And>old_state new_state node publication_history.
    \<lbrakk>dynamic_reachable old_state;
     P old_state;
     publication_history \<in> publications_sent old_state;
     term_of_tip_of publication_history = current_term_of old_state node;
     position_of_tip_of (publications_accepted old_state node) < position_of_tip_of publication_history;
     new_state = old_state\<lparr>
       publications_accepted           := (publications_accepted old_state)(node := publication_history),
       last_committed_configuration_of := (last_committed_configuration_of old_state)
                                            (node := previous_config_of_tip_of publication_history),
       publish_responses_sent          := insert (node, publication_history) (publish_responses_sent old_state)
     \<rparr>\<rbrakk> \<Longrightarrow> P new_state"
  assumes on_commit: "\<And>old_state new_state leader publication_history.
    \<lbrakk>dynamic_reachable old_state;
     P old_state;
     active_leader old_state leader;
     publication_history = last_published_history_of old_state (leader, current_term_of old_state leader);
     publication_history \<in> publications_sent old_state;
     term_of_tip_of publication_history = current_term_of old_state leader;
     owner_of_tip_of publication_history = leader;
     acknowledged_by_joint_quorum old_state publication_history;
     new_state = old_state\<lparr>publications_committed := insert publication_history (publications_committed old_state)\<rparr>\<rbrakk>
    \<Longrightarrow> P new_state"
  assumes on_apply_commit: "\<And>old_state new_state node.
    \<lbrakk>dynamic_reachable old_state;
     P old_state;
     publications_accepted old_state node \<in> publications_committed old_state;
     term_of_tip_of (publications_accepted old_state node) = current_term_of old_state node;
     new_state = old_state\<lparr>
       last_committed_configuration_of := (last_committed_configuration_of old_state)
         (node := config_of_tip_of (publications_accepted old_state node))
     \<rparr>\<rbrakk> \<Longrightarrow> P new_state"
  shows "P state"
  using reachable
proof (induction rule: dynamic_reachable.induct)
  case boot
  then show ?case by (rule on_boot)
next
  case (advance old_state new_state)
  from advance.hyps(2) show ?case
  proof (cases rule: transition.cases)
    case (start_join voter new_term candidate)
    show ?thesis by (rule on_start_join[OF advance.hyps(1) advance.IH start_join(2) start_join(1)])
  next
    case (win_election candidate voters)
    show ?thesis
      by (rule on_win_election[OF advance.hyps(1) advance.IH win_election(2) win_election(3) win_election(4)
            win_election(5) win_election(6) win_election(1)])
  next
    case (publish leader version new_config voters new_publication_history)
    show ?thesis
      by (rule on_publish[OF advance.hyps(1) advance.IH publish(2) publish(3) publish(4) publish(5) publish(6)
            publish(7) publish(8) publish(1)])
  next
    case (accept publication_history node)
    show ?thesis by (rule on_accept[OF advance.hyps(1) advance.IH accept(2) accept(3) accept(4) accept(1)])
  next
    case (commit leader publication_history)
    show ?thesis
      by (rule on_commit[OF advance.hyps(1) advance.IH commit(2) commit(3) commit(4) commit(5) commit(6) commit(7)
            commit(1)])
  next
    case (apply_commit node)
    show ?thesis by (rule on_apply_commit[OF advance.hyps(1) advance.IH apply_commit(2) apply_commit(3) apply_commit(1)])
  qed
qed

subsection \<open>Clauses that need no locale machinery\<close>

text \<open>
  These clauses are preserved by every step with no more than the guard and the update that the induction principle
  provides, so the induction needs no step locales and the cases close by unfolding the clause. None of them needs another
  clause.
\<close>

lemma reachable_accepted_history_published:
  assumes "dynamic_reachable state"
  shows "single_state.accepted_history_published state"
  using assms
  by (induction rule: dynamic_reachable_induct_steps) (auto simp: single_state.accepted_history_published_def)

lemma reachable_accepted_term_current:
  assumes "dynamic_reachable state"
  shows "single_state.accepted_term_current state"
  using assms
  by (induction rule: dynamic_reachable_induct_steps) (auto intro: order_trans less_imp_le simp: single_state.accepted_term_current_def)

lemma reachable_committed_configuration_effective:
  assumes "dynamic_reachable state"
  shows "single_state.committed_configuration_effective initial_configuration state"
  using assms
  by (induction rule: dynamic_reachable_induct_steps) (auto simp: single_state.committed_configuration_effective_def effective_config_def)

lemma reachable_election_term_positive:
  assumes "dynamic_reachable state"
  shows "single_state.election_term_positive state"
  using assms
  by (induction rule: dynamic_reachable_induct_steps) (auto simp: single_state.election_term_positive_def)

lemma reachable_finite_publications:
  assumes "dynamic_reachable state"
  shows "single_state.finite_publications state"
  using assms
  by (induction rule: dynamic_reachable_induct_steps) (auto simp: single_state.finite_publications_def)

lemma reachable_empty_history_unpublished:
  assumes "dynamic_reachable state"
  shows "single_state.empty_history_unpublished state"
  using assms
  by (induction rule: dynamic_reachable_induct_steps) (auto simp: single_state.empty_history_unpublished_def)

lemma reachable_committed_published:
  assumes "dynamic_reachable state"
  shows "single_state.committed_published state"
  using assms
  by (induction rule: dynamic_reachable_induct_steps) (auto simp: single_state.committed_published_def)

lemma reachable_election_votes_committed_quorum:
  assumes "dynamic_reachable state"
  shows "single_state.election_votes_committed_quorum state"
  using assms
  by (induction rule: dynamic_reachable_induct_steps) (auto simp: single_state.election_votes_committed_quorum_def)

lemma reachable_election_votes_accepted_quorum:
  assumes "dynamic_reachable state"
  shows "single_state.election_votes_accepted_quorum initial_configuration state"
  using assms
  by (induction rule: dynamic_reachable_induct_steps) (auto simp: single_state.election_votes_accepted_quorum_def)

end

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
  assumes new_state_def: "new_state = old_state\<lparr>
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
  assumes new_state_def: "new_state = old_state\<lparr>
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
  assumes new_publication_def: "new_publication = \<lparr>
    publication_position        = \<lparr>
      position_term    = current_term_of old_state leader,
      position_version = version
    \<rparr>,
    publication_owner           = leader,
    publication_config          = new_configuration,
    publication_previous_config = last_committed_configuration_of old_state leader
  \<rparr>"
  assumes publication_history_def: "publication_history = new_publication # publications_accepted old_state leader"
  assumes new_state_def: "new_state = old_state\<lparr>publications_sent := insert publication_history (publications_sent old_state)\<rparr>"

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
  assumes new_state_def: "new_state = old_state\<lparr>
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
  fixes publication_history :: publication_history
  assumes pub: "publication_history \<in> publications_sent old_state"
  assumes acknowledged: "acknowledged_by_joint_quorum old_state publication_history"
  assumes new_state_def: "new_state = old_state\<lparr>publications_committed := insert publication_history (publications_committed old_state)\<rparr>"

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
  assumes new_state_def: "new_state = old_state\<lparr>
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

context abstract_model
begin

subsection \<open>Clauses that need the step locales\<close>

lemma reachable_response_position_accepted:
  assumes "dynamic_reachable state"
  shows "single_state.response_position_accepted state"
  using assms
proof (induction rule: dynamic_reachable_induct_steps)
  case boot
  interpret now: single_state initial_configuration bootstrapped .
  show ?case unfolding now.response_position_accepted_def by (simp)
next
  case (start_join old_state new_state node candidate vote_term)
  interpret step: start_join_step initial_configuration old_state new_state node candidate vote_term
    by unfold_locales (use start_join.hyps in auto)
  show ?case using start_join.IH unfolding step.old.response_position_accepted_def step.new.response_position_accepted_def
    by (auto simp: step.new_state_def )
next
  case (win_election old_state new_state candidate voters)
  interpret step: win_election_step initial_configuration old_state new_state candidate voters
    by unfold_locales (use win_election.hyps in auto)
  show ?case using win_election.IH unfolding step.old.response_position_accepted_def step.new.response_position_accepted_def
    by (auto simp: step.new_state_def )
next
  case (publish old_state new_state leader version new_config voters new_publication_history)
  interpret step: publish_step initial_configuration old_state new_state leader version new_config voters "hd new_publication_history" new_publication_history
    by unfold_locales (use publish.hyps in auto)
  show ?case using publish.IH unfolding step.old.response_position_accepted_def step.new.response_position_accepted_def
    by (auto simp: step.new_state_def )
next
  case (accept old_state new_state node publication_history)
  interpret step: accept_step initial_configuration old_state new_state node publication_history
    by unfold_locales (use accept.hyps in auto)
  show ?case by (rule step.response_position_accepted_accept[OF accept.IH])
next
  case (commit old_state new_state leader publication_history)
  interpret step: commit_step initial_configuration old_state new_state publication_history
    by unfold_locales (use commit.hyps in auto)
  show ?case using commit.IH unfolding step.old.response_position_accepted_def step.new.response_position_accepted_def
    by (auto simp: step.new_state_def )
next
  case (apply_commit old_state new_state node)
  interpret step: apply_commit_step initial_configuration old_state new_state node
    by unfold_locales (use apply_commit.hyps in auto)
  show ?case using apply_commit.IH unfolding step.old.response_position_accepted_def step.new.response_position_accepted_def
    by (auto simp: step.new_state_def )
qed

lemma reachable_join_term_current:
  assumes "dynamic_reachable state"
  shows "single_state.join_term_current state"
  using assms
proof (induction rule: dynamic_reachable_induct_steps)
  case boot
  interpret now: single_state initial_configuration bootstrapped .
  show ?case unfolding now.join_term_current_def by (simp)
next
  case (start_join old_state new_state node candidate vote_term)
  interpret step: start_join_step initial_configuration old_state new_state node candidate vote_term
    by unfold_locales (use start_join.hyps in auto)
  show ?case by (rule step.join_term_current_start_join[OF start_join.IH])
next
  case (win_election old_state new_state candidate voters)
  interpret step: win_election_step initial_configuration old_state new_state candidate voters
    by unfold_locales (use win_election.hyps in auto)
  show ?case using win_election.IH unfolding step.old.join_term_current_def step.new.join_term_current_def
    by (auto simp: step.new_state_def )
next
  case (publish old_state new_state leader version new_config voters new_publication_history)
  interpret step: publish_step initial_configuration old_state new_state leader version new_config voters "hd new_publication_history" new_publication_history
    by unfold_locales (use publish.hyps in auto)
  show ?case using publish.IH unfolding step.old.join_term_current_def step.new.join_term_current_def
    by (auto simp: step.new_state_def )
next
  case (accept old_state new_state node publication_history)
  interpret step: accept_step initial_configuration old_state new_state node publication_history
    by unfold_locales (use accept.hyps in auto)
  show ?case using accept.IH unfolding step.old.join_term_current_def step.new.join_term_current_def
    by (auto simp: step.new_state_def )
next
  case (commit old_state new_state leader publication_history)
  interpret step: commit_step initial_configuration old_state new_state publication_history
    by unfold_locales (use commit.hyps in auto)
  show ?case using commit.IH unfolding step.old.join_term_current_def step.new.join_term_current_def
    by (auto simp: step.new_state_def )
next
  case (apply_commit old_state new_state node)
  interpret step: apply_commit_step initial_configuration old_state new_state node
    by unfold_locales (use apply_commit.hyps in auto)
  show ?case using apply_commit.IH unfolding step.old.join_term_current_def step.new.join_term_current_def
    by (auto simp: step.new_state_def )
qed

lemma reachable_committed_acknowledged:
  assumes "dynamic_reachable state"
  shows "single_state.committed_acknowledged initial_configuration state"
  using assms
proof (induction rule: dynamic_reachable_induct_steps)
  case boot
  interpret now: single_state initial_configuration bootstrapped .
  show ?case unfolding now.committed_acknowledged_def by (simp add: acknowledged_by_joint_quorum_def)
next
  case (start_join old_state new_state node candidate vote_term)
  interpret step: start_join_step initial_configuration old_state new_state node candidate vote_term
    by unfold_locales (use start_join.hyps in auto)
  show ?case using start_join.IH unfolding step.old.committed_acknowledged_def step.new.committed_acknowledged_def
    by (auto simp: step.new_state_def acknowledged_by_joint_quorum_def)
next
  case (win_election old_state new_state candidate voters)
  interpret step: win_election_step initial_configuration old_state new_state candidate voters
    by unfold_locales (use win_election.hyps in auto)
  show ?case using win_election.IH unfolding step.old.committed_acknowledged_def step.new.committed_acknowledged_def
    by (auto simp: step.new_state_def acknowledged_by_joint_quorum_def)
next
  case (publish old_state new_state leader version new_config voters new_publication_history)
  interpret step: publish_step initial_configuration old_state new_state leader version new_config voters "hd new_publication_history" new_publication_history
    by unfold_locales (use publish.hyps in auto)
  show ?case by (rule step.committed_acknowledged_publish[OF publish.IH])
next
  case (accept old_state new_state node publication_history)
  interpret step: accept_step initial_configuration old_state new_state node publication_history
    by unfold_locales (use accept.hyps in auto)
  show ?case by (rule step.committed_acknowledged_accept[OF accept.IH])
next
  case (commit old_state new_state leader publication_history)
  interpret step: commit_step initial_configuration old_state new_state publication_history
    by unfold_locales (use commit.hyps in auto)
  show ?case by (rule step.committed_acknowledged_certify[OF commit.IH])
next
  case (apply_commit old_state new_state node)
  interpret step: apply_commit_step initial_configuration old_state new_state node
    by unfold_locales (use apply_commit.hyps in auto)
  show ?case using apply_commit.IH unfolding step.old.committed_acknowledged_def step.new.committed_acknowledged_def
    by (auto simp: step.new_state_def acknowledged_by_joint_quorum_def)
qed

lemma reachable_election_votes_fresh:
  assumes "dynamic_reachable state"
  shows "single_state.election_votes_fresh state"
  using assms
proof (induction rule: dynamic_reachable_induct_steps)
  case boot
  interpret now: single_state initial_configuration bootstrapped .
  show ?case unfolding now.election_votes_fresh_def by (simp add: fresh_votes_def voted_def)
next
  case (start_join old_state new_state node candidate vote_term)
  interpret step: start_join_step initial_configuration old_state new_state node candidate vote_term
    by unfold_locales (use start_join.hyps in auto)
  show ?case by (rule step.election_votes_fresh_start_join[OF start_join.IH])
next
  case (win_election old_state new_state candidate voters)
  interpret step: win_election_step initial_configuration old_state new_state candidate voters
    by unfold_locales (use win_election.hyps in auto)
  show ?case by (rule step.election_votes_fresh_win[OF win_election.IH])
next
  case (publish old_state new_state leader version new_config voters new_publication_history)
  interpret step: publish_step initial_configuration old_state new_state leader version new_config voters "hd new_publication_history" new_publication_history
    by unfold_locales (use publish.hyps in auto)
  show ?case using publish.IH unfolding step.old.election_votes_fresh_def step.new.election_votes_fresh_def
    by (auto simp: step.new_state_def fresh_votes_def voted_def)
next
  case (accept old_state new_state node publication_history)
  interpret step: accept_step initial_configuration old_state new_state node publication_history
    by unfold_locales (use accept.hyps in auto)
  show ?case using accept.IH unfolding step.old.election_votes_fresh_def step.new.election_votes_fresh_def
    by (auto simp: step.new_state_def fresh_votes_def voted_def)
next
  case (commit old_state new_state leader publication_history)
  interpret step: commit_step initial_configuration old_state new_state publication_history
    by unfold_locales (use commit.hyps in auto)
  show ?case using commit.IH unfolding step.old.election_votes_fresh_def step.new.election_votes_fresh_def
    by (auto simp: step.new_state_def fresh_votes_def voted_def)
next
  case (apply_commit old_state new_state node)
  interpret step: apply_commit_step initial_configuration old_state new_state node
    by unfold_locales (use apply_commit.hyps in auto)
  show ?case using apply_commit.IH unfolding step.old.election_votes_fresh_def step.new.election_votes_fresh_def
    by (auto simp: step.new_state_def fresh_votes_def voted_def)
qed

lemma reachable_published_voted_quorum:
  assumes "dynamic_reachable state"
  shows "single_state.published_voted_quorum initial_configuration state"
  using assms
proof (induction rule: dynamic_reachable_induct_steps)
  case boot
  interpret now: single_state initial_configuration bootstrapped .
  show ?case unfolding now.published_voted_quorum_def by (simp add: voted_def)
next
  case (start_join old_state new_state node candidate vote_term)
  interpret step: start_join_step initial_configuration old_state new_state node candidate vote_term
    by unfold_locales (use start_join.hyps in auto)
  show ?case by (rule step.published_voted_quorum_start_join[OF start_join.IH])
next
  case (win_election old_state new_state candidate voters)
  interpret step: win_election_step initial_configuration old_state new_state candidate voters
    by unfold_locales (use win_election.hyps in auto)
  show ?case using win_election.IH unfolding step.old.published_voted_quorum_def step.new.published_voted_quorum_def
    by (auto simp: step.new_state_def voted_def)
next
  case (publish old_state new_state leader version new_config voters new_publication_history)
  interpret step: publish_step initial_configuration old_state new_state leader version new_config voters "hd new_publication_history" new_publication_history
    by unfold_locales (use publish.hyps in auto)
  show ?case by (rule step.published_voted_quorum_publish[OF publish.IH])
next
  case (accept old_state new_state node publication_history)
  interpret step: accept_step initial_configuration old_state new_state node publication_history
    by unfold_locales (use accept.hyps in auto)
  show ?case using accept.IH unfolding step.old.published_voted_quorum_def step.new.published_voted_quorum_def
    by (auto simp: step.new_state_def voted_def)
next
  case (commit old_state new_state leader publication_history)
  interpret step: commit_step initial_configuration old_state new_state publication_history
    by unfold_locales (use commit.hyps in auto)
  show ?case using commit.IH unfolding step.old.published_voted_quorum_def step.new.published_voted_quorum_def
    by (auto simp: step.new_state_def voted_def)
next
  case (apply_commit old_state new_state node)
  interpret step: apply_commit_step initial_configuration old_state new_state node
    by unfold_locales (use apply_commit.hyps in auto)
  show ?case using apply_commit.IH unfolding step.old.published_voted_quorum_def step.new.published_voted_quorum_def
    by (auto simp: step.new_state_def voted_def)
qed

lemma reachable_join_position_covers_responses:
  assumes "dynamic_reachable state"
  shows "single_state.join_position_covers_responses state"
  using assms
proof (induction rule: dynamic_reachable_induct_steps)
  case boot
  interpret now: single_state initial_configuration bootstrapped .
  show ?case unfolding now.join_position_covers_responses_def by (simp)
next
  case (start_join old_state new_state node candidate vote_term)
  interpret step: start_join_step initial_configuration old_state new_state node candidate vote_term
    by unfold_locales (use start_join.hyps in auto)
  show ?case by (rule step.join_position_covers_responses_start_join[OF start_join.IH reachable_response_position_accepted[OF start_join.hyps(1)]])
next
  case (win_election old_state new_state candidate voters)
  interpret step: win_election_step initial_configuration old_state new_state candidate voters
    by unfold_locales (use win_election.hyps in auto)
  show ?case using win_election.IH unfolding step.old.join_position_covers_responses_def step.new.join_position_covers_responses_def
    by (auto simp: step.new_state_def )
next
  case (publish old_state new_state leader version new_config voters new_publication_history)
  interpret step: publish_step initial_configuration old_state new_state leader version new_config voters "hd new_publication_history" new_publication_history
    by unfold_locales (use publish.hyps in auto)
  show ?case using publish.IH unfolding step.old.join_position_covers_responses_def step.new.join_position_covers_responses_def
    by (auto simp: step.new_state_def )
next
  case (accept old_state new_state node publication_history)
  interpret step: accept_step initial_configuration old_state new_state node publication_history
    by unfold_locales (use accept.hyps in auto)
  show ?case by (rule step.join_position_covers_responses_accept[OF accept.IH reachable_join_term_current[OF accept.hyps(1)]])
next
  case (commit old_state new_state leader publication_history)
  interpret step: commit_step initial_configuration old_state new_state publication_history
    by unfold_locales (use commit.hyps in auto)
  show ?case using commit.IH unfolding step.old.join_position_covers_responses_def step.new.join_position_covers_responses_def
    by (auto simp: step.new_state_def )
next
  case (apply_commit old_state new_state node)
  interpret step: apply_commit_step initial_configuration old_state new_state node
    by unfold_locales (use apply_commit.hyps in auto)
  show ?case using apply_commit.IH unfolding step.old.join_position_covers_responses_def step.new.join_position_covers_responses_def
    by (auto simp: step.new_state_def )
qed

lemma reachable_join_one_candidate_per_term:
  assumes "dynamic_reachable state"
  shows "single_state.join_one_candidate_per_term state"
  using assms
proof (induction rule: dynamic_reachable_induct_steps)
  case boot
  interpret now: single_state initial_configuration bootstrapped .
  show ?case unfolding now.join_one_candidate_per_term_def by (simp)
next
  case (start_join old_state new_state node candidate vote_term)
  interpret step: start_join_step initial_configuration old_state new_state node candidate vote_term
    by unfold_locales (use start_join.hyps in auto)
  show ?case by (rule step.join_one_candidate_per_term_start_join[OF start_join.IH reachable_join_term_current[OF start_join.hyps(1)]])
next
  case (win_election old_state new_state candidate voters)
  interpret step: win_election_step initial_configuration old_state new_state candidate voters
    by unfold_locales (use win_election.hyps in auto)
  show ?case using win_election.IH unfolding step.old.join_one_candidate_per_term_def step.new.join_one_candidate_per_term_def
    by (auto simp: step.new_state_def )
next
  case (publish old_state new_state leader version new_config voters new_publication_history)
  interpret step: publish_step initial_configuration old_state new_state leader version new_config voters "hd new_publication_history" new_publication_history
    by unfold_locales (use publish.hyps in auto)
  show ?case using publish.IH unfolding step.old.join_one_candidate_per_term_def step.new.join_one_candidate_per_term_def
    by (auto simp: step.new_state_def )
next
  case (accept old_state new_state node publication_history)
  interpret step: accept_step initial_configuration old_state new_state node publication_history
    by unfold_locales (use accept.hyps in auto)
  show ?case using accept.IH unfolding step.old.join_one_candidate_per_term_def step.new.join_one_candidate_per_term_def
    by (auto simp: step.new_state_def )
next
  case (commit old_state new_state leader publication_history)
  interpret step: commit_step initial_configuration old_state new_state publication_history
    by unfold_locales (use commit.hyps in auto)
  show ?case using commit.IH unfolding step.old.join_one_candidate_per_term_def step.new.join_one_candidate_per_term_def
    by (auto simp: step.new_state_def )
next
  case (apply_commit old_state new_state node)
  interpret step: apply_commit_step initial_configuration old_state new_state node
    by unfold_locales (use apply_commit.hyps in auto)
  show ?case using apply_commit.IH unfolding step.old.join_one_candidate_per_term_def step.new.join_one_candidate_per_term_def
    by (auto simp: step.new_state_def )
qed

lemma reachable_publications_parent_closed:
  assumes "dynamic_reachable state"
  shows "single_state.publications_parent_closed state"
  using assms
proof (induction rule: dynamic_reachable_induct_steps)
  case boot
  interpret now: single_state initial_configuration bootstrapped .
  show ?case unfolding now.publications_parent_closed_def by (simp add: parent_closed_def)
next
  case (start_join old_state new_state node candidate vote_term)
  interpret step: start_join_step initial_configuration old_state new_state node candidate vote_term
    by unfold_locales (use start_join.hyps in auto)
  show ?case using start_join.IH unfolding step.old.publications_parent_closed_def step.new.publications_parent_closed_def
    by (auto simp: step.new_state_def parent_closed_def)
next
  case (win_election old_state new_state candidate voters)
  interpret step: win_election_step initial_configuration old_state new_state candidate voters
    by unfold_locales (use win_election.hyps in auto)
  show ?case using win_election.IH unfolding step.old.publications_parent_closed_def step.new.publications_parent_closed_def
    by (auto simp: step.new_state_def parent_closed_def)
next
  case (publish old_state new_state leader version new_config voters new_publication_history)
  interpret step: publish_step initial_configuration old_state new_state leader version new_config voters "hd new_publication_history" new_publication_history
    by unfold_locales (use publish.hyps in auto)
  show ?case by (rule step.publications_parent_closed_publish[OF publish.IH reachable_accepted_history_published[OF publish.hyps(1)]])
next
  case (accept old_state new_state node publication_history)
  interpret step: accept_step initial_configuration old_state new_state node publication_history
    by unfold_locales (use accept.hyps in auto)
  show ?case using accept.IH unfolding step.old.publications_parent_closed_def step.new.publications_parent_closed_def
    by (auto simp: step.new_state_def parent_closed_def)
next
  case (commit old_state new_state leader publication_history)
  interpret step: commit_step initial_configuration old_state new_state publication_history
    by unfold_locales (use commit.hyps in auto)
  show ?case using commit.IH unfolding step.old.publications_parent_closed_def step.new.publications_parent_closed_def
    by (auto simp: step.new_state_def parent_closed_def)
next
  case (apply_commit old_state new_state node)
  interpret step: apply_commit_step initial_configuration old_state new_state node
    by unfold_locales (use apply_commit.hyps in auto)
  show ?case using apply_commit.IH unfolding step.old.publications_parent_closed_def step.new.publications_parent_closed_def
    by (auto simp: step.new_state_def parent_closed_def)
qed

lemma reachable_published_positions_advance:
  assumes "dynamic_reachable state"
  shows "single_state.published_positions_advance state"
  using assms
proof (induction rule: dynamic_reachable_induct_steps)
  case boot
  interpret now: single_state initial_configuration bootstrapped .
  show ?case unfolding now.published_positions_advance_def by (simp)
next
  case (start_join old_state new_state node candidate vote_term)
  interpret step: start_join_step initial_configuration old_state new_state node candidate vote_term
    by unfold_locales (use start_join.hyps in auto)
  show ?case using start_join.IH unfolding step.old.published_positions_advance_def step.new.published_positions_advance_def
    by (auto simp: step.new_state_def )
next
  case (win_election old_state new_state candidate voters)
  interpret step: win_election_step initial_configuration old_state new_state candidate voters
    by unfold_locales (use win_election.hyps in auto)
  show ?case using win_election.IH unfolding step.old.published_positions_advance_def step.new.published_positions_advance_def
    by (auto simp: step.new_state_def )
next
  case (publish old_state new_state leader version new_config voters new_publication_history)
  interpret step: publish_step initial_configuration old_state new_state leader version new_config voters "hd new_publication_history" new_publication_history
    by unfold_locales (use publish.hyps in auto)
  show ?case by (rule step.published_positions_advance_publish[OF publish.IH reachable_accepted_term_current[OF publish.hyps(1)]])
next
  case (accept old_state new_state node publication_history)
  interpret step: accept_step initial_configuration old_state new_state node publication_history
    by unfold_locales (use accept.hyps in auto)
  show ?case using accept.IH unfolding step.old.published_positions_advance_def step.new.published_positions_advance_def
    by (auto simp: step.new_state_def )
next
  case (commit old_state new_state leader publication_history)
  interpret step: commit_step initial_configuration old_state new_state publication_history
    by unfold_locales (use commit.hyps in auto)
  show ?case using commit.IH unfolding step.old.published_positions_advance_def step.new.published_positions_advance_def
    by (auto simp: step.new_state_def )
next
  case (apply_commit old_state new_state node)
  interpret step: apply_commit_step initial_configuration old_state new_state node
    by unfold_locales (use apply_commit.hyps in auto)
  show ?case using apply_commit.IH unfolding step.old.published_positions_advance_def step.new.published_positions_advance_def
    by (auto simp: step.new_state_def )
qed

lemma reachable_published_terms_positive:
  assumes "dynamic_reachable state"
  shows "single_state.published_terms_positive state"
  using assms
proof (induction rule: dynamic_reachable_induct_steps)
  case boot
  interpret now: single_state initial_configuration bootstrapped .
  show ?case unfolding now.published_terms_positive_def by (simp)
next
  case (start_join old_state new_state node candidate vote_term)
  interpret step: start_join_step initial_configuration old_state new_state node candidate vote_term
    by unfold_locales (use start_join.hyps in auto)
  show ?case using start_join.IH unfolding step.old.published_terms_positive_def step.new.published_terms_positive_def
    by (auto simp: step.new_state_def )
next
  case (win_election old_state new_state candidate voters)
  interpret step: win_election_step initial_configuration old_state new_state candidate voters
    by unfold_locales (use win_election.hyps in auto)
  show ?case using win_election.IH unfolding step.old.published_terms_positive_def step.new.published_terms_positive_def
    by (auto simp: step.new_state_def )
next
  case (publish old_state new_state leader version new_config voters new_publication_history)
  interpret step: publish_step initial_configuration old_state new_state leader version new_config voters "hd new_publication_history" new_publication_history
    by unfold_locales (use publish.hyps in auto)
  show ?case by (rule step.published_terms_positive_publish[OF publish.IH reachable_election_term_positive[OF publish.hyps(1)]])
next
  case (accept old_state new_state node publication_history)
  interpret step: accept_step initial_configuration old_state new_state node publication_history
    by unfold_locales (use accept.hyps in auto)
  show ?case using accept.IH unfolding step.old.published_terms_positive_def step.new.published_terms_positive_def
    by (auto simp: step.new_state_def )
next
  case (commit old_state new_state leader publication_history)
  interpret step: commit_step initial_configuration old_state new_state publication_history
    by unfold_locales (use commit.hyps in auto)
  show ?case using commit.IH unfolding step.old.published_terms_positive_def step.new.published_terms_positive_def
    by (auto simp: step.new_state_def )
next
  case (apply_commit old_state new_state node)
  interpret step: apply_commit_step initial_configuration old_state new_state node
    by unfold_locales (use apply_commit.hyps in auto)
  show ?case using apply_commit.IH unfolding step.old.published_terms_positive_def step.new.published_terms_positive_def
    by (auto simp: step.new_state_def )
qed

lemma reachable_published_configurations_handed_over:
  assumes "dynamic_reachable state"
  shows "single_state.published_configurations_handed_over initial_configuration state"
  using assms
proof (induction rule: dynamic_reachable_induct_steps)
  case boot
  interpret now: single_state initial_configuration bootstrapped .
  show ?case unfolding now.published_configurations_handed_over_def by (simp)
next
  case (start_join old_state new_state node candidate vote_term)
  interpret step: start_join_step initial_configuration old_state new_state node candidate vote_term
    by unfold_locales (use start_join.hyps in auto)
  show ?case using start_join.IH unfolding step.old.published_configurations_handed_over_def step.new.published_configurations_handed_over_def
    by (auto simp: step.new_state_def )
next
  case (win_election old_state new_state candidate voters)
  interpret step: win_election_step initial_configuration old_state new_state candidate voters
    by unfold_locales (use win_election.hyps in auto)
  show ?case using win_election.IH unfolding step.old.published_configurations_handed_over_def step.new.published_configurations_handed_over_def
    by (auto simp: step.new_state_def )
next
  case (publish old_state new_state leader version new_config voters new_publication_history)
  interpret step: publish_step initial_configuration old_state new_state leader version new_config voters "hd new_publication_history" new_publication_history
    by unfold_locales (use publish.hyps in auto)
  show ?case by (rule step.published_configurations_handed_over_publish[OF publish.IH reachable_committed_configuration_effective[OF publish.hyps(1)]])
next
  case (accept old_state new_state node publication_history)
  interpret step: accept_step initial_configuration old_state new_state node publication_history
    by unfold_locales (use accept.hyps in auto)
  show ?case using accept.IH unfolding step.old.published_configurations_handed_over_def step.new.published_configurations_handed_over_def
    by (auto simp: step.new_state_def )
next
  case (commit old_state new_state leader publication_history)
  interpret step: commit_step initial_configuration old_state new_state publication_history
    by unfold_locales (use commit.hyps in auto)
  show ?case by (rule step.published_configurations_handed_over_certify[OF commit.IH])
next
  case (apply_commit old_state new_state node)
  interpret step: apply_commit_step initial_configuration old_state new_state node
    by unfold_locales (use apply_commit.hyps in auto)
  show ?case using apply_commit.IH unfolding step.old.published_configurations_handed_over_def step.new.published_configurations_handed_over_def
    by (auto simp: step.new_state_def )
qed

lemma reachable_election_history_published:
  assumes "dynamic_reachable state"
  shows "single_state.election_history_published state"
  using assms
proof (induction rule: dynamic_reachable_induct_steps)
  case boot
  interpret now: single_state initial_configuration bootstrapped .
  show ?case unfolding now.election_history_published_def by (simp)
next
  case (start_join old_state new_state node candidate vote_term)
  interpret step: start_join_step initial_configuration old_state new_state node candidate vote_term
    by unfold_locales (use start_join.hyps in auto)
  show ?case using start_join.IH unfolding step.old.election_history_published_def step.new.election_history_published_def
    by (auto simp: step.new_state_def )
next
  case (win_election old_state new_state candidate voters)
  interpret step: win_election_step initial_configuration old_state new_state candidate voters
    by unfold_locales (use win_election.hyps in auto)
  show ?case by (rule step.election_history_published_win[OF win_election.IH reachable_accepted_history_published[OF win_election.hyps(1)]])
next
  case (publish old_state new_state leader version new_config voters new_publication_history)
  interpret step: publish_step initial_configuration old_state new_state leader version new_config voters "hd new_publication_history" new_publication_history
    by unfold_locales (use publish.hyps in auto)
  show ?case by (rule step.election_history_published_publish[OF publish.IH])
next
  case (accept old_state new_state node publication_history)
  interpret step: accept_step initial_configuration old_state new_state node publication_history
    by unfold_locales (use accept.hyps in auto)
  show ?case using accept.IH unfolding step.old.election_history_published_def step.new.election_history_published_def
    by (auto simp: step.new_state_def )
next
  case (commit old_state new_state leader publication_history)
  interpret step: commit_step initial_configuration old_state new_state publication_history
    by unfold_locales (use commit.hyps in auto)
  show ?case using commit.IH unfolding step.old.election_history_published_def step.new.election_history_published_def
    by (auto simp: step.new_state_def )
next
  case (apply_commit old_state new_state node)
  interpret step: apply_commit_step initial_configuration old_state new_state node
    by unfold_locales (use apply_commit.hyps in auto)
  show ?case using apply_commit.IH unfolding step.old.election_history_published_def step.new.election_history_published_def
    by (auto simp: step.new_state_def )
qed

lemma reachable_election_committed_configuration_effective:
  assumes "dynamic_reachable state"
  shows "single_state.election_committed_configuration_effective initial_configuration state"
  using assms
proof (induction rule: dynamic_reachable_induct_steps)
  case boot
  interpret now: single_state initial_configuration bootstrapped .
  show ?case unfolding now.election_committed_configuration_effective_def by (simp add: effective_config_def)
next
  case (start_join old_state new_state node candidate vote_term)
  interpret step: start_join_step initial_configuration old_state new_state node candidate vote_term
    by unfold_locales (use start_join.hyps in auto)
  show ?case using start_join.IH unfolding step.old.election_committed_configuration_effective_def step.new.election_committed_configuration_effective_def
    by (auto simp: step.new_state_def effective_config_def)
next
  case (win_election old_state new_state candidate voters)
  interpret step: win_election_step initial_configuration old_state new_state candidate voters
    by unfold_locales (use win_election.hyps in auto)
  show ?case by (rule step.election_committed_configuration_effective_win[OF win_election.IH reachable_committed_configuration_effective[OF win_election.hyps(1)]])
next
  case (publish old_state new_state leader version new_config voters new_publication_history)
  interpret step: publish_step initial_configuration old_state new_state leader version new_config voters "hd new_publication_history" new_publication_history
    by unfold_locales (use publish.hyps in auto)
  show ?case using publish.IH unfolding step.old.election_committed_configuration_effective_def step.new.election_committed_configuration_effective_def
    by (auto simp: step.new_state_def effective_config_def)
next
  case (accept old_state new_state node publication_history)
  interpret step: accept_step initial_configuration old_state new_state node publication_history
    by unfold_locales (use accept.hyps in auto)
  show ?case using accept.IH unfolding step.old.election_committed_configuration_effective_def step.new.election_committed_configuration_effective_def
    by (auto simp: step.new_state_def effective_config_def)
next
  case (commit old_state new_state leader publication_history)
  interpret step: commit_step initial_configuration old_state new_state publication_history
    by unfold_locales (use commit.hyps in auto)
  show ?case by (rule step.election_committed_configuration_effective_certify[OF commit.IH])
next
  case (apply_commit old_state new_state node)
  interpret step: apply_commit_step initial_configuration old_state new_state node
    by unfold_locales (use apply_commit.hyps in auto)
  show ?case using apply_commit.IH unfolding step.old.election_committed_configuration_effective_def step.new.election_committed_configuration_effective_def
    by (auto simp: step.new_state_def effective_config_def)
qed
subsection \<open>Clauses that need each other or a derived fact\<close>

lemma reachable_published_after_election_and_published_chain:
  assumes "dynamic_reachable state"
  shows "single_state.published_after_election state \<and> single_state.published_chain state"
  using assms
proof (induction rule: dynamic_reachable_induct_steps)
  case boot
  interpret now: single_state initial_configuration bootstrapped .
  show ?case unfolding now.published_after_election_def now.published_chain_def by simp
next
  case (start_join old_state new_state node candidate vote_term)
  interpret step: start_join_step initial_configuration old_state new_state node candidate vote_term
    by unfold_locales (use start_join.hyps in auto)
  show ?case using start_join.IH unfolding step.old.published_after_election_def step.new.published_after_election_def step.old.published_chain_def step.new.published_chain_def
    by (auto simp: step.new_state_def )
next
  case (win_election old_state new_state candidate voters)
  interpret step: win_election_step initial_configuration old_state new_state candidate voters
    by unfold_locales (use win_election.hyps in auto)
  show ?case using win_election.IH step.published_after_election_win[OF conjunct1[OF win_election.IH]]
    unfolding step.old.published_chain_def step.new.published_chain_def by (auto simp: step.new_state_def)
next
  case (publish old_state new_state leader version new_config voters new_publication_history)
  interpret step: publish_step initial_configuration old_state new_state leader version new_config voters "hd new_publication_history" new_publication_history
    by unfold_locales (use publish.hyps in auto)
  show ?case using step.published_after_election_publish[OF reachable_finite_publications[OF publish.hyps(1)] conjunct2[OF publish.IH] conjunct1[OF publish.IH]]
    step.published_chain_publish[OF reachable_finite_publications[OF publish.hyps(1)] conjunct2[OF publish.IH] conjunct1[OF publish.IH]] by blast
next
  case (accept old_state new_state node publication_history)
  interpret step: accept_step initial_configuration old_state new_state node publication_history
    by unfold_locales (use accept.hyps in auto)
  show ?case using accept.IH unfolding step.old.published_after_election_def step.new.published_after_election_def step.old.published_chain_def step.new.published_chain_def
    by (auto simp: step.new_state_def )
next
  case (commit old_state new_state leader publication_history)
  interpret step: commit_step initial_configuration old_state new_state publication_history
    by unfold_locales (use commit.hyps in auto)
  show ?case using commit.IH unfolding step.old.published_after_election_def step.new.published_after_election_def step.old.published_chain_def step.new.published_chain_def
    by (auto simp: step.new_state_def )
next
  case (apply_commit old_state new_state node)
  interpret step: apply_commit_step initial_configuration old_state new_state node
    by unfold_locales (use apply_commit.hyps in auto)
  show ?case using apply_commit.IH unfolding step.old.published_after_election_def step.new.published_after_election_def step.old.published_chain_def step.new.published_chain_def
    by (auto simp: step.new_state_def )
qed

lemma reachable_published_after_election:
  assumes "dynamic_reachable state"
  shows "single_state.published_after_election state"
  using conjunct1[OF reachable_published_after_election_and_published_chain[OF assms]] .

lemma reachable_published_chain:
  assumes "dynamic_reachable state"
  shows "single_state.published_chain state"
  using conjunct2[OF reachable_published_after_election_and_published_chain[OF assms]] .

lemma reachable_election_history_older:
  assumes "dynamic_reachable state"
  shows "single_state.election_history_older state"
  using assms
proof (induction rule: dynamic_reachable_induct_steps)
  case boot
  interpret now: single_state initial_configuration bootstrapped .
  show ?case unfolding now.election_history_older_def by simp
next
  case (start_join old_state new_state node candidate vote_term)
  interpret step: start_join_step initial_configuration old_state new_state node candidate vote_term
    by unfold_locales (use start_join.hyps in auto)
  show ?case using start_join.IH unfolding step.old.election_history_older_def step.new.election_history_older_def
    by (auto simp: step.new_state_def )
next
  case (win_election old_state new_state candidate voters)
  interpret step: win_election_step initial_configuration old_state new_state candidate voters
    by unfold_locales (use win_election.hyps in auto)
  have base: "term_of_tip_of (publications_accepted old_state candidate) < current_term_of old_state candidate"
    by (rule step.new_election_base[OF reachable_accepted_history_published[OF win_election.hyps(1)]
          reachable_accepted_term_current[OF win_election.hyps(1)] reachable_join_one_candidate_per_term[OF win_election.hyps(1)]
          reachable_published_voted_quorum[OF win_election.hyps(1)] reachable_published_after_election[OF win_election.hyps(1)]])
  show ?case by (rule step.election_history_older_win[OF win_election.IH base])
next
  case (publish old_state new_state leader version new_config voters new_publication_history)
  interpret step: publish_step initial_configuration old_state new_state leader version new_config voters "hd new_publication_history" new_publication_history
    by unfold_locales (use publish.hyps in auto)
  show ?case using publish.IH unfolding step.old.election_history_older_def step.new.election_history_older_def
    by (auto simp: step.new_state_def )
next
  case (accept old_state new_state node publication_history)
  interpret step: accept_step initial_configuration old_state new_state node publication_history
    by unfold_locales (use accept.hyps in auto)
  show ?case using accept.IH unfolding step.old.election_history_older_def step.new.election_history_older_def
    by (auto simp: step.new_state_def )
next
  case (commit old_state new_state leader publication_history)
  interpret step: commit_step initial_configuration old_state new_state publication_history
    by unfold_locales (use commit.hyps in auto)
  show ?case using commit.IH unfolding step.old.election_history_older_def step.new.election_history_older_def
    by (auto simp: step.new_state_def )
next
  case (apply_commit old_state new_state node)
  interpret step: apply_commit_step initial_configuration old_state new_state node
    by unfold_locales (use apply_commit.hyps in auto)
  show ?case using apply_commit.IH unfolding step.old.election_history_older_def step.new.election_history_older_def
    by (auto simp: step.new_state_def )
qed
subsection \<open>Every reachable state satisfies the invariants\<close>

lemma dynamic_invariants:
  assumes "dynamic_reachable abstract_state"
  shows "single_state.messages_ok initial_configuration abstract_state
         \<and> single_state.publications_ok initial_configuration abstract_state
         \<and> single_state.leadership_ok initial_configuration abstract_state"
proof -
  interpret now: single_state initial_configuration abstract_state .
  have "now.messages_ok"
    unfolding now.messages_ok_def
    using reachable_accepted_history_published[OF assms]
      reachable_accepted_term_current[OF assms]
      reachable_committed_configuration_effective[OF assms]
      reachable_response_position_accepted[OF assms]
      reachable_join_term_current[OF assms]
      reachable_join_position_covers_responses[OF assms]
      reachable_join_one_candidate_per_term[OF assms]
      reachable_election_term_positive[OF assms] by blast
  moreover have "now.publications_ok"
    unfolding now.publications_ok_def
    using reachable_finite_publications[OF assms]
      reachable_empty_history_unpublished[OF assms]
      reachable_publications_parent_closed[OF assms]
      reachable_published_positions_advance[OF assms]
      reachable_published_terms_positive[OF assms]
      reachable_published_configurations_handed_over[OF assms]
      reachable_committed_published[OF assms]
      reachable_committed_acknowledged[OF assms] by blast
  moreover have "now.leadership_ok"
    unfolding now.leadership_ok_def
    using reachable_election_history_published[OF assms]
      reachable_election_history_older[OF assms]
      reachable_election_committed_configuration_effective[OF assms]
      reachable_election_votes_committed_quorum[OF assms]
      reachable_election_votes_accepted_quorum[OF assms]
      reachable_election_votes_fresh[OF assms]
      reachable_finite_publications[OF assms]
      reachable_published_after_election[OF assms]
      reachable_published_voted_quorum[OF assms]
      reachable_published_chain[OF assms] by blast
  ultimately show ?thesis by blast
qed

end

end
