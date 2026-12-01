
theory Current_History
  imports Commit_Safety
begin

section \<open>The quorum for a first commit\<close>

context abstract_model
begin

abbreviation current_published_history :: "abstract_state \<Rightarrow> node \<Rightarrow> publication_history" where
  "current_published_history abstract_state node \<equiv> last_published_history_of abstract_state (node, current_term_of abstract_state node)"

end

context single_state
begin

text \<open>
  The clauses that make up \<open>current_published_history_ok\<close> (defined below), which relate a node's current term to the histories that it
  extends in that term. Every election that a node has won is in a term no later than its current one
  (\<open>elections_term_bounded\<close>). A node for which \<open>has_published_in_current_term\<close> holds has published that history (\<open>current_published_history_published\<close>), and has either
  accepted it or accepted its parent (\<open>current_published_history_accepted\<close>): it accepts each publication that it
  makes only after publishing it.
\<close>

text \<open>
  \<open>has_published_in_current_term node\<close>: \<open>node\<close> is the active leader of its current term, and the
  history that it is extending (\<open>current_published_history\<close>) ends in that term. A leader that has just won extends
  the history that it won with, which ends in an earlier term, so this says that it has published in its current
  term.
\<close>

definition has_published_in_current_term :: "node \<Rightarrow> bool" where
  "has_published_in_current_term node \<longleftrightarrow>
    active_leader current_state node
    \<and> term_of_tip_of (current_published_history current_state node) = current_term_of current_state node"

definition elections_term_bounded :: bool where
  "elections_term_bounded \<longleftrightarrow>
    (\<forall>node term. elections_won current_state (node, term) \<noteq> None \<longrightarrow> term \<le> current_term_of current_state node)"

lemma reachable_elections_term_bounded:
  assumes "dynamic_reachable current_state"
  shows "elections_term_bounded"
  using assms
proof (induction rule: dynamic_reachable_induct_steps)
  case start_join
  thus ?case unfolding single_state.elections_term_bounded_def
    by (fastforce split: if_splits intro: order_trans less_imp_le)
next
  case win_election
  thus ?case unfolding single_state.elections_term_bounded_def by (fastforce split: if_splits)
qed (auto simp: single_state.elections_term_bounded_def)

definition current_published_history_published :: bool where
  "current_published_history_published \<longleftrightarrow>
    (\<forall>node. has_published_in_current_term node \<longrightarrow>
        current_published_history current_state node \<in> publications_sent current_state)"

lemma reachable_current_published_history_published:
  assumes "dynamic_reachable current_state"
  shows "current_published_history_published"
  using assms
proof (induction rule: dynamic_reachable_induct_steps)
  case (start_join old_state new_state node candidate vote_term)
  have bounded: "single_state.elections_term_bounded old_state"
    using start_join by (blast dest: single_state.reachable_elections_term_bounded)
  have not_won: "elections_won old_state (node, vote_term) = None"
    using bounded start_join unfolding single_state.elections_term_bounded_def by fastforce
  have terms: "current_term_of new_state = (current_term_of old_state)(node := vote_term)"
    and elections: "elections_won new_state = elections_won old_state"
    and sent: "publications_sent new_state = publications_sent old_state"
    and lph: "\<And>key. last_published_history_of new_state key = last_published_history_of old_state key"
    using start_join by simp_all
  show ?case unfolding single_state.current_published_history_published_def single_state.has_published_in_current_term_def
      active_leader_def
  proof (intro allI impI)
    fix voter
    assume published: "elections_won new_state (voter, current_term_of new_state voter) \<noteq> None
                       \<and> term_of_tip_of (current_published_history new_state voter) = current_term_of new_state voter"
    show "current_published_history new_state voter \<in> publications_sent new_state"
    proof (cases "voter = node")
      case True
      then show ?thesis using published not_won terms elections by simp
    next
      case False
      have old_published: "single_state.has_published_in_current_term old_state voter"
        using published False terms elections lph
        unfolding single_state.has_published_in_current_term_def active_leader_def by simp
      then have "current_published_history old_state voter \<in> publications_sent old_state"
        using start_join.IH unfolding single_state.current_published_history_published_def by blast
      then show ?thesis using False terms lph sent by simp
    qed
  qed
next
  case (win_election old_state new_state candidate voters)
  have elected: "single_state.published_after_election old_state"
    using win_election by (blast dest: single_state.reachable_published_after_election)
  have base: "term_of_tip_of (publications_accepted old_state candidate) < current_term_of old_state candidate"
    using win_election
    by (metis single_state.election_accepted_history_older single_state.reachable_accepted_history_published
              single_state.reachable_accepted_term_current single_state.reachable_join_one_candidate_per_term
              single_state.reachable_published_voted_quorum single_state.reachable_published_after_election)
  have empty: "published_by old_state candidate (current_term_of old_state candidate) = {}"
    using elected win_election unfolding single_state.published_after_election_def published_by_def by fastforce
  have terms: "current_term_of new_state = current_term_of old_state" "publications_sent new_state = publications_sent old_state"
    using win_election by simp_all
  have winner: "current_published_history new_state candidate = publications_accepted old_state candidate"
    using last_published_history_win_new[OF empty] win_election terms by simp
  have others: "\<And>node. node \<noteq> candidate \<Longrightarrow> current_published_history new_state node = current_published_history old_state node"
    using last_published_history_win_other win_election terms by simp
  show ?case unfolding single_state.current_published_history_published_def single_state.has_published_in_current_term_def
      active_leader_def
  proof (intro allI impI)
    fix node
    assume published: "elections_won new_state (node, current_term_of new_state node) \<noteq> None
                       \<and> term_of_tip_of (current_published_history new_state node) = current_term_of new_state node"
    show "current_published_history new_state node \<in> publications_sent new_state"
    proof (cases "node = candidate")
      case True
      then show ?thesis using published winner terms base by simp
    next
      case False
      have old_published: "single_state.has_published_in_current_term old_state node"
        using published False others terms win_election
        unfolding single_state.has_published_in_current_term_def active_leader_def by auto
      then have "current_published_history old_state node \<in> publications_sent old_state"
        using win_election.IH unfolding single_state.current_published_history_published_def by blast
      then show ?thesis using False others terms by simp
    qed
  qed
next
  case (publish old_state new_state leader version new_config voters new_publication_history)
  have finite: "single_state.finite_publications old_state" and next_finite: "single_state.finite_publications new_state"
    using publish by (blast dest: single_state.reachable_finite_publications)+
  have chain: "single_state.published_chain old_state" and next_chain: "single_state.published_chain new_state"
    and elected: "single_state.published_after_election old_state"
    and next_elected: "single_state.published_after_election new_state"
    using publish by (blast dest: single_state.reachable_published_chain single_state.reachable_published_after_election)+
  have tip: "last_published_history_of old_state (leader, current_term_of old_state leader) = publications_accepted old_state leader"
    using publish by blast
  have owner: "owner_of_tip_of new_publication_history = leader"
    and new_term: "term_of_tip_of new_publication_history = current_term_of old_state leader"
    and sent: "publications_sent new_state = insert new_publication_history (publications_sent old_state)"
    and extends: "\<And>history. ancestor_of history (publications_accepted old_state leader) \<Longrightarrow>
      ancestor_of history new_publication_history"
    using publish by (simp_all add: suffix_Cons)
  have new_in: "new_publication_history \<in> published_by
                                              new_state
                                              leader
                                              (current_term_of old_state leader)"
    unfolding published_by_def using owner new_term sent by simp
  have greatest: "\<forall>other\<in>published_by new_state leader (current_term_of old_state leader).
      ancestor_of other new_publication_history"
  proof
    fix other
    assume "other \<in> published_by new_state leader (current_term_of old_state leader)"
    then have "other = new_publication_history
               \<or> other \<in> published_by old_state leader (current_term_of old_state leader)"
      unfolding published_by_def using sent by auto
    then show "ancestor_of other new_publication_history"
    proof
      assume "other = new_publication_history"
      then show ?thesis by simp
    next
      assume "other \<in> published_by old_state leader (current_term_of old_state leader)"
      then have "ancestor_of other (last_published_history_of old_state (leader, current_term_of old_state leader))"
        by (rule single_state.last_published_history_publication(2)[OF finite chain elected])
      then show ?thesis using tip extends by metis
    qed
  qed
  have terms: "current_term_of new_state = current_term_of old_state" using publish by simp
  have same: "current_published_history new_state leader = new_publication_history"
    using single_state.last_published_history_eq[OF next_finite next_chain next_elected new_in greatest] by (simp add: terms)
  have elections: "elections_won new_state = elections_won old_state" using publish by simp
  have others: "\<And>node. node \<noteq> leader \<Longrightarrow> current_published_history new_state node = current_published_history old_state node"
    using last_published_history_publish_other[OF owner new_term, of _ old_state] publish terms by auto
  show ?case unfolding single_state.current_published_history_published_def single_state.has_published_in_current_term_def
      active_leader_def
  proof (intro allI impI)
    fix node
    assume published: "elections_won new_state (node, current_term_of new_state node) \<noteq> None
                       \<and> term_of_tip_of (current_published_history new_state node) = current_term_of new_state node"
    show "current_published_history new_state node \<in> publications_sent new_state"
    proof (cases "node = leader")
      case True
      then show ?thesis using same sent by simp
    next
      case False
      then have old_published: "single_state.has_published_in_current_term old_state node"
        using published others elections terms
        unfolding single_state.has_published_in_current_term_def active_leader_def by simp
      then have "current_published_history old_state node \<in> publications_sent old_state"
        using publish.IH unfolding single_state.current_published_history_published_def by blast
      then show ?thesis using False others sent by simp
    qed
  qed
qed (auto simp: single_state.current_published_history_published_def single_state.has_published_in_current_term_def
            active_leader_def)

definition current_published_history_accepted :: bool where
  "current_published_history_accepted \<longleftrightarrow>
    (\<forall>node. has_published_in_current_term node \<longrightarrow>
        publications_accepted current_state node = current_published_history current_state node
        \<or> publications_accepted current_state node = tl (current_published_history current_state node))"

lemma elections_term_bounded:
  assumes "elections_term_bounded"
  shows "elections_won current_state (node,vote_term) \<noteq> None \<Longrightarrow> vote_term \<le> current_term_of current_state node"
  using assms unfolding elections_term_bounded_def by blast

lemma current_published_history_published:
  assumes "current_published_history_published"
  shows "has_published_in_current_term node \<Longrightarrow>
    current_published_history current_state node \<in> publications_sent current_state"
  using assms unfolding current_published_history_published_def by blast

lemma current_published_history_accepted:
  assumes "current_published_history_accepted"
  shows "has_published_in_current_term node \<Longrightarrow>
    publications_accepted current_state node = current_published_history current_state node
    \<or> publications_accepted current_state node = tl (current_published_history current_state node)"
  using assms unfolding current_published_history_accepted_def by blast

text \<open>
  The invariant \<open>current_published_history_ok\<close> is the conjunction of these clauses. A lemma that needs
  only some of them assumes just those, so the invariant itself is only needed to establish all of them together.
  The bundle \<open>current_published_history_ok_defs\<close> unfolds the invariant and every clause.
\<close>

definition current_published_history_ok :: bool where
  "current_published_history_ok \<longleftrightarrow>
    elections_term_bounded
    \<and> current_published_history_published
    \<and> current_published_history_accepted"

lemmas current_published_history_ok_defs = current_published_history_ok_def has_published_in_current_term_def elections_term_bounded_def
  current_published_history_published_def current_published_history_accepted_def

text \<open>
  Each clause of \<open>current_published_history_ok\<close> follows from it. They are stated together in
  \<open>current_published_history_ok_clauses\<close>, and each is available as \<open>current_published_history_ok_clause\<close>.
\<close>

lemma current_published_history_ok_clauses:
  assumes "current_published_history_ok"
  shows current_published_history_ok_elections_term_bounded: "elections_term_bounded"
    and current_published_history_ok_current_published_history_published: "current_published_history_published"
    and current_published_history_ok_current_published_history_accepted: "current_published_history_accepted"
  using assms unfolding current_published_history_ok_def by blast+


text \<open>
  A leader that is extending its own current-term history has accepted all of it, or all but its newest
  publication, so it can only accept a newer publication of that term by accepting the publication that it has
  just published. This is the one clause that mentions \<open>publications_accepted\<close>, so it is the only one to
  re-establish when a node accepts a publication.
\<close>

lemma accept_at_current_published_history:
  assumes reach: "dynamic_reachable current_state"
  assumes local: "current_published_history_accepted"
  assumes published: "has_published_in_current_term node"
  assumes pub: "publication_history \<in> publications_sent current_state"
  assumes same: "term_of_tip_of publication_history = current_term_of current_state node"
  assumes inc: "position_of_tip_of (publications_accepted current_state node) < position_of_tip_of publication_history"
  shows "publication_history = current_published_history current_state node"
proof -
  from published have active: "active_leader current_state node"
    and current: "term_of_tip_of (current_published_history current_state node) = current_term_of current_state node"
    unfolding has_published_in_current_term_def by simp_all
  let ?vote_term = "current_term_of current_state node"
  let ?tip = "current_published_history current_state node"
  let ?first_history = "publications_accepted current_state node"
  from dynamic_invariants[OF reach]
  have messages_ok_fact: "messages_ok" and publications_ok_fact: "publications_ok" and leadership_ok_fact: "leadership_ok" by auto
  obtain election other_election where certs: "elections_won current_state (node,?vote_term) = Some election" "elections_won current_state (owner_of_tip_of publication_history,?vote_term) = Some other_election"
    using active published_after_election[OF leadership_ok_published_after_election[OF leadership_ok_fact] pub] same unfolding active_leader_def by auto
  have node_fact: "node = owner_of_tip_of publication_history" by (rule dynamic_one_election_candidate_per_term[OF reach certs])
  have pref: "ancestor_of publication_history ?tip" using published_ancestor_of_last_published[OF leadership_ok_finite_publications[OF leadership_ok_fact] leadership_ok_published_chain[OF leadership_ok_fact] leadership_ok_published_after_election[OF leadership_ok_fact] pub] node_fact same by simp
  have accepted: "?first_history = ?tip \<or> ?first_history = tl ?tip"
    by (rule current_published_history_accepted[OF local published])
  show ?thesis
  proof (rule ccontr)
    assume ne: "publication_history \<noteq> ?tip"
    have "ancestor_of publication_history (tl ?tip)"
      using pref ne by (cases ?tip) (auto simp: suffix_Cons)
    with pref accepted have "ancestor_of publication_history ?first_history" by auto
    from ancestor_of_sent[OF publications_ok_publications_parent_closed[OF publications_ok_fact] publications_ok_published_positions_advance[OF publications_ok_fact] accepted_history_published[OF messages_ok_accepted_history_published[OF messages_ok_fact], of node] this] inc
    show False by auto
  qed
qed

theorem first_commit_quorums_agree:
  assumes reach: "dynamic_reachable current_state"
  assumes effective: "effective_config
                          (publications_committed current_state)
                          publication_history
                          (last_committed_configuration_of current_state candidate)"
  assumes uncommitted: "publication_history \<notin> publications_committed current_state"
  shows "acknowledged_by_joint_quorum current_state publication_history \<longleftrightarrow>
    (\<exists>voters. quorum (last_committed_configuration_of current_state candidate) voters
              \<and> quorum (config_of_tip_of publication_history) voters
              \<and> (\<forall>node\<in>voters. (node,publication_history) \<in> publish_responses_sent current_state))"
proof -
  from effective have "last_committed_configuration_of current_state candidate = previous_config_of_tip_of publication_history"
    using uncommitted unfolding effective_config_def by simp
  then show ?thesis unfolding acknowledged_by_joint_quorum_def by simp
qed

end

context start_join_step
begin

text \<open>
  A \<open>start_join\<close> raises one node's term to one in which it has won nothing, and changes neither the
  elections nor the publications. All three clauses mention the current term. The two about the current published
  history also need the bound on elections, to show that the node has not won the term that it moves to.
\<close>

lemma elections_term_bounded_start_join:
  assumes ok: "old.elections_term_bounded"
  shows "new.elections_term_bounded"
proof (unfold new.elections_term_bounded_def, intro allI impI)
  fix other_node other_term
  assume "elections_won new_state (other_node,other_term) \<noteq> None"
  then have "elections_won old_state (other_node,other_term) \<noteq> None" by simp
  from old.elections_term_bounded[OF ok this] newer
  show "other_term \<le> current_term_of new_state other_node"
    by (cases "other_node = node") auto
qed

lemma not_won_in_new_term:
  assumes bounded: "old.elections_term_bounded"
  shows "elections_won old_state (node,vote_term) = None"
proof (rule ccontr)
  assume "elections_won old_state (node,vote_term) \<noteq> None"
  from old.elections_term_bounded[OF bounded this] newer
  show False by simp
qed

lemma current_published_history_published_start_join:
  assumes bounded: "old.elections_term_bounded"
  assumes ok: "old.current_published_history_published"
  shows "new.current_published_history_published"
  using ok not_won_in_new_term[OF bounded]
  unfolding old.current_published_history_published_def new.current_published_history_published_def
    old.has_published_in_current_term_def new.has_published_in_current_term_def active_leader_def
  by (auto simp: current_term_of_next)

lemma current_published_history_accepted_start_join:
  assumes bounded: "old.elections_term_bounded"
  assumes ok: "old.current_published_history_accepted"
  shows "new.current_published_history_accepted"
  using ok not_won_in_new_term[OF bounded]
  unfolding old.current_published_history_accepted_def new.current_published_history_accepted_def
    old.has_published_in_current_term_def new.has_published_in_current_term_def active_leader_def
  by (auto simp: current_term_of_next)

end

context win_election_step
begin

text \<open>
  Winning an election records a new election in the candidate's current term, which is within the bound. A
  leader that has just won has published nothing in that term, so its current published history is the one that
  it won with, which ends in an earlier term. The candidate is therefore never a node that the other two clauses
  mention, and every other node's current published history is unchanged.
\<close>

lemma elections_term_bounded_win:
  assumes ok: "old.elections_term_bounded"
  shows "new.elections_term_bounded"
  using ok unfolding old.elections_term_bounded_def new.elections_term_bounded_def by (auto split: if_splits)

lemma current_published_history_of_winner:
  assumes elected: "old.published_after_election"
  shows "current_published_history new_state candidate = publications_accepted old_state candidate"
proof -
  have empty: "published_by old_state candidate (current_term_of old_state candidate) = {}"
    using old.published_after_election[OF elected] none unfolding published_by_def by fastforce
  show ?thesis
    using last_published_history_win_new[OF empty, of "\<lparr>
      election_votes                   = voters,
      election_last_accepted_history   = publications_accepted old_state candidate,
      election_committed_configuration = last_committed_configuration_of old_state candidate
    \<rparr>"]
    by (simp add: new_state_def)
qed

lemma current_published_history_of_others:
  assumes "node \<noteq> candidate"
  shows "current_published_history new_state node = current_published_history old_state node"
  using last_published_history_win_other[of "(node,current_term_of old_state node)" candidate "current_term_of old_state candidate"
      old_state "Some \<lparr>
        election_votes                   = voters,
        election_last_accepted_history   = publications_accepted old_state candidate,
        election_committed_configuration = last_committed_configuration_of old_state candidate
      \<rparr>"] assms
  by (simp add: new_state_def)

lemma current_published_history_published_win:
  assumes ok: "old.current_published_history_published"
  assumes elected: "old.published_after_election"
  assumes base: "term_of_tip_of (publications_accepted old_state candidate) < current_term_of old_state candidate"
  shows "new.current_published_history_published"
proof (unfold new.current_published_history_published_def, intro allI impI)
  fix node
  assume act: "new.has_published_in_current_term node"
  show "current_published_history new_state node \<in> publications_sent new_state"
  proof (cases "node = candidate")
    case True
    with act[unfolded new.has_published_in_current_term_def] current_published_history_of_winner[OF elected] base
    have False by simp
    then show ?thesis by simp
  next
    case False
    then show ?thesis
      using act ok current_published_history_of_others
      unfolding old.current_published_history_published_def old.has_published_in_current_term_def
        new.has_published_in_current_term_def active_leader_def by auto
  qed
qed

lemma current_published_history_accepted_win:
  assumes ok: "old.current_published_history_accepted"
  assumes elected: "old.published_after_election"
  assumes base: "term_of_tip_of (publications_accepted old_state candidate) < current_term_of old_state candidate"
  shows "new.current_published_history_accepted"
proof (unfold new.current_published_history_accepted_def, intro allI impI)
  fix node
  assume act: "new.has_published_in_current_term node"
  show "publications_accepted new_state node = current_published_history new_state node
        \<or> publications_accepted new_state node = tl (current_published_history new_state node)"
  proof (cases "node = candidate")
    case True
    with act[unfolded new.has_published_in_current_term_def] current_published_history_of_winner[OF elected] base
    have False by simp
    then show ?thesis by simp
  next
    case False
    then show ?thesis
      using act ok current_published_history_of_others
      unfolding old.current_published_history_accepted_def old.has_published_in_current_term_def
        new.has_published_in_current_term_def active_leader_def by auto
  qed
qed

end

context publish_step
begin

text \<open>
  Publishing leaves the elections and terms alone, so the bound is unchanged. The leader's current published
  history becomes the new publication (\<open>current_published_history_publish_same\<close>). It is then published, and its
  parent is the history that the leader has accepted. Every other node's current published history is unchanged.
\<close>

lemma current_published_history_publish_same:
  assumes finite: "old.finite_publications"
  assumes chain: "old.published_chain"
  assumes elected: "old.published_after_election"
  assumes next_finite: "new.finite_publications"
  assumes next_chain: "new.published_chain"
  assumes next_elected: "new.published_after_election"
  shows "current_published_history new_state leader = publication_history"
proof -
  let ?term = "current_term_of old_state leader"
  have new_in: "publication_history \<in> published_by new_state leader ?term"
    using published_meta unfolding published_by_def by simp
  have greatest: "ancestor_of other publication_history" if "other \<in> published_by new_state leader ?term" for other
  proof (cases "other = publication_history")
    case True
    then show ?thesis by simp
  next
    case False
    then have "other \<in> published_by old_state leader ?term" using that unfolding published_by_def by auto
    from extends[OF old.last_published_history_publication(2)[OF finite chain elected this]] tip
    show ?thesis by simp
  qed
  show ?thesis
    using new.last_published_history_eq[OF next_finite next_chain next_elected new_in ballI[OF greatest]] by simp
qed

lemma current_published_history_of_others:
  assumes "node \<noteq> leader"
  shows "current_published_history new_state node = current_published_history old_state node"
  using last_published_history_publish_other[OF published_meta(1) published_meta(2), of "(node,current_term_of old_state node)" old_state] assms
  by (simp add: new_state_def)

lemma current_published_history_published_publish:
  assumes ok: "old.current_published_history_published"
  assumes same: "current_published_history new_state leader = publication_history"
  shows "new.current_published_history_published"
proof (unfold new.current_published_history_published_def, intro allI impI)
  fix node
  assume act: "new.has_published_in_current_term node"
  show "current_published_history new_state node \<in> publications_sent new_state"
  proof (cases "node = leader")
    case True
    then show ?thesis using same by simp
  next
    case False
    then show ?thesis
      using act ok current_published_history_of_others
      unfolding old.current_published_history_published_def old.has_published_in_current_term_def
        new.has_published_in_current_term_def active_leader_def by auto
  qed
qed

lemma current_published_history_accepted_publish:
  assumes ok: "old.current_published_history_accepted"
  assumes same: "current_published_history new_state leader = publication_history"
  shows "new.current_published_history_accepted"
proof (unfold new.current_published_history_accepted_def, intro allI impI)
  fix node
  assume act: "new.has_published_in_current_term node"
  have parent: "tl publication_history = publications_accepted old_state leader" by (simp add: publication_history_def)
  show "publications_accepted new_state node = current_published_history new_state node
        \<or> publications_accepted new_state node = tl (current_published_history new_state node)"
  proof (cases "node = leader")
    case True
    then show ?thesis using same parent by simp
  next
    case False
    then show ?thesis
      using act ok current_published_history_of_others
      unfolding old.current_published_history_accepted_def old.has_published_in_current_term_def
        new.has_published_in_current_term_def active_leader_def by auto
  qed
qed

end

context accept_step
begin

lemma current_published_history_accepted_accept:
  assumes reach: "dynamic_reachable old_state"
  assumes ok: "old.current_published_history_accepted"
  shows "new.current_published_history_accepted"
proof -
  have eq: "old.has_published_in_current_term node \<Longrightarrow> publication_history = current_published_history old_state node"
    by (rule old.accept_at_current_published_history[OF reach ok _ pub cur position])
  show ?thesis using ok eq pub
    unfolding old.current_published_history_accepted_def new.current_published_history_accepted_def
      old.has_published_in_current_term_def new.has_published_in_current_term_def active_leader_def by auto
qed

end

context abstract_model
begin

lemma reachable_current_published_history_ok:
  assumes "dynamic_reachable abstract_state"
  shows "single_state.current_published_history_ok abstract_state"
  using assms
proof (induction rule: dynamic_reachable.induct)
  case boot
  interpret now: single_state initial_configuration bootstrapped .
  show ?case unfolding now.current_published_history_ok_defs by (simp add: active_leader_def bootstrapped_def)
next
  case (advance abstract_state next_abstract_state)
  interpret now: single_state initial_configuration abstract_state .
  from dynamic_invariants[OF advance.hyps(1)] have messages_ok_fact: "now.messages_ok" and leadership_ok_fact: "now.leadership_ok" by auto
  note bounded = now.current_published_history_ok_elections_term_bounded[OF advance.IH]
  note published = now.current_published_history_ok_current_published_history_published[OF advance.IH]
  note accepted = now.current_published_history_ok_current_published_history_accepted[OF advance.IH]
  from advance.hyps(2) show ?case
  proof (cases rule: transition.cases)
    case (start_join voter new_term candidate)
    interpret step: start_join_step initial_configuration abstract_state next_abstract_state voter candidate new_term
      by unfold_locales (rule start_join(2) | simp add: start_join(1))+
    show ?thesis
      using step.elections_term_bounded_start_join[OF bounded]
        step.current_published_history_published_start_join[OF bounded published]
        step.current_published_history_accepted_start_join[OF bounded accepted]
      unfolding step.new.current_published_history_ok_def by simp
  next
    case (win_election candidate voters)
    interpret step: win_election_step initial_configuration abstract_state next_abstract_state candidate voters
      by unfold_locales (rule win_election(2) win_election(3) win_election(4) win_election(5) win_election(6) | simp add: win_election(1))+
    have base: "term_of_tip_of (publications_accepted abstract_state candidate) < current_term_of abstract_state candidate"
      by (rule step.new_election_base[OF now.messages_ok_accepted_history_published[OF messages_ok_fact]
            now.messages_ok_accepted_term_current[OF messages_ok_fact] now.messages_ok_join_one_candidate_per_term[OF messages_ok_fact]
            now.leadership_ok_published_voted_quorum[OF leadership_ok_fact] now.leadership_ok_published_after_election[OF leadership_ok_fact]])
    show ?thesis
      using step.elections_term_bounded_win[OF bounded]
        step.current_published_history_published_win[OF published now.leadership_ok_published_after_election[OF leadership_ok_fact] base]
        step.current_published_history_accepted_win[OF accepted now.leadership_ok_published_after_election[OF leadership_ok_fact] base]
      unfolding step.new.current_published_history_ok_def by simp
  next
    case (publish leader version new_config voters new_publication_history)
    interpret step: publish_step initial_configuration abstract_state next_abstract_state leader version new_config voters
        "hd new_publication_history" new_publication_history
      by unfold_locales (rule publish(2) publish(3) publish(4) publish(5) publish(6) publish(7) | simp add: publish(8) publish(1))+
    note next_invariants = dynamic_invariants[OF dynamic_reachable.advance[OF advance.hyps(1,2)]]
    have same: "current_published_history next_abstract_state leader = new_publication_history"
      by (rule step.current_published_history_publish_same[OF now.leadership_ok_finite_publications[OF leadership_ok_fact]
            now.leadership_ok_published_chain[OF leadership_ok_fact] now.leadership_ok_published_after_election[OF leadership_ok_fact]
            step.new.leadership_ok_finite_publications[OF next_invariants[THEN conjunct2, THEN conjunct2]]
            step.new.leadership_ok_published_chain[OF next_invariants[THEN conjunct2, THEN conjunct2]]
            step.new.leadership_ok_published_after_election[OF next_invariants[THEN conjunct2, THEN conjunct2]]])
    have bounded_next: "step.new.elections_term_bounded"
      using bounded unfolding now.elections_term_bounded_def step.new.elections_term_bounded_def by simp
    show ?thesis
      using bounded_next step.current_published_history_published_publish[OF published same]
        step.current_published_history_accepted_publish[OF accepted same]
      unfolding step.new.current_published_history_ok_def by simp
  next
    case (accept publication_history node)
    interpret step: accept_step initial_configuration abstract_state next_abstract_state node publication_history
      by unfold_locales (rule accept(2) accept(3) accept(4) | simp add: accept(1))+
    have bounded_next: "step.new.elections_term_bounded"
      using bounded unfolding now.elections_term_bounded_def step.new.elections_term_bounded_def by simp
    have published_next: "step.new.current_published_history_published"
      using published unfolding now.current_published_history_published_def step.new.current_published_history_published_def
        now.has_published_in_current_term_def step.new.has_published_in_current_term_def active_leader_def
      by (simp add: step.unchanged_by_accept)
    have accepted_next: "step.new.current_published_history_accepted"
      by (rule step.current_published_history_accepted_accept[OF advance.hyps(1) accepted])
    show ?thesis using bounded_next published_next accepted_next unfolding step.new.current_published_history_ok_def by simp
  next
    case (commit leader publication_history)
    interpret step: commit_step initial_configuration abstract_state next_abstract_state publication_history
      by unfold_locales (rule commit(4) commit(7) | simp add: commit(1))+
    show ?thesis
      using advance.IH unfolding now.current_published_history_ok_defs step.new.current_published_history_ok_defs active_leader_def
      by (auto simp: step.new_state_def)
  next
    case (apply_commit node)
    interpret step: apply_commit_step initial_configuration abstract_state next_abstract_state node
      by unfold_locales (rule apply_commit(2) | simp add: apply_commit(1))+
    show ?thesis
      using advance.IH unfolding now.current_published_history_ok_defs step.new.current_published_history_ok_defs active_leader_def
      by (auto simp: step.new_state_def)
  qed
qed

end

end
