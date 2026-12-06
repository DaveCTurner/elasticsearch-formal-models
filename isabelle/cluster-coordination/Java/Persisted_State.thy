theory Persisted_State
  imports Refinement
begin

section \<open>The persisted state is the greatest lower bound of the copies on the recorded paths\<close>

text \<open>
  \<^bold>\<open>Purpose.\<close> The model stores the persisted state of every node (\<open>paths_persisted_state\<close>). The aim of the later sessions is to
  remove that field and to derive the on-disk state from what the paths hold, with no ghost field. This theory proves, as invariants of
  every reachable state and without changing the model, that the derivation is justified: for a node that is running with a
  role that is not coordinating-only, the persisted state is the greatest lower bound of the copies that its recorded paths hold.
  It is the on-disk state that every legal restart is guaranteed to read at least, because a legal restart is given one recorded
  path (\<open>restart_paths_ok\<close>).

  Everything here is a proof device. The Java source has neither a recorded set nor a derived persisted state: \<open>PersistedClusterStateService\<close>
  keeps a copy under each path, and a restart reads the best of those that it is given. The derived persisted state is a statement about
  these copies, not a field of the implementation.

  The definitions (\<open>path_on_disk_state\<close>, \<open>on_disk_state_below\<close>, \<open>glb_of_paths\<close>, \<open>derived_persisted_state\<close>) and the tie lemmas (\<open>ahead_any_tie\<close>,
  \<open>glb_tie\<close>) are in \<open>Data_Paths\<close>. The invariant \<open>derived_ok\<close> that justifies the derivation is proved in \<open>Copies\<close> with the
  other invariants (\<open>derived_ok_call\<close>, assumed by \<open>copies_state\<close>) and exported by \<open>java_derived_ok\<close> in \<open>Refinement\<close>. This
  theory states what it says about the derived persisted state.
\<close>

section \<open>What the invariant says about the derived persisted state\<close>

text \<open>
  \<^bold>\<open>The derived persisted state of a running node that is not coordinating-only.\<close> \<open>persisted_state_derived state node\<close> says that the persisted state
  of \<open>node\<close> is a greatest lower bound of the copies on its recorded paths (\<open>glb_of_paths\<close>): it is below every one of them, in
  rank and in term, and it is exactly the copy that some recorded path holds (or the empty on-disk state, if every recorded path is empty
  and the persisted state is the empty on-disk state). This is exact: not up to a tie. What is only up to a tie is the \<^emph>\<open>function\<close> that
  chooses a greatest lower bound from the copies, because the copies of two recorded paths can tie in rank and in term and differ
  elsewhere (see \<open>glb_tie\<close> and \<open>derived_persisted_state\<close> in \<open>Data_Paths\<close>).
\<close>

definition persisted_state_derived :: "java_state \<Rightarrow> node \<Rightarrow> bool" where
  "persisted_state_derived state node \<longleftrightarrow>
    glb_of_paths
        (java_copies state node)
        (java_recorded state node)
        (java_persisted_state state node)"

lemma derived_at_glb:
  assumes derived: "derived_at state node" and recorded: "recorded_ok state"
  assumes running: "java_running state node" and role: "node_role (java_memory state node) \<noteq> Coordinating_Only"
  shows "java_recorded state node = java_active state node
         \<and> java_active state node \<noteq> {}
         \<and> persisted_state_derived state node"
proof -
  have started: "java_started state node" using running by simp
  from derived running role have facts: "java_recorded state node = java_active state node"
    "java_unwritten state node \<noteq> {}" "java_unwritten state node \<subseteq> java_active state node"
    "\<forall>path\<in>java_unwritten state node. path_on_disk_state (java_copies state node) path = java_persisted_state state node"
    unfolding derived_at_def by blast+
  from facts(2) obtain path where path: "path \<in> java_unwritten state node" by blast
  have in_recorded: "path \<in> java_recorded state node" using path facts(1,3) by blast
  have "glb_of_paths
            (java_copies state node)
            (java_recorded state node)
            (java_persisted_state state node)"
    unfolding glb_of_paths_def
    using in_recorded recorded_ok_below[OF recorded started] facts(4) path by blast
  then show ?thesis using facts(1) in_recorded unfolding persisted_state_derived_def by auto
qed


text \<open>
  \<^bold>\<open>The theorem for the reachable states.\<close> For a node that is running with a role that is not coordinating-only:
  (1) its recorded paths are its active paths, and it has one; (2) with no write pending every active path holds exactly
  the persisted state (or no copy, if the persisted state is the empty on-disk state), and with a write pending that is not yet
  complete, some path is remaining, every remaining path is active and holds exactly the persisted state, and every path of
  the write that is not remaining holds the target of the write (the progress invariant); (3) the persisted state is a greatest
  lower bound of the recorded copies (\<open>persisted_state_derived\<close>), and \<open>derived_persisted_state\<close> of them is equal to it up to a stale tie.
\<close>

theorem java_persisted_state_derived:
  assumes reach: "java_reachable initial_configuration state"
  assumes running: "java_running state node" and role: "node_role (java_memory state node) \<noteq> Coordinating_Only"
  shows "java_recorded state node = java_active state node
         \<and> java_active state node \<noteq> {}
         \<and> (java_pending state node = None \<longrightarrow>
              (\<forall>path\<in>java_active state node. path_on_disk_state (java_copies state node) path = java_persisted_state state node))
         \<and> (\<forall>action. java_pending state node = Some action \<longrightarrow>
              java_remaining state node \<noteq> {}
              \<and> java_remaining state node \<subseteq> java_active state node
              \<and> (\<forall>path\<in>java_remaining state node. path_on_disk_state (java_copies state node) path = java_persisted_state state node)
              \<and> (\<forall>target. java_target state node = Some target \<longrightarrow>
                   (\<forall>path\<in>writer_paths state action. path \<notin> java_remaining state node \<longrightarrow>
                      java_copies state node path = Some target)))
         \<and> persisted_state_derived state node
         \<and> (\<forall>other. glb_of_paths (java_copies state node) (java_recorded state node) other \<longrightarrow>
              on_disk_term other = on_disk_term (java_persisted_state state node)
              \<and> on_disk_state_order other = on_disk_state_order (java_persisted_state state node)
              \<and> on_disk_accepted_configuration other = on_disk_accepted_configuration (java_persisted_state state node)
              \<and> on_disk_committed_configuration other = on_disk_committed_configuration (java_persisted_state state node)
              \<and> on_disk_position other = on_disk_position (java_persisted_state state node)
              \<and> (on_disk_accepted_configuration (java_persisted_state state node) \<noteq> stale_config \<longrightarrow> other = java_persisted_state state node))"
proof -
  from java_invariants[OF reach] have inv: "copies_ok initial_configuration state" "recorded_ok state"
    "writer_progress_ok state" by blast+
  have derived: "derived_at state node" using java_derived_ok[OF reach] unfolding derived_ok_def by blast
  from java_invariants[OF reach] obtain abstract_state where
    "abstract_model.abstract_reachable initial_configuration abstract_state" by blast
  then have boot: "initial_configuration \<noteq> {}" using abstract_model.abstract_reachable_nonempty by blast
  note glb = derived_at_glb[OF derived inv(2) running role]
  from derived running role have facts: "java_unwritten state node \<noteq> {}"
    "java_unwritten state node \<subseteq> java_active state node"
    "\<forall>path\<in>java_unwritten state node. path_on_disk_state (java_copies state node) path = java_persisted_state state node"
    unfolding derived_at_def by blast+
  have started: "java_started state node" using running by simp
  have copy_ok: "\<And>path copy. java_copies state node path = Some copy \<Longrightarrow>
        on_disk_state_order copy < on_disk_state_order (java_persisted_state state node)
        \<or> ahead_any
              initial_configuration
              (java_messages state)
              (java_persisted_state state node)
              copy"
    using inv(1) unfolding copies_ok_def by blast
  have holds: "recorded_holds
                   (java_copies state node)
                   (java_recorded state node)
                   (java_persisted_state state node)"
    using inv(2) started unfolding recorded_ok_def by blast
  have ties: "\<And>other. glb_of_paths (java_copies state node) (java_recorded state node) other \<Longrightarrow>
        on_disk_term other = on_disk_term (java_persisted_state state node)
        \<and> on_disk_state_order other = on_disk_state_order (java_persisted_state state node)
        \<and> on_disk_accepted_configuration other = on_disk_accepted_configuration (java_persisted_state state node)
        \<and> on_disk_committed_configuration other = on_disk_committed_configuration (java_persisted_state state node)
        \<and> on_disk_position other = on_disk_position (java_persisted_state state node)
        \<and> (on_disk_accepted_configuration (java_persisted_state state node) \<noteq> stale_config \<longrightarrow> other = java_persisted_state state node)"
  proof -
    fix other
    assume g: "glb_of_paths (java_copies state node) (java_recorded state node) other"
    have gp: "glb_of_paths
                  (java_copies state node)
                  (java_recorded state node)
                  (java_persisted_state state node)"
      using glb unfolding persisted_state_derived_def by blast
    have tie: "on_disk_state_order other = on_disk_state_order (java_persisted_state state node)
               \<and> on_disk_term other = on_disk_term (java_persisted_state state node)
               \<and> on_disk_accepted_configuration other = on_disk_accepted_configuration (java_persisted_state state node)
               \<and> on_disk_committed_configuration other = on_disk_committed_configuration (java_persisted_state state node)
               \<and> on_disk_position other = on_disk_position (java_persisted_state state node)
               \<and> (on_disk_accepted_configuration (java_persisted_state state node) \<noteq> stale_config \<longrightarrow> other = java_persisted_state state node)"
      by (rule glb_tie[where store = "java_copies state node" and recorded = "java_recorded state node"
                        and persisted_state = "java_persisted_state state node" and messages = "java_messages state"];
          use boot copy_ok holds gp g in blast)
    show "on_disk_term other = on_disk_term (java_persisted_state state node)
          \<and> on_disk_state_order other = on_disk_state_order (java_persisted_state state node)
          \<and> on_disk_accepted_configuration other = on_disk_accepted_configuration (java_persisted_state state node)
          \<and> on_disk_committed_configuration other = on_disk_committed_configuration (java_persisted_state state node)
          \<and> on_disk_position other = on_disk_position (java_persisted_state state node)
          \<and> (on_disk_accepted_configuration (java_persisted_state state node) \<noteq> stale_config \<longrightarrow> other = java_persisted_state state node)"
      using tie by blast
  qed
  have none: "java_pending state node = None \<Longrightarrow>
      \<forall>path\<in>java_active state node. path_on_disk_state (java_copies state node) path = java_persisted_state state node"
    using facts(3) by (simp add: java_unwritten_def)
  have some: "\<And>action. java_pending state node = Some action \<Longrightarrow>
      java_remaining state node \<noteq> {}
      \<and> java_remaining state node \<subseteq> java_active state node
      \<and> (\<forall>path\<in>java_remaining state node. path_on_disk_state (java_copies state node) path = java_persisted_state state node)
      \<and> (\<forall>target. java_target state node = Some target \<longrightarrow>
           (\<forall>path\<in>writer_paths state action. path \<notin> java_remaining state node \<longrightarrow>
              java_copies state node path = Some target))"
  proof -
    fix action
    assume pending: "java_pending state node = Some action"
    then have unwritten: "java_unwritten state node = java_remaining state node" by (simp add: java_unwritten_def)
    show "java_remaining state node \<noteq> {}
          \<and> java_remaining state node \<subseteq> java_active state node
          \<and> (\<forall>path\<in>java_remaining state node. path_on_disk_state (java_copies state node) path = java_persisted_state state node)
          \<and> (\<forall>target. java_target state node = Some target \<longrightarrow>
               (\<forall>path\<in>writer_paths state action. path \<notin> java_remaining state node \<longrightarrow>
                  java_copies state node path = Some target))"
      using facts unwritten inv(3) pending unfolding writer_progress_ok_def writer_progress_at_def by auto
  qed
  show ?thesis using glb none some ties by blast
qed

text \<open>
  \<^bold>\<open>The derived persisted state is the persisted state up to a stale tie.\<close> For a node that is running with a role other than coordinating-only,
  \<open>derived_persisted_state\<close> of the copies on its recorded paths and the persisted state are a \<open>stale_tie\<close>: the same except possibly in \<open>on_disk_value\<close> of a stale persisted state (\<open>derived_persisted_state_stale_tie\<close>, with \<open>stale_copies_ok\<close>).
\<close>

theorem java_derived_persisted_state_tie:
  assumes reach: "java_reachable initial_configuration state"
  assumes running: "java_running state node" and role: "node_role (java_memory state node) \<noteq> Coordinating_Only"
  shows "stale_tie
             (java_messages state)
             (java_persisted_state state node)
             (derived_persisted_state (java_copies state node) (java_recorded state node))"
proof -
  from java_invariants[OF reach] obtain abstract_state where
    inv: "copies_ok initial_configuration state" "recorded_ok state" "stale_copies_ok state"
    and abstract_state: "abstract_model.abstract_reachable initial_configuration abstract_state" by blast
  then have boot: "initial_configuration \<noteq> {}" using abstract_model.abstract_reachable_nonempty by blast
  have started: "java_started state node" using running by simp
  have derived: "derived_at state node" using java_derived_ok[OF reach] unfolding derived_ok_def by blast
  note glb = derived_at_glb[OF derived inv(2) running role]
  have gp: "glb_of_paths
                (java_copies state node)
                (java_recorded state node)
                (java_persisted_state state node)"
    using glb unfolding persisted_state_derived_def by blast
  have holds: "recorded_holds
                   (java_copies state node)
                   (java_recorded state node)
                   (java_persisted_state state node)"
    using inv(2) started unfolding recorded_ok_def by blast
  show ?thesis
    by (rule derived_persisted_state_stale_tie[OF boot _ holds _ gp])
       (use inv(1,3) in \<open>auto simp: copies_ok_def stale_copies_ok_def\<close>)
qed

text \<open>
  \<^bold>\<open>The other started nodes.\<close> A node that is starting up, or that is running with the role of a coordinating-only node, has
  a persisted state that is a lower bound of every recorded copy (\<open>recorded_ok\<close>), so every greatest lower bound of the recorded
  copies is not below it: the derived persisted state is at least the persisted one. The persisted state need not be a copy of a recorded path:
  the recorded paths can hold copies above it. The derived persisted state is \<^emph>\<open>guaranteed\<close> to be above it when the write of a start, or the
  first commit of a coordinating-only node (which replaces its on-disk state), has reached every recorded path: then every recorded path
  holds the target of the write, and the derived persisted state is that target. This is the case that a later session simulates as a
  silent catch-up of the abstract node when the stored persisted state is removed.
\<close>

lemma derived_not_below:
  assumes recorded: "recorded_ok state" and started: "java_started state node"
  assumes glb: "glb_of_paths (java_copies state node) (java_recorded state node) derived"
  shows "on_disk_state_below (java_persisted_state state node) derived"
proof -
  from glb obtain path where "path \<in> java_recorded state node" "path_on_disk_state (java_copies state node) path = derived"
    unfolding glb_of_paths_def by blast
  then show ?thesis using recorded_ok_below[OF recorded started] by blast
qed

theorem java_derived_covered:
  assumes reach: "java_reachable initial_configuration state"
  assumes started: "java_started state node"
  assumes pending: "java_pending state node = Some action" "java_target state node = Some target"
  assumes covered: "java_recorded state node \<noteq> {}"
    "java_recorded state node \<subseteq> writer_paths state action - java_remaining state node"
  shows "glb_of_paths (java_copies state node) (java_recorded state node) target
         \<and> on_disk_state_below (java_persisted_state state node) target"
proof -
  from java_invariants[OF reach] have inv: "recorded_ok state" "writer_progress_ok state" by blast+
  have holds: "\<And>path. path \<in> java_recorded state node \<Longrightarrow> path_on_disk_state (java_copies state node) path = target"
  proof -
    fix path
    assume "path \<in> java_recorded state node"
    then have "path \<in> writer_paths state action" "path \<notin> java_remaining state node" using covered(2) by auto
    then have "java_copies state node path = Some target"
      using inv(2) pending unfolding writer_progress_ok_def writer_progress_at_def by blast
    then show "path_on_disk_state (java_copies state node) path = target" by (simp add: path_on_disk_state_def)
  qed
  obtain path where path: "path \<in> java_recorded state node" using covered(1) by blast
  have glb: "glb_of_paths (java_copies state node) (java_recorded state node) target"
    unfolding glb_of_paths_def using covered(1) holds path by auto
  show ?thesis using glb derived_not_below[OF inv(1) started glb] by blast
qed

section \<open>What the paths guarantee, against the stored persisted state\<close>

text \<open>
  \<^bold>\<open>The guarantee of a node.\<close> \<open>node_guarantee state node\<close> is the guarantee of the copies on the recorded paths of \<open>node\<close>. Three facts, all about reachable states and
  none a new invariant (they follow from \<open>recorded_ok\<close>, \<open>derived_ok\<close> and \<open>writer_progress_ok\<close>), say how it stands against the term and position of \<open>java_persisted_state\<close>.

  (1) \<open>java_guarantee_not_below\<close>: for every node that has started (running or starting up) the persisted state is not above the guarantee, in the term and in the position.

  (2) \<open>java_guarantee_running\<close>: for a node that is running with a role other than coordinating-only the guarantee \<^emph>\<open>is\<close> the term and position of the persisted state.

  (3) \<open>java_guarantee_holder\<close>: for every node that has started, the guarantee has the term of the persisted state exactly when no path is recorded or some recorded path holds that term, and
  the same for the position. So the guarantee is strictly above the persisted state in a component exactly when every recorded path holds a strictly greater value of that component. By (2) this
  happens only for a node that is starting up or is running with the role of a coordinating-only node (\<open>java_guarantee_gap_node\<close>). In such a state no more can be said in terms of the write that is pending: it
  is the covered state of \<open>java_derived_covered\<close> (every recorded path holds the target of the pending write, so the guarantee is the target, \<open>java_guarantee_covered\<close>), but it is not only that state.
  Two reasons. First, the guarantee can rise while a recorded path is still remaining, because the target of a restart can have a greater term than the
  copy that a recorded path holds (the term of a copy that a restart reads is the greatest term of any path that it is given, not that of the best copy), so the
  overwrite of the one recorded path that held the persisted state raises the guarantee although a recorded path has not been written. Second, a restart of a coordinating-only node
  drops the pending write and keeps the stored persisted state (\<open>java_finish_start\<close> stores \<open>java_persisted_state\<close> for a coordinating-only node, not what it read) and the recorded paths, so the gap can remain with nothing pending.
  So the exact form is the one of (3), with (1) and (2).
\<close>

lemma on_disk_state_below_position:
  assumes "on_disk_state_below low on_disk_state"
  shows "on_disk_position low \<le> on_disk_position on_disk_state"
  using assms unfolding on_disk_state_below_def on_disk_state_order_def by (auto simp: less_eq_prod_def)

lemma recorded_below_paths:
  assumes recorded: "recorded_ok state" and started: "java_started state node" and path: "path \<in> java_recorded state node"
  shows "on_disk_term (java_persisted_state state node) \<le> path_term (java_copies state node) path"
    "on_disk_position (java_persisted_state state node) \<le> path_position (java_copies state node) path"
  using recorded_ok_below[OF recorded started path] on_disk_state_below_position[OF recorded_ok_below[OF recorded started path]]
  unfolding on_disk_state_below_def path_term_def path_position_def by blast+

lemma recorded_empty_persisted_state:
  assumes recorded: "recorded_ok state" and started: "java_started state node" and empty: "java_recorded state node = {}"
  shows "java_persisted_state state node = no_on_disk_state"
  using recorded started empty unfolding recorded_ok_def recorded_holds_def by blast

lemma persisted_state_not_above_guarantee:
  assumes recorded: "recorded_ok state" and started: "java_started state node"
  shows "on_disk_term (java_persisted_state state node) \<le> fst (node_guarantee state node)
         \<and> on_disk_position (java_persisted_state state node) \<le> snd (node_guarantee state node)"
proof (cases "java_recorded state node = {}")
  case True
  then show ?thesis
    using recorded_empty_persisted_state[OF recorded started True]
    by (simp add: node_guarantee_def guarantee_of_paths_empty)
next
  case False
  obtain term_path where term_path: "term_path \<in> java_recorded state node"
    "path_term (java_copies state node) term_path = guarantee_term (java_copies state node) (java_recorded state node)"
    using guarantee_term_spec[OF False] by blast
  obtain position_path where position_path: "position_path \<in> java_recorded state node"
    "path_position (java_copies state node) position_path = guarantee_position (java_copies state node) (java_recorded state node)"
    using guarantee_position_spec[OF False] by blast
  show ?thesis
    using recorded_below_paths(1)[OF recorded started term_path(1)] recorded_below_paths(2)[OF recorded started position_path(1)]
      term_path(2) position_path(2)
    unfolding node_guarantee_def by simp
qed

theorem java_guarantee_not_below:
  assumes reach: "java_reachable initial_configuration state" and started: "java_started state node"
  shows "on_disk_term (java_persisted_state state node) \<le> fst (node_guarantee state node)
         \<and> on_disk_position (java_persisted_state state node) \<le> snd (node_guarantee state node)"
  using persisted_state_not_above_guarantee[OF _ started] java_invariants[OF reach] by blast

theorem java_guarantee_running:
  assumes reach: "java_reachable initial_configuration state"
  assumes running: "java_running state node" and role: "node_role (java_memory state node) \<noteq> Coordinating_Only"
  shows "node_guarantee state node = (on_disk_term (java_persisted_state state node), on_disk_position (java_persisted_state state node))"
proof -
  from java_invariants[OF reach] have recorded: "recorded_ok state" by blast
  have derived: "derived_at state node" using java_derived_ok[OF reach] unfolding derived_ok_def by blast
  have started: "java_started state node" using running by simp
  from derived running role have facts: "java_recorded state node = java_active state node"
    "java_unwritten state node \<noteq> {}" "java_unwritten state node \<subseteq> java_active state node"
    "\<forall>path\<in>java_unwritten state node. path_on_disk_state (java_copies state node) path = java_persisted_state state node"
    unfolding derived_at_def by blast+
  from facts(2) obtain path where path: "path \<in> java_unwritten state node" by blast
  have in_recorded: "path \<in> java_recorded state node" using path facts(1,3) by blast
  have holds: "path_term (java_copies state node) path = on_disk_term (java_persisted_state state node)"
    "path_position (java_copies state node) path = on_disk_position (java_persisted_state state node)"
    using facts(4) path unfolding path_term_def path_position_def by simp_all
  have nonempty: "java_recorded state node \<noteq> {}" using in_recorded by blast
  have "guarantee_term (java_copies state node) (java_recorded state node) = on_disk_term (java_persisted_state state node)"
    using guarantee_term_iff[OF nonempty recorded_below_paths(1)[OF recorded started]] in_recorded holds(1) by blast
  moreover have "guarantee_position (java_copies state node) (java_recorded state node) = on_disk_position (java_persisted_state state node)"
    using guarantee_position_iff[OF nonempty recorded_below_paths(2)[OF recorded started]] in_recorded holds(2) by blast
  ultimately show ?thesis unfolding node_guarantee_def guarantee_of_paths_def by simp
qed

theorem java_guarantee_holder:
  assumes reach: "java_reachable initial_configuration state" and started: "java_started state node"
  shows "fst (node_guarantee state node) = on_disk_term (java_persisted_state state node)
           \<longleftrightarrow> (java_recorded state node = {}
              \<or> (\<exists>path\<in>java_recorded state node. path_term (java_copies state node) path = on_disk_term (java_persisted_state state node)))"
    "snd (node_guarantee state node) = on_disk_position (java_persisted_state state node)
           \<longleftrightarrow> (java_recorded state node = {}
              \<or> (\<exists>path\<in>java_recorded state node. path_position (java_copies state node) path = on_disk_position (java_persisted_state state node)))"
proof -
  from java_invariants[OF reach] have recorded: "recorded_ok state" by blast
  show "fst (node_guarantee state node) = on_disk_term (java_persisted_state state node)
           \<longleftrightarrow> (java_recorded state node = {}
              \<or> (\<exists>path\<in>java_recorded state node. path_term (java_copies state node) path = on_disk_term (java_persisted_state state node)))"
  proof (cases "java_recorded state node = {}")
    case True
    then show ?thesis
      using recorded_empty_persisted_state[OF recorded started True]
      by (simp add: node_guarantee_def guarantee_of_paths_empty no_on_disk_state_def)
  next
    case False
    then show ?thesis
      using guarantee_term_iff[OF False recorded_below_paths(1)[OF recorded started]]
      by (simp add: node_guarantee_def)
  qed
  show "snd (node_guarantee state node) = on_disk_position (java_persisted_state state node)
           \<longleftrightarrow> (java_recorded state node = {}
              \<or> (\<exists>path\<in>java_recorded state node. path_position (java_copies state node) path = on_disk_position (java_persisted_state state node)))"
  proof (cases "java_recorded state node = {}")
    case True
    then show ?thesis
      using recorded_empty_persisted_state[OF recorded started True]
      by (simp add: node_guarantee_def guarantee_of_paths_empty no_on_disk_state_def)
  next
    case False
    then show ?thesis
      using guarantee_position_iff[OF False recorded_below_paths(2)[OF recorded started]]
      by (simp add: node_guarantee_def)
  qed
qed

theorem java_guarantee_gap_node:
  assumes reach: "java_reachable initial_configuration state" and started: "java_started state node"
  assumes gap: "node_guarantee state node \<noteq> (on_disk_term (java_persisted_state state node), on_disk_position (java_persisted_state state node))"
  shows "java_starting state node
         \<or> (java_running state node \<and> node_role (java_memory state node) = Coordinating_Only)"
proof (cases "java_running state node")
  case True
  then show ?thesis using java_guarantee_running[OF reach True] gap by blast
next
  case False
  then show ?thesis using started unfolding java_started_def java_running_def java_starting_def by blast
qed

text \<open>
  The covered state of \<open>java_derived_covered\<close>: every recorded path holds the target of the pending write, so the guarantee is the term and position of the target, which
  are not below those of the persisted state.
\<close>

theorem java_guarantee_covered:
  assumes reach: "java_reachable initial_configuration state"
  assumes started: "java_started state node"
  assumes pending: "java_pending state node = Some action" "java_target state node = Some target"
  assumes covered: "java_recorded state node \<noteq> {}"
    "java_recorded state node \<subseteq> writer_paths state action - java_remaining state node"
  shows "node_guarantee state node = (on_disk_term target, on_disk_position target)"
    "on_disk_term (java_persisted_state state node) \<le> on_disk_term target"
    "on_disk_position (java_persisted_state state node) \<le> on_disk_position target"
proof -
  from java_invariants[OF reach] have inv: "writer_progress_ok state" by blast
  have holds: "\<And>path. path \<in> java_recorded state node \<Longrightarrow> path_on_disk_state (java_copies state node) path = target"
  proof -
    fix path
    assume "path \<in> java_recorded state node"
    then have "path \<in> writer_paths state action" "path \<notin> java_remaining state node" using covered(2) by auto
    then have "java_copies state node path = Some target"
      using inv pending unfolding writer_progress_ok_def writer_progress_at_def by blast
    then show "path_on_disk_state (java_copies state node) path = target" by (simp add: path_on_disk_state_def)
  qed
  show "node_guarantee state node = (on_disk_term target, on_disk_position target)"
    unfolding node_guarantee_def by (rule guarantee_of_paths_const[OF covered(1) holds])
  then show "on_disk_term (java_persisted_state state node) \<le> on_disk_term target"
    "on_disk_position (java_persisted_state state node) \<le> on_disk_position target"
    using java_guarantee_not_below[OF reach started] by simp_all
qed

section \<open>The guarantee as an on-disk state\<close>

text \<open>
  \<^bold>\<open>A term and a position are not enough.\<close> The stored persisted state of a coordinating-only or starting node must, when the guarantee of the recorded paths rises, be replaced by a state
  that has the guaranteed term and position. It cannot be a stale state with that term and position and nothing else, because the persisted state of a node is a lower bound of every
  recorded copy in the order of copies (\<open>recorded_holds\<close>), and that order sees more than the position: whether the accepted configuration is empty, whether the state is committed, and
  whether it is stale (\<open>on_disk_state_order\<close>). Recorded copies at the guaranteed position can differ in these (a copy that has the commit and a copy that does not, a copy that is stale and
  one that is not), and a restart that is given only the lower copies reads one of them, and reads a state that is below a stale persisted state, which is not \<open>ahead_ok\<close> of it, so the
  contract of a restart (\<open>start_target\<close>) would not hold. The state must be below every recorded copy in rank, and it must be a state that a restart could have read from the copies
  (\<open>ahead_ok\<close> of the old persisted state), or the simulation of the rise by a silent catch-up of the abstract node (\<open>restart_catch_up_started\<close>) would not apply.

  \<open>guarantee_state store paths\<close> is that state: a copy on \<open>paths\<close> of least rank, whose term is the least term of the copies on \<open>paths\<close> (\<open>guarantee_term\<close>), and the empty on-disk state if no path is given
  or some path holds nothing. Its position is therefore the least position (\<open>guarantee_position\<close>, rank begins with the position), and its term is the guaranteed term, so
  the pair of the guarantee is its term and position. Which copy of least rank it is does not matter: copies of one rank at one position can differ only in the value of a stale copy,
  and in the term, which is replaced (\<open>nonstale_agree_ok\<close>). The value is a value that a node holds in some copy, so it is a published one.

  It needs the copies to be finite (a least rank among infinitely many is not known to exist), which holds in every reachable state (\<open>copies_finite\<close>).
\<close>

lemma guarantee_state_best:
  assumes nonempty: "paths \<noteq> {}" and some: "\<And>path. path \<in> paths \<Longrightarrow> store path \<noteq> None" and fin: "finite (ran store)"
  shows "\<exists>best. guarantee_state store paths = best\<lparr>on_disk_term := guarantee_term store paths\<rparr>
                \<and> (\<exists>path\<in>paths. store path = Some best)
                \<and> (\<forall>path\<in>paths. \<forall>copy. store path = Some copy \<longrightarrow> on_disk_state_order best \<le> on_disk_state_order copy)"
proof -
  let ?candidates = "{copy. \<exists>path\<in>paths. store path = Some copy}"
  have fin_candidates: "finite ?candidates" by (rule finite_subset[OF _ fin]) (auto simp: ran_def)
  have candidates_nonempty: "?candidates \<noteq> {}"
  proof -
    obtain path where path: "path \<in> paths" using nonempty by blast
    obtain copy where "store path = Some copy" using some[OF path] by (cases "store path") auto
    then show ?thesis using path by blast
  qed
  obtain selected where selected: "selected \<in> ?candidates"
    and least: "\<And>other. other \<in> ?candidates \<Longrightarrow> on_disk_state_order selected \<le> on_disk_state_order other"
    by (rule position_minimum[OF fin_candidates candidates_nonempty, where rank = on_disk_state_order]) blast
  let ?property = "\<lambda>best. (\<exists>path\<in>paths. store path = Some best)
                          \<and> (\<forall>path\<in>paths. \<forall>copy. store path = Some copy \<longrightarrow> on_disk_state_order best \<le> on_disk_state_order copy)"
  have exists: "\<exists>best. ?property best" using selected least by blast
  have chosen: "?property (SOME best. ?property best)" by (rule someI_ex[OF exists])
  have not_special: "\<not> (paths = {} \<or> (\<exists>path\<in>paths. store path = None))" using nonempty some by blast
  have eq: "guarantee_state store paths = (SOME best. ?property best)\<lparr>on_disk_term := guarantee_term store paths\<rparr>"
    unfolding guarantee_state_def by (rule if_not_P[OF not_special])
  show ?thesis using eq chosen by blast
qed

text \<open>
  \<^bold>\<open>What the state is.\<close> If the paths hold copies that are legitimate for a persisted state \<open>persisted_state\<close> that is a lower bound of them (\<open>recorded_holds\<close>), then \<open>guarantee_state\<close> of the
  paths is ahead of \<open>persisted_state\<close> in the sense that a restart can read it (\<open>ahead_ok\<close>), is itself a lower bound of the copies in rank and in term (\<open>recorded_holds\<close>), and its term and
  position are the guarantee of the paths. The first makes the replacement of \<open>persisted_state\<close> by it a step that the persisted state of a node can take (\<open>persisted_state_step\<close>, so every copy
  stays legitimate, \<open>ahead_trans\<close>) and a restart of the abstract node (\<open>restart_catch_up_started\<close>), the second keeps \<open>recorded_ok\<close> and the contract of a restart.
\<close>

lemma guarantee_state_props_special:
  assumes holds: "recorded_holds store paths persisted_state"
  assumes special: "paths = {} \<or> (\<exists>path\<in>paths. store path = None)"
  shows "guarantee_state store paths = no_on_disk_state" "persisted_state = no_on_disk_state"
    "on_disk_term (guarantee_state store paths) = guarantee_term store paths"
    "on_disk_position (guarantee_state store paths) = guarantee_position store paths"
proof -
  show empty: "persisted_state = no_on_disk_state"
    using special holds unfolding recorded_holds_def by auto
  show state: "guarantee_state store paths = no_on_disk_state" using special by (simp add: guarantee_state_def)
  from special show "on_disk_term (guarantee_state store paths) = guarantee_term store paths"
  proof
    assume "paths = {}"
    then show ?thesis using state by (simp add: guarantee_term_def no_on_disk_state_def)
  next
    assume "\<exists>path\<in>paths. store path = None"
    then obtain path where path: "path \<in> paths" "store path = None" by blast
    then have nonempty: "paths \<noteq> {}" by blast
    have lower: "\<And>other. other \<in> paths \<Longrightarrow> 0 \<le> path_term store other" by simp
    have exists: "\<exists>other\<in>paths. path_term store other = 0"
      by (rule bexI[of _ path]) (use path in \<open>simp_all add: path_term_def path_on_disk_state_def no_on_disk_state_def\<close>)
    have "guarantee_term store paths = 0" by (rule iffD2[OF guarantee_term_iff[OF nonempty lower] exists])
    then show ?thesis using state by (simp add: no_on_disk_state_def)
  qed
  from special show "on_disk_position (guarantee_state store paths) = guarantee_position store paths"
  proof
    assume "paths = {}"
    then show ?thesis using state by (simp add: guarantee_position_def no_on_disk_state_def)
  next
    assume "\<exists>path\<in>paths. store path = None"
    then obtain path where path: "path \<in> paths" "store path = None" by blast
    then have nonempty: "paths \<noteq> {}" by blast
    have lower: "\<And>other. other \<in> paths \<Longrightarrow> position_zero \<le> path_position store other" by (rule position_zero_least)
    have exists: "\<exists>other\<in>paths. path_position store other = position_zero"
      by (rule bexI[of _ path]) (use path in \<open>simp_all add: path_position_def path_on_disk_state_def no_on_disk_state_def\<close>)
    have "guarantee_position store paths = position_zero" by (rule iffD2[OF guarantee_position_iff[OF nonempty lower] exists])
    then show ?thesis using state by (simp add: no_on_disk_state_def)
  qed
qed

lemma guarantee_state_props_normal:
  assumes holds: "recorded_holds store paths persisted_state"
  assumes legit: "\<forall>path copy. store path = Some copy \<longrightarrow>
      on_disk_state_order copy < on_disk_state_order persisted_state
      \<or> ahead_any initial_configuration messages persisted_state copy"
  assumes fin: "finite (ran store)"
  assumes normal: "\<not> (paths = {} \<or> (\<exists>path\<in>paths. store path = None))"
  shows "ahead_ok initial_configuration messages persisted_state (guarantee_state store paths)"
    "recorded_holds store paths (guarantee_state store paths)"
    "on_disk_term (guarantee_state store paths) = guarantee_term store paths"
    "on_disk_position (guarantee_state store paths) = guarantee_position store paths"
proof -
  from normal have nonempty: "paths \<noteq> {}" and some: "\<And>path. path \<in> paths \<Longrightarrow> store path \<noteq> None" by auto
  obtain best where chosen: "guarantee_state store paths = best\<lparr>on_disk_term := guarantee_term store paths\<rparr>"
    and holder: "\<exists>path\<in>paths. store path = Some best"
    and least: "\<forall>path\<in>paths. \<forall>copy. store path = Some copy \<longrightarrow> on_disk_state_order best \<le> on_disk_state_order copy"
    using guarantee_state_best[OF nonempty some fin] by blast
  have copy_holds: "\<And>path copy. path \<in> paths \<Longrightarrow> store path = Some copy \<Longrightarrow>
      \<not> on_disk_state_order copy < on_disk_state_order persisted_state
      \<and> on_disk_term persisted_state \<le> on_disk_term copy"
    using holds unfolding recorded_holds_def by force
  obtain holder_path where holder_path: "holder_path \<in> paths" "store holder_path = Some best" using holder by blast
  have term_lower: "on_disk_term persisted_state \<le> guarantee_term store paths"
  proof -
    obtain term_path where term_path: "term_path \<in> paths" "path_term store term_path = guarantee_term store paths"
      using guarantee_term_spec[OF nonempty] by blast
    obtain copy where copy: "store term_path = Some copy" using some[OF term_path(1)] by blast
    show ?thesis using copy_holds[OF term_path(1) copy] term_path(2) copy by (simp add: path_term_def path_on_disk_state_def)
  qed
  have best_ahead: "ahead_any initial_configuration messages persisted_state best"
    using legit[rule_format, OF holder_path(2)] copy_holds[OF holder_path] by blast
  then obtain base later where base: "ahead_base initial_configuration messages persisted_state base"
    and best_eq: "best = base\<lparr>on_disk_term := later\<rparr>" unfolding ahead_any_def by blast
  show "ahead_ok initial_configuration messages persisted_state (guarantee_state store paths)"
    unfolding ahead_ok_def chosen best_eq using base term_lower by auto
  show "recorded_holds store paths (guarantee_state store paths)"
    unfolding recorded_holds_def chosen
  proof (rule conjI)
    show "paths = {} \<longrightarrow> best\<lparr>on_disk_term := guarantee_term store paths\<rparr> = no_on_disk_state" using nonempty by blast
  next
    show "\<forall>path\<in>paths.
            (\<exists>copy. store path = Some copy
                    \<and> \<not> on_disk_state_order copy < on_disk_state_order (best\<lparr>on_disk_term := guarantee_term store paths\<rparr>)
                    \<and> on_disk_term (best\<lparr>on_disk_term := guarantee_term store paths\<rparr>) \<le> on_disk_term copy)
            \<or> (store path = None
               \<and> best\<lparr>on_disk_term := guarantee_term store paths\<rparr> = no_on_disk_state)"
    proof (intro ballI)
      fix path
      assume path: "path \<in> paths"
      obtain copy where copy: "store path = Some copy" using some[OF path] by blast
      have "guarantee_term store paths \<le> on_disk_term copy"
        using guarantee_term_spec[OF nonempty, of store] path copy by (force simp: path_term_def path_on_disk_state_def)
      moreover have "\<not> on_disk_state_order copy < on_disk_state_order best" using least path copy by auto
      ultimately show "(\<exists>copy. store path = Some copy
                               \<and> \<not> on_disk_state_order copy < on_disk_state_order (best\<lparr>on_disk_term := guarantee_term store paths\<rparr>)
                               \<and> on_disk_term (best\<lparr>on_disk_term := guarantee_term store paths\<rparr>) \<le> on_disk_term copy)
                       \<or> (store path = None
                          \<and> best\<lparr>on_disk_term := guarantee_term store paths\<rparr> = no_on_disk_state)"
        using copy by auto
    qed
  qed
  show "on_disk_term (guarantee_state store paths) = guarantee_term store paths" using chosen by simp
  show "on_disk_position (guarantee_state store paths) = guarantee_position store paths"
  proof -
    have lower: "\<And>path. path \<in> paths \<Longrightarrow> on_disk_position best \<le> path_position store path"
    proof -
      fix path
      assume path: "path \<in> paths"
      obtain copy where copy: "store path = Some copy" using some[OF path] by blast
      show "on_disk_position best \<le> path_position store path"
        using on_disk_state_order_position_le[OF bspec[OF least path, rule_format, OF copy]] copy
        by (simp add: path_position_def path_on_disk_state_def)
    qed
    have exists: "\<exists>path\<in>paths. path_position store path = on_disk_position best"
      by (rule bexI[of _ holder_path]) (use holder_path in \<open>simp_all add: path_position_def path_on_disk_state_def\<close>)
    have "guarantee_position store paths = on_disk_position best" by (rule iffD2[OF guarantee_position_iff[OF nonempty lower] exists])
    then show ?thesis using chosen by simp
  qed
qed

lemma guarantee_state_props:
  assumes holds: "recorded_holds store paths persisted_state"
  assumes legit: "\<forall>path copy. store path = Some copy \<longrightarrow>
      on_disk_state_order copy < on_disk_state_order persisted_state
      \<or> ahead_any initial_configuration messages persisted_state copy"
  assumes fin: "finite (ran store)"
  shows "ahead_ok initial_configuration messages persisted_state (guarantee_state store paths)
         \<and> recorded_holds store paths (guarantee_state store paths)
         \<and> on_disk_term (guarantee_state store paths) = guarantee_term store paths
         \<and> on_disk_position (guarantee_state store paths) = guarantee_position store paths"
proof (cases "paths = {} \<or> (\<exists>path\<in>paths. store path = None)")
  case special: True
  note facts = guarantee_state_props_special[OF holds special]
  have "ahead_ok initial_configuration messages persisted_state (guarantee_state store paths)"
    unfolding facts(1,2) by (rule ahead_ok_persisted_state)
  moreover have "recorded_holds store paths (guarantee_state store paths)" using holds facts(1,2) by simp
  ultimately show ?thesis using facts(3,4) by blast
next
  case normal: False
  show ?thesis using guarantee_state_props_normal[OF holds legit fin normal] by blast
qed

text \<open>
  \<^bold>\<open>The guarantee state of a node.\<close> \<open>node_guarantee_state state node\<close> is \<open>guarantee_state\<close> of the recorded paths of \<open>node\<close>. For every node that has started, in every reachable state,
  it is ahead of the persisted state of the node (\<open>ahead_ok\<close>), well-formed, a lower bound of the recorded copies in rank and in term, and its term and position are the guarantee
  of the node (\<open>node_guarantee\<close>). This is the state that the stored persisted state of a coordinating-only or starting node takes when the guarantee of its recorded paths rises.
\<close>

theorem java_guarantee_state:
  assumes reach: "java_reachable initial_configuration state" and started: "java_started state node"
  shows "ahead_ok
             initial_configuration
             (java_messages state)
             (java_persisted_state state node)
             (node_guarantee_state state node)"
    "on_disk_state_wf (node_guarantee_state state node)"
    "recorded_holds
         (java_copies state node)
         (java_recorded state node)
         (node_guarantee_state state node)"
    "node_guarantee state node
     = (on_disk_term (node_guarantee_state state node), on_disk_position (node_guarantee_state state node))"
proof -
  from java_invariants[OF reach] have inv: "copies_ok initial_configuration state" "recorded_ok state" "copies_finite state" by blast+
  have holds: "recorded_holds
                   (java_copies state node)
                   (java_recorded state node)
                   (java_persisted_state state node)"
    using inv(2) started unfolding recorded_ok_def by blast
  have legit: "\<forall>path copy. java_copies state node path = Some copy \<longrightarrow>
      on_disk_state_order copy < on_disk_state_order (java_persisted_state state node)
      \<or> ahead_any initial_configuration (java_messages state) (java_persisted_state state node) copy"
    using inv(1) unfolding copies_ok_def by blast
  have fin: "finite (ran (java_copies state node))" using inv(3) unfolding copies_finite_def by blast
  note props = guarantee_state_props[OF holds legit fin]
  have p1: "ahead_ok
                initial_configuration
                (java_messages state)
                (java_persisted_state state node)
                (guarantee_state (java_copies state node) (java_recorded state node))"
    and p2: "recorded_holds
                 (java_copies state node)
                 (java_recorded state node)
                 (guarantee_state (java_copies state node) (java_recorded state node))"
    and p3: "on_disk_term (guarantee_state (java_copies state node) (java_recorded state node)) = guarantee_term (java_copies state node) (java_recorded state node)"
    and p4: "on_disk_position (guarantee_state (java_copies state node) (java_recorded state node)) = guarantee_position (java_copies state node) (java_recorded state node)"
    using props by blast+
  show ahead: "ahead_ok
                   initial_configuration
                   (java_messages state)
                   (java_persisted_state state node)
                   (node_guarantee_state state node)"
    using p1 unfolding node_guarantee_state_def .
  have wf: "on_disk_state_wf (java_persisted_state state node)" using inv(1) started unfolding copies_ok_def by blast
  show "on_disk_state_wf (node_guarantee_state state node)"
  proof -
    have "persisted_state_step
              initial_configuration
              (java_messages state)
              (java_persisted_state state node)
              (node_guarantee_state state node)"
      using ahead unfolding persisted_state_step_def by blast
    then show ?thesis by (rule on_disk_state_wf_persisted_state_step[OF wf])
  qed
  show "recorded_holds
            (java_copies state node)
            (java_recorded state node)
            (node_guarantee_state state node)"
    using p2 unfolding node_guarantee_state_def .
  show "node_guarantee state node
        = (on_disk_term (node_guarantee_state state node), on_disk_position (node_guarantee_state state node))"
    using p3 p4 unfolding node_guarantee_def node_guarantee_state_def guarantee_of_paths_def by simp
qed

section \<open>What the guarantee is at most, and that it does not fall\<close>

text \<open>
  \<^bold>\<open>The guarantee against the write that is pending and the startup state.\<close> The guarantee of a node (the least term and the least position of the copies on its recorded paths) is at most
  the target of a write that the node is making, in term and in position (\<open>java_guarantee_below_target\<close>): some recorded path is a path of the write (\<open>recorded_meets_ok\<close>), and
  a copy on a path of the write is at most the target (\<open>copies_bounded_ok\<close>). For a node that is running as a coordinating-only node and has not yet replaced
  its persisted state, it is at most the term and position that the node read when it started (\<open>java_guarantee_below_startup\<close>): some recorded path is active, and a copy on an active path is at most
  the startup term and position. These are the facts that the link needs of a stored persisted state that is raised to the guarantee: it stays at most the in-memory state of
  a coordinating-only node (\<open>persisted_state_link\<close>), and at most the target of a write at the last step (\<open>lifecycle_mono_call\<close>). For a node that is running with
  another role the guarantee is exactly its persisted state (\<open>java_guarantee_running\<close>), so there is nothing to add.
\<close>

theorem java_guarantee_below_target:
  assumes reach: "java_reachable initial_configuration state"
  assumes pending: "java_pending state node = Some action" "java_target state node = Some target"
  shows "pair_below (node_guarantee state node) (on_disk_term target, on_disk_position target)"
proof -
  from java_invariants[OF reach] have inv: "recorded_meets_ok state" "copies_bounded_ok state" by blast+
  have started: "java_started state node" by (rule java_pending_started) (simp add: pending)
  have bounded: "store_bounded
                     (java_copies state node)
                     (writer_paths state action)
                     (on_disk_term target)
                     (on_disk_position target)"
    using inv(2) pending unfolding copies_bounded_ok_def copies_bounded_at_def by blast
  have meet: "java_recorded state node = {}
              \<or> java_recorded state node \<inter> writer_paths state action \<noteq> {}"
    using inv(1) started pending(1) unfolding recorded_meets_ok_def recorded_meets_at_def by blast
  show ?thesis unfolding node_guarantee_def by (rule guarantee_below_bound[OF bounded meet])
qed

theorem java_guarantee_below_startup:
  assumes reach: "java_reachable initial_configuration state"
  assumes running: "java_running state node" and role: "node_role (java_memory state node) = Coordinating_Only"
  assumes startup: "startup_persisted (java_memory state node) = Some (startup_term, startup_position)"
  shows "pair_below (node_guarantee state node) (startup_term, startup_position)"
proof -
  from java_invariants[OF reach] have inv: "recorded_meets_ok state" "copies_bounded_ok state" by blast+
  have bounded: "store_bounded
                     (java_copies state node)
                     (java_active state node)
                     startup_term
                     startup_position"
    using inv(2) running role startup unfolding copies_bounded_ok_def copies_bounded_at_def by blast
  have meet: "java_recorded state node = {} \<or> java_recorded state node \<inter> java_active state node \<noteq> {}"
    using inv(1) running unfolding recorded_meets_ok_def recorded_meets_at_def by auto
  show ?thesis unfolding node_guarantee_def by (rule guarantee_below_bound[OF bounded meet])
qed

text \<open>
  \<^bold>\<open>The guarantee does not fall.\<close> For every reachable state and every call that the caller contract allows, the guarantee of a node that is started before and after the call is not below
  what it was, in term and in position (\<open>pair_below\<close>, the two components compared separately). This generalises \<open>lifecycle_mono_call\<close> (the persisted state does not go
  down) and \<open>java_guarantee_not_below\<close>. What holds per step: a call that is not a step of a write leaves the copies and the recorded paths of every node that stays started as they
  were (a start of a node that is not new, which must be a start as a coordinating-only node, keeps the recorded paths); the first step of a write, a failure and the first step of a
  start leave them too; a step of a write that is not the last replaces one copy on a path of the write with its target, and the guarantee is below the target (\<open>java_guarantee_below_target\<close>), so
  it does not fall; the last step makes every path of the write hold the target and the recorded paths those paths, so the guarantee becomes the target, which is not below the old guarantee.
\<close>

theorem java_node_guarantee_mono:
  assumes reach: "java_reachable initial_configuration state"
  assumes contract: "java_call state action \<noteq> state \<longrightarrow> caller_contract
                                                          initial_configuration
                                                          state
                                                          action"
  shows "java_started state node \<longrightarrow> java_started (java_call state action) node \<longrightarrow>
         pair_below (node_guarantee state node) (node_guarantee (java_call state action) node)"
proof -
  from java_invariants[OF reach] obtain abstract_state where inv: "copies_ok initial_configuration state" "recorded_ok state"
    "writer_target_ok state" "writer_progress_ok state" "values_published state"
    and abstract_state: "abstract_model.abstract_reachable initial_configuration abstract_state"
    "linked initial_configuration state abstract_state"
    and finite_inv: "copies_finite state" and derived_inv: "derived_ok state" and stale_inv: "stale_copies_ok state"
    and completed_inv: "completed_ok state" and agree_inv: "nonstale_agree_ok state"
    and meets_inv: "recorded_meets_ok state" and copies_bounded_inv: "copies_bounded_ok state" by blast
  have config: "initial_configuration \<subseteq> range ConfigNode" by (rule java_reachable_config[OF reach])
  have nonempty: "initial_configuration \<noteq> {}"
    using abstract_state(1) abstract_model.abstract_reachable_nonempty by blast
  have nonstale: "initial_configuration \<noteq> stale_config" using config by (auto simp: stale_config_def)
  interpret simulation initial_configuration state abstract_state by (unfold_locales; fact)
  interpret copies_state initial_configuration state abstract_state
    by (unfold_locales) (use inv finite_inv derived_inv stale_inv completed_inv agree_inv nonstale in simp_all)
  interpret copies_state_bounds initial_configuration state abstract_state
    by (unfold_locales) (use meets_inv copies_bounded_inv in simp_all)
  show ?thesis by (rule node_guarantee_mono_call[OF contract])
qed

text \<open>
  \<^bold>\<open>A restart reads at least the guarantee.\<close> A start that meets the contract of a restart (\<open>restart_contract\<close>: the paths meet the recorded paths, and what is read is what
  \<open>loadBestOnDiskState\<close> reads from them) reads a state that is \<open>ahead_ok\<close> of the guarantee state of the node (\<open>node_guarantee_state\<close>), not only of its persisted state (\<open>start_target\<close>).
  The guarantee state is \<open>ahead_ok\<close> of the persisted state (\<open>java_guarantee_state\<close>), so a copy that is legitimate for the persisted state is legitimate for it
  (\<open>ahead_trans\<close>), and the argument that a restart given a recorded path reads a legitimate state not below what the recorded copies guarantee (\<open>restart_paths_ok_read\<close>) applies to it:
  the guarantee state is a lower bound of the recorded copies in rank and in term (\<open>recorded_holds\<close>).
\<close>

theorem java_restart_reads_guarantee:
  assumes reach: "java_reachable initial_configuration state"
  assumes started: "java_started state node"
  assumes restart: "restart_contract state node paths read_state"
  shows "ahead_ok
             initial_configuration
             (java_messages state)
             (node_guarantee_state state node)
             read_state"
proof -
  from java_invariants[OF reach] have inv: "copies_ok initial_configuration state" "recorded_ok state" "values_published state" by blast+
  from java_invariants[OF reach] obtain abstract_state where
    abstract_state: "abstract_model.abstract_reachable initial_configuration abstract_state"
    "linked initial_configuration state abstract_state" by blast
  have config: "initial_configuration \<subseteq> range ConfigNode" by (rule java_reachable_config[OF reach])
  have boot: "initial_configuration \<noteq> {}" using abstract_state(1) abstract_model.abstract_reachable_nonempty by blast
  have nonstale: "initial_configuration \<noteq> stale_config" using config by (auto simp: stale_config_def)
  have unique: "wire_unique (java_messages state)" by (rule linkedD(4)[OF abstract_state(2)])
  have held: "claim_pair
                  (java_messages state)
                  (on_disk_position (java_persisted_state state node))
                  (on_disk_value (java_persisted_state state node))"
    using inv(3) started unfolding values_published_def by (blast intro: held_pair_claim)
  have wf: "on_disk_state_wf (java_persisted_state state node)" using inv(1) started unfolding copies_ok_def by blast
  note guarantee = java_guarantee_state[OF reach started]
  have step: "persisted_state_step
                  initial_configuration
                  (java_messages state)
                  (java_persisted_state state node)
                  (node_guarantee_state state node)"
    using guarantee(1) unfolding persisted_state_step_def by blast
  have legit: "\<forall>path copy. java_copies state node path = Some copy \<longrightarrow>
        on_disk_state_order copy < on_disk_state_order (node_guarantee_state state node)
        \<or> ahead_any
              initial_configuration
              (java_messages state)
              (node_guarantee_state state node)
              copy"
  proof (intro allI impI)
    fix path copy
    assume "java_copies state node path = Some copy"
    then have "on_disk_state_order copy < on_disk_state_order (java_persisted_state state node)
               \<or> ahead_any
                     initial_configuration
                     (java_messages state)
                     (java_persisted_state state node)
                     copy"
      using inv(1) unfolding copies_ok_def by blast
    from ahead_trans[OF unique boot nonstale held wf step this]
    show
      "on_disk_state_order copy < on_disk_state_order (node_guarantee_state state node)
       \<or> ahead_any
             initial_configuration
             (java_messages state)
             (node_guarantee_state state node)
             copy" .
  qed
  have above: "\<forall>path copy. java_copies state node path = Some copy \<longrightarrow>
                 \<not> on_disk_state_order copy < on_disk_state_order no_on_disk_state"
    using inv(2) started unfolding recorded_ok_def by blast
  from restart have paths_ok: "restart_paths_ok (java_recorded state node) paths"
    and read: "load_best_on_disk_state (java_copies state node) paths read_state"
    unfolding restart_contract_def by blast+
  show ?thesis
    by (rule restart_paths_ok_read[OF paths_ok guarantee(3) above legit read])
qed

end
