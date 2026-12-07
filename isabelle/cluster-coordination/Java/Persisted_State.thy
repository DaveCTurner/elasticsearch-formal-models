theory Persisted_State
  imports Refinement
begin

section \<open>The persisted state is the greatest lower bound of the copies on the recorded paths\<close>

text \<open>
  \<^bold>\<open>Purpose.\<close> The model stores, for every node that reads it, what its recorded paths guarantee (\<open>paths_guaranteed\<close>, a function of the copies and the recorded set, \<open>java_guaranteed_field\<close>). The aim of the later sessions is to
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
  drops the pending write and keeps the stored persisted state (\<open>java_finish_start\<close> stores \<open>java_persisted_state\<close> for a coordinating-only node, not what it read; since E5b the start then sets it to the guarantee state of its recorded paths) and the recorded paths, so the gap can remain with nothing pending.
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
    and meets_inv: "recorded_meets_ok state" and copies_bounded_inv: "copies_bounded_ok state"
    and pending_inv: "pending_shape_ok state" by blast
  have config: "initial_configuration \<subseteq> range ConfigNode" by (rule java_reachable_config[OF reach])
  have nonempty: "initial_configuration \<noteq> {}"
    using abstract_state(1) abstract_model.abstract_reachable_nonempty by blast
  have nonstale: "initial_configuration \<noteq> stale_config" using config by (auto simp: stale_config_def)
  interpret simulation initial_configuration state abstract_state by (unfold_locales; fact)
  interpret copies_state initial_configuration state abstract_state
    by (unfold_locales) (use inv finite_inv derived_inv stale_inv completed_inv agree_inv pending_inv nonstale in simp_all)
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

section \<open>The stored persisted state of a starting or coordinating-only node is what the recorded paths guarantee\<close>

text \<open>
  \<^bold>\<open>The invariant (E4b3, E5b).\<close> The persisted state of a node that reads the stored one (\<open>stored_node\<close>: it is starting up, or it is running as a coordinating-only node) is the guarantee state of its
  recorded paths (\<open>node_guarantee_state\<close>): \<^emph>\<open>equal as a state\<close>, not only in term and position. Every step that makes a node read the stored state, or that changes what its recorded paths guarantee, stores
  it: the first step of a start (\<open>lifecycle_to_starting\<close> stores the guarantee state of its own paths), the start of a node that writes nothing (\<open>java_with_guarantee\<close> follows it), and every step of a
  write that is not the last (\<open>java_with_guarantee\<close>); the last step of a write stores the target, and every path of the write holds the target and is recorded by then, so the guarantee state is the target
  itself (\<open>guarantee_state_const\<close>). A call that does not write keeps the copies and the recorded paths of its node. The statement is about every reachable state and not a conjunct of \<open>java_invariants\<close>.
  For a node that is running with another role the persisted state is in memory, and its term and position are the guarantee (\<open>java_guarantee_running\<close>).
\<close>

lemma node_guarantee_state_same:
  assumes "java_copies next_state node = java_copies state node" "java_recorded next_state node = java_recorded state node"
  shows "node_guarantee_state next_state node = node_guarantee_state state node"
  using assms by (simp add: node_guarantee_state_def)

text \<open>
  Since E5d the persisted state of a node that reads the stored one is not a field of the model, so it needs no invariant: it is defined as the guarantee state of the recorded paths (\<open>java_persisted_state\<close>
  reads \<open>node_guarantee_state\<close> for a node that is starting up or running as a coordinating-only node), and \<open>java_persisted_state_stored\<close> says so. Every step that makes a node read it, or that changes
  what its recorded paths guarantee, changes the persisted state with them (the fused rise lemmas of \<open>Copies\<close> and \<open>simulate_persisted_rise\<close> in \<open>Disk\<close> say that this is a legitimate step).
\<close>

lemma java_stored_guarantee_state:
  assumes "stored_node state node"
  shows "java_persisted_state state node = node_guarantee_state state node"
  by (rule java_persisted_state_stored[OF assms])

text \<open>
  The term and position of the stored persisted state are the guarantee (\<open>java_stored_guarantee\<close>, E4b3): the consequence of the equality of states.
\<close>

theorem java_stored_guarantee:
  assumes reach: "java_reachable initial_configuration state"
  shows "stored_node state node \<Longrightarrow>
         node_guarantee state node = (on_disk_term (java_persisted_state state node), on_disk_position (java_persisted_state state node))"
proof -
  assume stored: "stored_node state node"
  then have started: "java_started state node"
    by (cases "java_node state node") (auto simp: stored_node_def java_started_def java_running_def java_starting_def)
  show ?thesis
    using java_stored_guarantee_state[OF stored] java_guarantee_state(4)[OF reach started] by simp
qed

end
