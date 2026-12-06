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
              \<and> normalized (on_disk_position other) = normalized (on_disk_position (java_persisted_state state node))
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
        \<and> normalized (on_disk_position other) = normalized (on_disk_position (java_persisted_state state node))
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
               \<and> normalized (on_disk_position other) = normalized (on_disk_position (java_persisted_state state node))
               \<and> (on_disk_accepted_configuration (java_persisted_state state node) \<noteq> stale_config \<longrightarrow> other = java_persisted_state state node)"
      by (rule glb_tie[where store = "java_copies state node" and recorded = "java_recorded state node"
                        and persisted_state = "java_persisted_state state node" and messages = "java_messages state"];
          use boot copy_ok holds gp g in blast)
    show "on_disk_term other = on_disk_term (java_persisted_state state node)
          \<and> on_disk_state_order other = on_disk_state_order (java_persisted_state state node)
          \<and> on_disk_accepted_configuration other = on_disk_accepted_configuration (java_persisted_state state node)
          \<and> on_disk_committed_configuration other = on_disk_committed_configuration (java_persisted_state state node)
          \<and> normalized (on_disk_position other) = normalized (on_disk_position (java_persisted_state state node))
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
  \<open>derived_persisted_state\<close> of the copies on its recorded paths and the persisted state are a \<open>stale_tie\<close>: the same except possibly in \<open>on_disk_value\<close> and the
  unnormalized position at term zero of a stale persisted state (\<open>derived_persisted_state_stale_tie\<close>, with \<open>stale_copies_ok\<close>).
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

end

