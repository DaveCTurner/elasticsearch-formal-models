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

section \<open>The guarantee of the recorded paths: a term and a position\<close>

text \<open>
  \<^bold>\<open>Why a pair.\<close> The value and the configurations of a stale copy are of no consequence, and non-stale copies of equal rank agree (\<open>nonstale_agree_ok\<close>), so what
  the recorded paths guarantee to a restart can be described by a term and a position alone. \<open>guarantee_of_paths store paths\<close> is the pair of the
  least term and the least position that the copies on \<open>paths\<close> hold, where a path that holds nothing counts as the empty on-disk state (\<open>path_on_disk_state\<close>), and
  the guarantee of no path is that of the empty on-disk state, term zero and the zero position. The two components are minimised \<^emph>\<open>separately\<close>, as \<open>messages_bounded_ok\<close> compares
  term and position separately. Separately, and not as the term and position of one least copy, is the right choice for the proofs, because the
  persisted state of a node has a lower bound in each component by \<open>recorded_holds\<close>, and each component of the guarantee is attained by some recorded path, but
  not necessarily by the same path (\<open>glb_of_paths\<close> asks for one path that attains both, which holds in the states that \<open>derived_at\<close> describes and not in all of the others).
  The term is a natural number, so its least is \<open>Inf\<close>; the least position exists because positions are ordered lexicographically by two natural numbers.
\<close>

lemma position_le_pair:
  fixes first second :: position
  shows "first \<le> second \<longleftrightarrow> (position_term first, position_version first) \<le> (position_term second, position_version second)"
  unfolding less_eq_position_ext_def less_eq_prod_def by (auto intro: less_imp_le)

lemma position_least_exists:
  fixes positions :: "position set"
  assumes "positions \<noteq> {}"
  shows "\<exists>least\<in>positions. \<forall>other\<in>positions. least \<le> other"
proof -
  let ?key = "\<lambda>position::position. (position_term position, position_version position)"
  obtain some_position where "some_position \<in> positions" using assms by blast
  then have "?key some_position \<in> ?key ` positions" by blast
  then have least_key: "(LEAST key. key \<in> ?key ` positions) \<in> ?key ` positions" by (rule LeastI)
  have below: "\<And>other. other \<in> positions \<Longrightarrow> (LEAST key. key \<in> ?key ` positions) \<le> ?key other"
  proof -
    fix other
    assume "other \<in> positions"
    then have "?key other \<in> ?key ` positions" by (rule imageI)
    then show "(LEAST key. key \<in> ?key ` positions) \<le> ?key other" by (rule Least_le)
  qed
  obtain least where least: "least \<in> positions" "?key least = (LEAST key. key \<in> ?key ` positions)"
    by (rule imageE[OF least_key]) (rule that, assumption, simp)
  show ?thesis
  proof (rule bexI[OF _ least(1)], intro ballI)
    fix other
    assume "other \<in> positions"
    then have "?key least \<le> ?key other" using below[of other] least(2) by simp
    then show "least \<le> other" by (rule position_le_pair[THEN iffD2])
  qed
qed

definition path_term :: "path_store \<Rightarrow> data_path \<Rightarrow> nat" where
  "path_term store path = on_disk_term (path_on_disk_state store path)"

definition path_position :: "path_store \<Rightarrow> data_path \<Rightarrow> position" where
  "path_position store path = on_disk_position (path_on_disk_state store path)"

definition guarantee_term :: "path_store \<Rightarrow> data_path set \<Rightarrow> nat" where
  "guarantee_term store paths = (if paths = {} then 0 else Inf (path_term store ` paths))"

definition guarantee_position :: "path_store \<Rightarrow> data_path set \<Rightarrow> position" where
  "guarantee_position store paths =
    (if paths = {} then position_zero
     else SOME least. (\<exists>path\<in>paths. path_position store path = least)
          \<and> (\<forall>path\<in>paths. least \<le> path_position store path))"

definition guarantee_of_paths :: "path_store \<Rightarrow> data_path set \<Rightarrow> nat \<times> position" where
  "guarantee_of_paths store paths = (guarantee_term store paths, guarantee_position store paths)"

lemma guarantee_of_paths_fst[simp]: "fst (guarantee_of_paths store paths) = guarantee_term store paths"
  by (simp add: guarantee_of_paths_def)

lemma guarantee_of_paths_snd[simp]: "snd (guarantee_of_paths store paths) = guarantee_position store paths"
  by (simp add: guarantee_of_paths_def)

lemma guarantee_term_spec:
  assumes "paths \<noteq> {}"
  shows "(\<exists>path\<in>paths. path_term store path = guarantee_term store paths)
         \<and> (\<forall>path\<in>paths. guarantee_term store paths \<le> path_term store path)"
proof -
  have attained: "guarantee_term store paths \<in> path_term store ` paths"
    unfolding guarantee_term_def using assms by (simp, intro Inf_nat_def1) blast
  have lower: "\<And>path. path \<in> paths \<Longrightarrow> guarantee_term store paths \<le> path_term store path"
    unfolding guarantee_term_def using assms by (auto intro!: cInf_lower bdd_belowI[of _ 0])
  show ?thesis using attained lower by auto
qed

lemma guarantee_position_spec:
  assumes "paths \<noteq> {}"
  shows "(\<exists>path\<in>paths. path_position store path = guarantee_position store paths)
         \<and> (\<forall>path\<in>paths. guarantee_position store paths \<le> path_position store path)"
proof -
  have exists: "\<exists>least. (\<exists>path\<in>paths. path_position store path = least)
                        \<and> (\<forall>path\<in>paths. least \<le> path_position store path)"
    using position_least_exists[of "path_position store ` paths"] assms by auto
  show ?thesis unfolding guarantee_position_def using assms someI_ex[OF exists] by simp
qed

lemma guarantee_of_paths_empty:
  "guarantee_of_paths store {} = (on_disk_term no_on_disk_state, on_disk_position no_on_disk_state)"
  by (simp add: guarantee_of_paths_def guarantee_term_def guarantee_position_def no_on_disk_state_def)

text \<open>
  If every path holds the same on-disk state then the guarantee is its term and position. If a lower bound is attained by some path then it is the least,
  and conversely (each component).
\<close>

lemma guarantee_of_paths_const:
  assumes nonempty: "paths \<noteq> {}" and same: "\<And>path. path \<in> paths \<Longrightarrow> path_on_disk_state store path = on_disk_state"
  shows "guarantee_of_paths store paths = (on_disk_term on_disk_state, on_disk_position on_disk_state)"
proof -
  obtain path_term_holder where holder: "path_term_holder \<in> paths"
    "path_term store path_term_holder = guarantee_term store paths" using guarantee_term_spec[OF nonempty] by blast
  obtain path_position_holder where holder_position: "path_position_holder \<in> paths"
    "path_position store path_position_holder = guarantee_position store paths" using guarantee_position_spec[OF nonempty] by blast
  show ?thesis
    using holder holder_position same unfolding guarantee_of_paths_def path_term_def path_position_def by simp
qed

lemma guarantee_term_iff:
  assumes nonempty: "paths \<noteq> {}" and lower: "\<And>path. path \<in> paths \<Longrightarrow> bound \<le> path_term store path"
  shows "guarantee_term store paths = bound \<longleftrightarrow> (\<exists>path\<in>paths. path_term store path = bound)"
proof
  assume "guarantee_term store paths = bound"
  then show "\<exists>path\<in>paths. path_term store path = bound" using guarantee_term_spec[OF nonempty] by metis
next
  assume "\<exists>path\<in>paths. path_term store path = bound"
  then obtain path where path: "path \<in> paths" "path_term store path = bound" by blast
  obtain other where other: "other \<in> paths" "path_term store other = guarantee_term store paths"
    using guarantee_term_spec[OF nonempty] by blast
  show "guarantee_term store paths = bound"
    using guarantee_term_spec[OF nonempty] path other lower[OF other(1)] by (metis order_antisym)
qed

lemma guarantee_position_iff:
  assumes nonempty: "paths \<noteq> {}" and lower: "\<And>path. path \<in> paths \<Longrightarrow> bound \<le> path_position store path"
  shows "guarantee_position store paths = bound \<longleftrightarrow> (\<exists>path\<in>paths. path_position store path = bound)"
proof
  assume "guarantee_position store paths = bound"
  then show "\<exists>path\<in>paths. path_position store path = bound" using guarantee_position_spec[OF nonempty] by metis
next
  assume "\<exists>path\<in>paths. path_position store path = bound"
  then obtain path where path: "path \<in> paths" "path_position store path = bound" by blast
  obtain other where other: "other \<in> paths" "path_position store other = guarantee_position store paths"
    using guarantee_position_spec[OF nonempty] by blast
  show "guarantee_position store paths = bound"
    using guarantee_position_spec[OF nonempty] path other lower[OF other(1)] by (metis order_antisym)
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

definition node_guarantee :: "java_state \<Rightarrow> node \<Rightarrow> nat \<times> position" where
  "node_guarantee state node = guarantee_of_paths (java_copies state node) (java_recorded state node)"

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

end

