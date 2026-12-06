theory Persisted
  imports Refinement
begin

section \<open>The persisted disk is the greatest lower bound of the copies on the recorded paths\<close>

text \<open>
  \<^bold>\<open>Purpose.\<close> The model stores the persisted disk of every node (\<open>paths_persisted\<close>). The aim of the later sessions is to
  remove that field and to derive the disk from what the paths hold, with no ghost field. This theory proves, as invariants of
  every reachable state and without changing the model, that the derivation is justified: for a node that is running with a
  role that is not coordinating-only, the persisted disk is the greatest lower bound of the copies that its recorded paths hold.
  It is the disk that every legal restart is guaranteed to read at least, because a legal restart is given one recorded
  path (\<open>restart_paths_ok\<close>).

  Everything here is a proof device. The Java source has neither a recorded set nor a derived disk: \<open>PersistedClusterStateService\<close>
  keeps a copy under each path, and a restart reads the best of those that it is given. The derived disk is a statement about
  these copies, not a field of the implementation.

  \<^bold>\<open>The lower bound.\<close> \<open>path_disk store path\<close> is what a path holds, where a path that holds no copy counts as the empty disk
  (\<open>no_on_disk_state\<close>, which a restart reads from paths that hold nothing). \<open>disk_below low disk\<close> says that \<open>low\<close> is below
  \<open>disk\<close> in the order of copies (\<open>on_disk_state_order\<close>) and in the term. The two keys are those that a restart keeps (the best
  copy by rank, with the greatest term that any path holds), and the keys of \<open>restart_paths_ok_read\<close>.
  \<open>glb_of_paths store paths disk\<close> says that \<open>disk\<close> is a greatest lower bound of the copies on \<open>paths\<close>, a non-empty set:
  it is below every copy, and it \<^emph>\<open>is\<close> the copy (all of it) of some path. So the relation is not a bare minimum of
  two keys: some one path holds a copy that has the least rank and the least term at once.
\<close>

definition path_disk :: "path_store \<Rightarrow> data_path \<Rightarrow> on_disk_state" where
  "path_disk store path = (case store path of None \<Rightarrow> no_on_disk_state | Some disk \<Rightarrow> disk)"

definition disk_below :: "on_disk_state \<Rightarrow> on_disk_state \<Rightarrow> bool" where
  "disk_below low disk \<longleftrightarrow> on_disk_state_order low \<le> on_disk_state_order disk
                         \<and> disk_term low \<le> disk_term disk"

definition glb_of_paths :: "path_store \<Rightarrow> data_path set \<Rightarrow> on_disk_state \<Rightarrow> bool" where
  "glb_of_paths store paths disk \<longleftrightarrow>
    paths \<noteq> {}
    \<and> (\<forall>path\<in>paths. disk_below disk (path_disk store path))
    \<and> (\<exists>path\<in>paths. path_disk store path = disk)"

lemma disk_below_refl[simp]: "disk_below disk disk"
  by (simp add: disk_below_def)

lemma disk_below_trans: "disk_below first second \<Longrightarrow> disk_below second third \<Longrightarrow> disk_below first third"
  by (auto simp: disk_below_def)

text \<open>
  \<open>recorded_ok\<close> already says that the persisted disk is a lower bound of every recorded copy.
\<close>

lemma recorded_holds_below:
  assumes "recorded_holds store recorded persisted" "path \<in> recorded"
  shows "disk_below persisted (path_disk store path)"
  using assms unfolding recorded_holds_def disk_below_def path_disk_def by (auto simp: not_less)

lemma recorded_ok_below:
  assumes "recorded_ok state" "java_started state node" "path \<in> java_recorded state node"
  shows "disk_below (java_disk state node) (path_disk (java_copies state node) path)"
  using assms recorded_holds_below unfolding recorded_ok_def by blast

text \<open>
  \<^bold>\<open>The paths that a node has not written.\<close> \<open>java_unwritten state node\<close> is the set of active paths that still hold the
  persisted disk exactly: all the active paths while no write is pending, and the paths that the pending write has still to reach
  (\<open>java_remaining\<close>) while one is. \<open>derived_at state node\<close> is the invariant for a node that is running with a role that is
  not coordinating-only: its recorded paths are its active paths (a start that writes records the paths that it is given, which
  it makes active, and the last step of every write records the active paths), some active path has not been written, and
  every such path holds exactly the persisted disk (or nothing, if the persisted disk is the empty disk). The paths that have
  been written hold the target of the write (\<open>writer_progress_ok\<close>), which is not below the persisted disk (\<open>recorded_ok\<close>).
\<close>

definition java_unwritten :: "java_state \<Rightarrow> node \<Rightarrow> data_path set" where
  "java_unwritten state node =
    (if java_pending state node = None then java_active state node else java_remaining state node)"

definition derived_at :: "java_state \<Rightarrow> node \<Rightarrow> bool" where
  "derived_at state node \<longleftrightarrow>
    (java_running state node \<and> node_role (java_memory state node) \<noteq> Coordinating_Only \<longrightarrow>
       java_recorded state node = java_active state node
       \<and> java_unwritten state node \<noteq> {}
       \<and> java_unwritten state node \<subseteq> java_active state node
       \<and> (\<forall>path\<in>java_unwritten state node. path_disk (java_copies state node) path = java_disk state node))"

definition derived_ok :: "java_state \<Rightarrow> bool" where
  "derived_ok state \<longleftrightarrow> (\<forall>node. derived_at state node)"

lemma derived_ok_initial: "derived_ok java_initial"
  by (simp add: derived_ok_def derived_at_def java_running_def java_initial_def)

lemma derived_at_cong:
  assumes "java_node first node = java_node second node"
  shows "derived_at first node = derived_at second node"
  by (simp add: derived_at_def java_unwritten_def java_running_def java_memory_def java_recorded_def java_active_def
        java_pending_def java_remaining_def java_copies_def java_disk_def assms)

lemma derived_ok_update:
  assumes ok: "derived_ok state"
  assumes others: "\<And>other. other \<noteq> node \<Longrightarrow> java_node next_state other = java_node state other"
  assumes node: "derived_at next_state node"
  shows "derived_ok next_state"
  unfolding derived_ok_def
proof
  fix other
  show "derived_at next_state other"
  proof (cases "other = node")
    case True
    then show ?thesis using node by simp
  next
    case False
    then show ?thesis using derived_at_cong[OF others[OF False]] ok unfolding derived_ok_def by blast
  qed
qed

text \<open>
  A call that does not change the paths, the active paths, the recorded paths, the write or the persisted disk of a node,
  and not its role, keeps the invariant. The calls of a node that do not write are of this kind (\<open>plain_shape\<close>).
\<close>

lemma derived_ok_plain:
  assumes ok: "derived_ok state"
  assumes shape: "plain_shape state next_state node"
  assumes disk: "java_disk next_state node = java_disk state node"
  assumes role: "node_role (java_memory next_state node) = node_role (java_memory state node)"
  shows "derived_ok next_state"
  using shape
proof (unfold plain_shape_def, elim disjE conjE exE)
  assume "next_state = state"
  then show ?thesis using ok by simp
next
  fix new_disk new_memory new_messages
  assume running: "java_running state node"
    and next_eq: "next_state = (java_set state node new_disk new_memory)\<lparr>java_messages := new_messages\<rparr>"
  show ?thesis
  proof (rule derived_ok_update[OF ok, of node])
    fix other
    assume "other \<noteq> node"
    then show "java_node next_state other = java_node state other" using next_eq by simp
  next
    have old: "derived_at state node" using ok unfolding derived_ok_def by blast
    have next_running: "java_running next_state node" by (simp add: next_eq java_running_def java_set_def)
    show "derived_at next_state node"
    proof (cases "node_role (java_memory state node) = Coordinating_Only")
      case True
      then show ?thesis using role by (simp add: derived_at_def)
    next
      case False
      then have facts: "java_recorded state node = java_active state node
                        \<and> java_unwritten state node \<noteq> {}
                        \<and> java_unwritten state node \<subseteq> java_active state node
                        \<and> (\<forall>path\<in>java_unwritten state node.
                             path_disk (java_copies state node) path = java_disk state node)"
        using old running unfolding derived_at_def by blast
      have unwritten: "java_unwritten next_state node = java_unwritten state node"
        by (simp add: next_eq java_unwritten_def)
      have fields: "java_recorded next_state node = java_recorded state node"
        "java_active next_state node = java_active state node"
        "java_copies next_state node = java_copies state node"
        by (simp_all add: next_eq)
      show ?thesis
        using facts role disk next_running False unfolding derived_at_def
        by (simp add: unwritten fields)
    qed
  qed
qed


text \<open>
  A call that does not write leaves the role of the node that it changes as it was.
\<close>

lemma plain_call_role:
  assumes "\<not> write_step action" "\<not> is_start action" "\<And>node. action \<noteq> Java_Decommission node"
  shows "node_role (java_memory (java_call state action) (action_node action))
         = node_role (java_memory state (action_node action))"
proof (cases action)
  case (Java_Decommission node)
  then show ?thesis using assms(3)[of node] by simp
qed (use assms in \<open>simp_all add: Let_def java_put_def java_persist_def split: if_splits option.splits prod.splits\<close>)

text \<open>
  A start that writes nothing: a node that is coordinating-only (whose memory then has that role, so the invariant says
  nothing about it), or one that has never started, which records the paths that it is given, holds nothing on them, and
  persists the empty disk.
\<close>

lemma derived_ok_java_start:
  assumes ok: "derived_ok state"
  assumes role: "node_role memory \<noteq> Coordinating_Only \<Longrightarrow>
                   recorded = paths
                   \<and> paths \<noteq> {}
                   \<and> \<not> java_started state node
                   \<and> disk = no_on_disk_state"
  shows "derived_ok (java_start state node disk memory paths recorded)"
proof (rule derived_ok_update[OF ok, of node])
  fix other
  assume "other \<noteq> node"
  then show "java_node (java_start state node disk memory paths recorded) other = java_node state other" by simp
next
  show "derived_at (java_start state node disk memory paths recorded) node"
  proof (cases "node_role memory = Coordinating_Only")
    case True
    then show ?thesis by (simp add: derived_at_def)
  next
    case False
    from role[OF False] have facts: "recorded = paths" "paths \<noteq> {}" "\<not> java_started state node" "disk = no_on_disk_state"
      by simp_all
    have copies: "java_copies state node = (\<lambda>_. None)"
      using facts(3) by (cases "java_node state node") (simp_all add: java_copies_def java_started_def)
    show ?thesis
      using facts copies False
      by (simp add: derived_at_def java_unwritten_def path_disk_def)
  qed
qed

text \<open>
  The first step of a write that is not a start: the paths of the write are the active paths, and a node that has no write
  pending holds the persisted disk on all of them.
\<close>

lemma derived_ok_prepare_write:
  assumes ok: "derived_ok state"
  assumes started: "java_started state node"
  assumes none: "java_pending state node = None"
  shows "derived_ok (java_with_write
                         state
                         node
                         (Some (action, target))
                         (java_active state node)
                         False)"
proof (rule derived_ok_update[OF ok, of node])
  fix other
  assume "other \<noteq> node"
  then show "java_node (java_with_write
                            state
                            node
                            (Some (action, target))
                            (java_active state node)
                            False) other
             =
              java_node state other"
    by (simp add: java_node_with_write)
next
  have old: "derived_at state node" using ok unfolding derived_ok_def by blast
  show "derived_at (java_with_write
                        state
                        node
                        (Some (action, target))
                        (java_active state node)
                        False) node"
    using old none started by (simp add: derived_at_def java_unwritten_def)
qed

lemma derived_ok_to_starting:
  assumes ok: "derived_ok state" and started: "java_started state node"
  shows "derived_ok (java_to_starting state node action remaining)"
proof (rule derived_ok_update[OF ok, of node])
  fix other
  assume "other \<noteq> node"
  then show "java_node (java_to_starting state node action remaining) other = java_node state other"
    by (simp add: java_node_to_starting)
next
  show "derived_at (java_to_starting state node action remaining) node"
    using java_to_starting_same[OF started, of action remaining] by (simp add: derived_at_def java_running_def)
qed

text \<open>
  A step of a write that is not the last: it writes the target to one of the remaining paths and removes it. Every path that
  is still remaining holds what it held.
\<close>

lemma derived_ok_write_more:
  assumes ok: "derived_ok state"
  assumes pending: "java_pending state node = Some action"
  assumes path: "path \<in> java_remaining state node"
  assumes more: "java_remaining state node \<noteq> {path}"
  shows "derived_ok (java_with_write
                         (java_with_copies
                              state
                              node
                              ((java_copies state node)(path := Some target)))
                         node
                         (Some (action, target))
                         (java_remaining state node - {path})
                         False)"
proof (rule derived_ok_update[OF ok, of node])
  fix other
  assume "other \<noteq> node"
  then show "java_node (java_with_write
                            (java_with_copies
                                 state
                                 node
                                 ((java_copies state node)(path := Some target)))
                            node
                            (Some (action, target))
                            (java_remaining state node - {path})
                            False) other
             =
              java_node state other"
    by (simp add: java_node_with_write java_node_with_copies)
next
  have started: "java_started state node" by (rule java_pending_started) (simp add: pending)
  have old: "derived_at state node" using ok unfolding derived_ok_def by blast
  show "derived_at (java_with_write
                        (java_with_copies state node ((java_copies state node)(path := Some target)))
                        node
                        (Some (action, target))
                        (java_remaining state node - {path})
                        False) node"
  proof (cases "java_running state node \<and> node_role (java_memory state node) \<noteq> Coordinating_Only")
    case False
    then show ?thesis by (auto simp: derived_at_def)
  next
    case True
    then have facts: "java_recorded state node = java_active state node"
      "java_remaining state node \<noteq> {}" "java_remaining state node \<subseteq> java_active state node"
      "\<forall>other\<in>java_remaining state node. path_disk (java_copies state node) other = java_disk state node"
      using old pending unfolding derived_at_def java_unwritten_def by simp_all
    have rest: "java_remaining state node - {path} \<noteq> {}" using path more by blast
    have holds: "\<forall>other\<in>java_remaining state node - {path}.
                   path_disk ((java_copies state node)(path := Some target)) other = java_disk state node"
      using facts(4) by (auto simp: path_disk_def)
    show ?thesis
      using True facts(1,3) rest holds started
      by (auto simp: derived_at_def java_unwritten_def)
  qed
qed

text \<open>
  The last step of a write. The call has returned (\<open>completed\<close>), the node has no write pending, and every path of the write holds
  the target, which the node persists, and which are the recorded paths.
\<close>

lemma derived_ok_write_last:
  assumes ok: "derived_ok state"
  assumes started: "java_started completed node"
  assumes others: "\<And>other. other \<noteq> node \<Longrightarrow> java_node completed other = java_node state other"
  assumes active: "written = java_active completed node" "written \<noteq> {}"
  assumes holds: "\<And>path. path \<in> written \<Longrightarrow> path_disk new_copies path = java_disk completed node"
  shows "derived_ok (java_with_recorded
                         (java_with_copies
                              (java_with_write completed node None {} False)
                              node
                              new_copies)
                         node
                         written)"
proof (rule derived_ok_update[OF ok, of node])
  fix other
  assume "other \<noteq> node"
  then show "java_node (java_with_recorded
                            (java_with_copies
                                 (java_with_write completed node None {} False)
                                 node
                                 new_copies)
                            node
                            written) other
             =
              java_node state other"
    using others by (simp add: java_node_with_recorded java_node_with_copies java_node_with_write)
next
  show "derived_at (java_with_recorded
                        (java_with_copies
                             (java_with_write completed node None {} False)
                             node
                             new_copies)
                        node
                        written) node"
    using started active holds by (simp add: derived_at_def java_unwritten_def)
qed

lemma derived_ok_fails:
  assumes ok: "derived_ok state" and started: "java_started state node"
  shows "derived_ok (java_with_write
                         state
                         node
                         (java_writing state node)
                         (java_remaining state node)
                         failed)"
proof (rule derived_ok_update[OF ok, of node])
  fix other
  assume "other \<noteq> node"
  then show "java_node (java_with_write
                            state
                            node
                            (java_writing state node)
                            (java_remaining state node)
                            failed) other
             =
              java_node state other"
    by (simp add: java_node_with_write)
next
  have old: "derived_at state node" using ok unfolding derived_ok_def by blast
  show "derived_at (java_with_write
                        state
                        node
                        (java_writing state node)
                        (java_remaining state node)
                        failed) node"
  proof -
    have unwritten: "java_unwritten (java_with_write
                                         state
                                         node
                                         (java_writing state node)
                                         (java_remaining state node)
                                         failed) node
                     =
                      java_unwritten state node"
      using started by (simp add: java_unwritten_def java_pending_writing)
    show ?thesis using old started unfolding derived_at_def by (simp add: unwritten)
  qed
qed

lemma derived_ok_decommission:
  assumes ok: "derived_ok state"
  shows "derived_ok (state\<lparr>java_node := (java_node state)(node := Decommissioned)\<rparr>)"
proof (rule derived_ok_update[OF ok, of node])
  fix other
  assume "other \<noteq> node"
  then show "java_node (state\<lparr>java_node := (java_node state)(node := Decommissioned)\<rparr>) other = java_node state other"
    by simp
next
  show "derived_at (state\<lparr>java_node := (java_node state)(node := Decommissioned)\<rparr>) node"
    by (simp add: derived_at_def java_running_def)
qed


context copies_state
begin

lemma writer_paths_nonstart: "\<not> is_start action \<Longrightarrow> writer_paths state action = java_active state (action_node action)"
  by (cases action) simp_all

lemma java_complete_active:
  assumes wa: "write_action a"
  shows "java_active (java_complete state a) (action_node a) = writer_paths state a"
proof (cases "is_start a")
  case True
  then obtain node new_role paths disk where a_def: "a = Java_GatewayMetaState_start
                                                             node
                                                             new_role
                                                             paths
                                                             disk"
    by (cases a) simp_all
  then show ?thesis by (simp add: java_complete_start)
next
  case False
  have nonstep: "\<not> write_step a" using wa by (cases a) simp_all
  have not_decommission: "\<And>node. a \<noteq> Java_Decommission node" using wa by auto
  have shape: "plain_shape state (java_call state a) (action_node a)"
    by (rule plain_shape_call[OF nonstep False not_decommission])
  show ?thesis using shape False unfolding plain_shape_def
    by (auto simp: java_complete_nonstart writer_paths_nonstart)
qed

lemma derived_ok_plain_call:
  assumes contract: "java_call state action \<noteq> state \<longrightarrow> caller_contract
                                                          initial_configuration
                                                          state
                                                          action"
  assumes derived: "derived_ok state"
  assumes nonstep: "\<not> write_step action" "\<not> is_start action" "\<And>node. action \<noteq> Java_Decommission node"
  shows "derived_ok (java_call state action)"
  by (rule derived_ok_plain[OF derived plain_shape_call[OF nonstep]
        plain_call_disk[OF contract nonstep] plain_call_role[OF nonstep]])

lemma derived_ok_write_path:
  assumes derived: "derived_ok state"
  assumes wa: "write_action action" "action_contract initial_configuration state action"
  shows "derived_ok (java_call state (Java_Writer_completeCommit action path))"
proof -
  let ?node = "action_node action"
  show ?thesis
  proof (cases "java_pending state ?node = Some action
                \<and> \<not> java_failed state ?node
                \<and> path \<in> java_remaining state ?node")
    case False
    then have "java_call state (Java_Writer_completeCommit action path) = state" by (auto simp: Let_def)
    then show ?thesis using derived by simp
  next
    case True
    then have pending: "java_pending state ?node = Some action" by simp
    have nf: "\<not> java_failed state ?node" and pa: "path \<in> java_remaining state ?node" using True by simp_all
    have started: "java_started state ?node" by (rule java_pending_started) (simp add: pending)
    show ?thesis
    proof (cases "java_remaining state ?node = {path}")
      case more: False
      show ?thesis
        using complete_commit_more[OF writer pending nf pa more] derived_ok_write_more[OF derived pending pa more]
        by simp
    next
      case last: True
      let ?completed = "java_complete state action"
      let ?target = "java_disk ?completed ?node"
      define new_copies where "new_copies = (java_copies ?completed ?node)(path := Some ?target)"
      define written where "written = writer_paths state action"
      have call: "java_call state (Java_Writer_completeCommit action path)
                  = java_with_recorded
                        (java_with_copies (java_with_write ?completed ?node None {} False) ?node new_copies)
                        ?node
                        written"
        using complete_commit_last[OF writer pending nf pa last] by (simp add: new_copies_def written_def)
      obtain stored where stored: "java_target state ?node = Some stored"
        using java_pending_target[OF pending] by blast
      have stored_eq: "stored = ?target"
        using writer pending stored nf unfolding writer_target_ok_def writer_target_at_def by blast
      have prog_sub: "java_remaining state ?node \<subseteq> writer_paths state action"
        and prog_hold: "\<And>other_path. other_path \<in> writer_paths state action \<Longrightarrow>
                          other_path \<notin> java_remaining state ?node \<Longrightarrow>
                          java_copies state ?node other_path = Some ?target"
        using progress pending stored stored_eq unfolding writer_progress_ok_def writer_progress_at_def by blast+
      have completed_started: "java_started ?completed ?node"
        by (rule java_complete_write_started[OF wa(1) started started])
      have completed_active: "java_active ?completed ?node \<noteq> {}"
        and completed_copies: "java_copies ?completed ?node = java_copies state ?node"
        using java_complete_node[OF wa(1,2) started] by simp_all
      have written_active: "written = java_active ?completed ?node"
        unfolding written_def using java_complete_active[OF wa(1)] by simp
      have written_ne: "written \<noteq> {}" using written_active completed_active by simp
      have holds: "\<And>other_path. other_path \<in> written \<Longrightarrow> path_disk new_copies other_path = ?target"
      proof -
        fix other_path
        assume in_written: "other_path \<in> written"
        show "path_disk new_copies other_path = ?target"
        proof (cases "other_path = path")
          case True
          then show ?thesis by (simp add: new_copies_def path_disk_def)
        next
          case False
          then have "other_path \<notin> java_remaining state ?node" using last by simp
          from prog_hold[OF in_written[unfolded written_def] this] False
          show ?thesis by (simp add: new_copies_def completed_copies path_disk_def)
        qed
      qed
      have others: "\<And>other. other \<noteq> ?node \<Longrightarrow> java_node ?completed other = java_node state other"
        by (rule java_complete_other[OF wa(1)])
      show ?thesis
        unfolding call
        by (rule derived_ok_write_last[OF derived completed_started others written_active written_ne holds])
    qed
  qed
qed

theorem derived_ok_call:
  assumes derived: "derived_ok state"
  assumes contract: "java_call state action \<noteq> state \<longrightarrow> caller_contract
                                                          initial_configuration
                                                          state
                                                          action"
  shows "derived_ok (java_call state action)"
proof (cases "java_call state action = state")
  case True
  then show ?thesis using derived by simp
next
  case changed: False
  with contract have cc: "caller_contract initial_configuration state action" by simp
  show ?thesis
  proof (cases "write_step action")
    case False
    have ac: "action_contract initial_configuration state action"
      by (rule caller_contract_action[OF False cc copies recorded])
    show ?thesis
    proof (cases "is_start action")
      case nonstart: False
      show ?thesis
      proof (cases action)
        case (Java_Decommission node)
        then show ?thesis using derived_ok_decommission[OF derived] by simp
      qed (use derived_ok_plain_call[OF contract derived False nonstart] in simp_all)
    next
      case True
      then obtain node new_role paths disk where action_def:
        "action = Java_GatewayMetaState_start node new_role paths disk"
        by (cases action) simp_all
      show ?thesis
      proof (cases "java_decommissioned state node")
        case True
        then show ?thesis using action_def derived by simp
      next
        case alive: False
        from cc action_def have role: "new_role = Coordinating_Only \<or> \<not> java_started state node"
          by (simp del: java_call.simps)
        from ac action_def have target: "start_target initial_configuration state node disk"
          and paths: "paths \<noteq> {}" by simp_all
        have unstarted_read: "\<not> java_started state node \<Longrightarrow> disk = no_on_disk_state"
          using target unfolding start_target_def by blast
        have call: "java_call state action
                    = java_start
                          state
                          node
                          (if new_role = Coordinating_Only then java_disk state node else disk)
                          ((memory_of_disk new_role disk)\<lparr>ephemeral_id := Suc (java_ephemeral_id state node)\<rparr>)
                          paths
                          (if new_role = Coordinating_Only then java_recorded state node else paths)"
          using alive action_def by simp
        show ?thesis
          unfolding call
        proof (rule derived_ok_java_start[OF derived])
          assume "node_role ((memory_of_disk new_role disk)\<lparr>ephemeral_id := Suc (java_ephemeral_id state node)\<rparr>)
                  \<noteq> Coordinating_Only"
          then have "new_role \<noteq> Coordinating_Only" by (simp add: memory_of_disk_def)
          with role have unstarted: "\<not> java_started state node" by simp
          show "(if new_role = Coordinating_Only then java_recorded state node else paths) = paths
                \<and> paths \<noteq> {}
                \<and> \<not> java_started state node
                \<and> (if new_role = Coordinating_Only then java_disk state node else disk) = no_on_disk_state"
            using \<open>new_role \<noteq> Coordinating_Only\<close> paths unstarted unstarted_read[OF unstarted] by simp
        qed
      qed
    qed
  next
    case True
    then show ?thesis
    proof (cases rule: write_step_cases)
      case (Java_Writer_prepareCommit inner)
      then have prepare_contract: "caller_contract
                                       initial_configuration
                                       state
                                       (Java_Writer_prepareCommit inner)"
        using cc by simp
      have shape: "java_call state action = state
                   \<or> (\<not> is_start inner
                      \<and> java_started state (action_node inner)
                      \<and> java_pending state (action_node inner) = None
                      \<and> (\<exists>target. java_call state action
                          = java_with_write
                                state
                                (action_node inner)
                                (Some (inner, target))
                                (writer_paths state inner)
                                False))
                   \<or> (is_start inner
                      \<and> java_started state (action_node inner)
                      \<and> java_call state action
                        = java_to_starting
                              state
                              (action_node inner)
                              inner
                              (writer_paths state inner))"
        using Java_Writer_prepareCommit by (auto simp: Let_def split: if_splits)
      from shape show ?thesis
      proof (elim disjE conjE)
        assume "java_call state action = state"
        then show ?thesis using derived by simp
      next
        assume nonstart: "\<not> is_start inner" and started: "java_started state (action_node inner)"
          and none: "java_pending state (action_node inner) = None"
          and "\<exists>target. java_call state action
                = java_with_write
                      state
                      (action_node inner)
                      (Some (inner, target))
                      (writer_paths state inner)
                      False"
        then obtain target where "java_call state action
                = java_with_write
                      state
                      (action_node inner)
                      (Some (inner, target))
                      (writer_paths state inner)
                      False"
          by blast
        then show ?thesis
          using derived_ok_prepare_write[OF derived started none, of inner target] writer_paths_nonstart[OF nonstart]
          by simp
      next
        assume "is_start inner" and started: "java_started state (action_node inner)"
          and call: "java_call state action
                     = java_to_starting state (action_node inner) inner (writer_paths state inner)"
        show ?thesis unfolding call by (rule derived_ok_to_starting[OF derived started])
      qed
    next
      case (Java_Writer_completeCommit inner path)
      then have wa: "write_action inner" and ac: "action_contract initial_configuration state inner"
        using cc by simp_all
      show ?thesis unfolding Java_Writer_completeCommit by (rule derived_ok_write_path[OF derived wa ac])
    next
      case (Java_Writer_completeCommit_fails inner)
      then show ?thesis
        using derived_ok_fails[OF derived] derived
        by (auto simp: Let_def java_pending_started split: if_splits)
    qed
  qed
qed

end


text \<open>
  \<^bold>\<open>The invariant holds in every reachable state.\<close>
\<close>

theorem java_derived_ok:
  assumes reach: "java_reachable initial_configuration state"
  shows "derived_ok state"
  using reach
proof (induction rule: java_reachable.induct)
  case init
  show ?case by (rule derived_ok_initial)
next
  case (advance state action)
  from java_invariants[OF advance.hyps(1)] obtain abstract_state where
    inv: "copies_ok initial_configuration state" "recorded_ok state" "writer_target_ok state"
    "writer_progress_ok state" "values_published state"
    and abstract_state: "abstract_model.abstract_reachable initial_configuration abstract_state"
    "linked initial_configuration state abstract_state"
    and finite_inv: "copies_finite state" by blast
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
    by (unfold_locales) (use inv finite_inv nonstale in simp_all)
  show ?case by (rule derived_ok_call[OF advance.IH contract])
qed


section \<open>What the invariant says about the derived disk\<close>

text \<open>
  \<^bold>\<open>The derived disk of a running node that is not coordinating-only.\<close> \<open>persisted_derived state node\<close> says that the persisted disk
  of \<open>node\<close> is a greatest lower bound of the copies on its recorded paths (\<open>glb_of_paths\<close>): it is below every one of them, in
  rank and in term, and it is exactly the copy that some recorded path holds (or the empty disk, if every recorded path is empty
  and the persisted disk is the empty disk). This is exact: not up to a tie. What is only up to a tie is the \<^emph>\<open>function\<close> that
  chooses a greatest lower bound from the copies, because the copies of two recorded paths can tie in rank and in term and differ
  elsewhere (see \<open>glb_tie\<close> and \<open>derived_disk\<close> below).
\<close>

definition persisted_derived :: "java_state \<Rightarrow> node \<Rightarrow> bool" where
  "persisted_derived state node \<longleftrightarrow>
    glb_of_paths (java_copies state node) (java_recorded state node) (java_disk state node)"

lemma derived_at_glb:
  assumes derived: "derived_at state node" and recorded: "recorded_ok state"
  assumes running: "java_running state node" and role: "node_role (java_memory state node) \<noteq> Coordinating_Only"
  shows "java_recorded state node = java_active state node
         \<and> java_active state node \<noteq> {}
         \<and> persisted_derived state node"
proof -
  have started: "java_started state node" using running by simp
  from derived running role have facts: "java_recorded state node = java_active state node"
    "java_unwritten state node \<noteq> {}" "java_unwritten state node \<subseteq> java_active state node"
    "\<forall>path\<in>java_unwritten state node. path_disk (java_copies state node) path = java_disk state node"
    unfolding derived_at_def by blast+
  from facts(2) obtain path where path: "path \<in> java_unwritten state node" by blast
  have in_recorded: "path \<in> java_recorded state node" using path facts(1,3) by blast
  have "glb_of_paths (java_copies state node) (java_recorded state node) (java_disk state node)"
    unfolding glb_of_paths_def
    using in_recorded recorded_ok_below[OF recorded started] facts(4) path by blast
  then show ?thesis using facts(1) in_recorded unfolding persisted_derived_def by auto
qed

text \<open>
  \<^bold>\<open>Ties.\<close> Two copies that tie in the order of copies (\<open>on_disk_state_order\<close>) and in the term can still differ in what the order
  does not see: the value, the unnormalized position at term zero, and the contents of the configurations. A copy that is
  \<open>ahead_any\<close> of the persisted disk, and ranks no higher than it, is the persisted disk up to its term, with one exception, which
  is a stale disk: a stale write keeps the configurations of a disk that already has the stale marker, and takes the
  position (normalized, the same) and the value of a claimed state, so the value and the unnormalized position can
  differ. The configurations and the normalized position are the same in every case.
\<close>

lemma ahead_any_tie:
  assumes ahead: "ahead_any initial_configuration messages persisted copy"
  assumes boot: "initial_configuration \<noteq> {}"
  assumes tie: "on_disk_state_order copy \<le> on_disk_state_order persisted"
  shows "disk_accepted_configuration copy = disk_accepted_configuration persisted
         \<and> disk_committed_configuration copy = disk_committed_configuration persisted
         \<and> normalized (disk_position copy) = normalized (disk_position persisted)
         \<and> (disk_accepted_configuration persisted \<noteq> stale_config
            \<longrightarrow> copy = persisted\<lparr>disk_term := disk_term copy\<rparr>)"
proof -
  from ahead obtain base later where hb: "ahead_base initial_configuration messages persisted base"
    and copy_eq: "copy = base\<lparr>disk_term := later\<rparr>" unfolding ahead_any_def by blast
  have rank_ge: "on_disk_state_order persisted \<le> on_disk_state_order base" by (rule ahead_base_rank_le[OF hb])
  have heq: "on_disk_state_order base = on_disk_state_order persisted"
    using tie rank_ge copy_eq by simp
  from hb show ?thesis
  proof (cases rule: ahead_base_cases)
    case same
    then show ?thesis using copy_eq by simp
  next
    case (publish sender destination request payload)
    have "normalized (disk_position persisted) < normalized (disk_position base)"
      using publish(2,3,4,5) normalized_less_positive[of "disk_position persisted" "publication_position request"] by simp
    then have "on_disk_state_order persisted < on_disk_state_order base" by (rule on_disk_state_order_less)
    with heq show ?thesis by simp
  next
    case (commit leader destination commit_position)
    from heq have "(disk_committed_configuration persisted = disk_accepted_configuration persisted)
                   = (disk_accepted_configuration persisted = disk_accepted_configuration persisted)"
      using commit(6) unfolding on_disk_state_order_def by simp
    then have "disk_committed_configuration persisted = disk_accepted_configuration persisted" by simp
    then have "base = persisted" using commit(6) by simp
    then show ?thesis using copy_eq by simp
  next
    case bootstrap
    from heq have "(disk_accepted_configuration base \<noteq> {}) = (disk_accepted_configuration persisted \<noteq> {})"
      using bootstrap(3) unfolding on_disk_state_order_def by simp
    then show ?thesis using bootstrap(1,3) boot by simp
  next
    case (stale_write other_position other_value)
    from heq have parts: "normalized (disk_position base) = normalized (disk_position persisted)"
      "(disk_accepted_configuration base \<noteq> {}) = (disk_accepted_configuration persisted \<noteq> {})"
      "(disk_committed_configuration base = disk_accepted_configuration base)
       = (disk_committed_configuration persisted = disk_accepted_configuration persisted)"
      "(disk_accepted_configuration base = stale_config) = (disk_accepted_configuration persisted = stale_config)"
      unfolding on_disk_state_order_def by simp_all
    have stale: "disk_accepted_configuration persisted = stale_config" using parts(4) stale_write(4) by simp
    have committed: "disk_committed_configuration persisted = disk_accepted_configuration persisted"
      using parts(3) stale_write(4) by simp
    show ?thesis using stale committed parts(1) stale_write(4) copy_eq by simp
  qed
qed

text \<open>
  \<^bold>\<open>A greatest lower bound is unique up to ties.\<close> If \<open>persisted\<close> and \<open>derived\<close> are both greatest lower bounds of the
  recorded copies, and \<open>persisted\<close> is the persisted disk of a node that has \<open>copies_ok\<close>, they have the same rank and the same term, the
  same configurations and the same normalized position, and if the disk is not stale they are equal. A stale disk is the one case
  where two greatest lower bounds can differ, and only in \<open>disk_value\<close> and in the unnormalized position at term zero.
  The model says that the value of a stale disk is of no consequence (the link never reads \<open>disk_value\<close> of a stale disk), so \<open>derived_disk\<close>
  below, which picks any greatest lower bound, is the persisted disk up to this tie.
\<close>

lemma glb_tie:
  assumes boot: "initial_configuration \<noteq> {}"
  assumes legit: "\<And>path copy. store path = Some copy \<Longrightarrow>
                    on_disk_state_order copy < on_disk_state_order persisted
                    \<or> ahead_any initial_configuration messages persisted copy"
  assumes holds: "recorded_holds store recorded persisted"
  assumes glb_persisted: "glb_of_paths store recorded persisted"
  assumes glb_other: "glb_of_paths store recorded other"
  shows "on_disk_state_order other = on_disk_state_order persisted
         \<and> disk_term other = disk_term persisted
         \<and> disk_accepted_configuration other = disk_accepted_configuration persisted
         \<and> disk_committed_configuration other = disk_committed_configuration persisted
         \<and> normalized (disk_position other) = normalized (disk_position persisted)
         \<and> (disk_accepted_configuration persisted \<noteq> stale_config \<longrightarrow> other = persisted)"
proof -
  from glb_other obtain other_path where other_path: "other_path \<in> recorded" "path_disk store other_path = other"
    unfolding glb_of_paths_def by blast
  from glb_persisted obtain persisted_path where persisted_path: "persisted_path \<in> recorded"
    "path_disk store persisted_path = persisted" unfolding glb_of_paths_def by blast
  have above: "disk_below persisted other"
    using glb_persisted other_path unfolding glb_of_paths_def by blast
  have below: "disk_below other persisted"
    using glb_other persisted_path unfolding glb_of_paths_def by blast
  have rank: "on_disk_state_order other = on_disk_state_order persisted"
    and term_eq: "disk_term other = disk_term persisted"
    using above below unfolding disk_below_def by auto
  show ?thesis
  proof (cases "store other_path")
    case None
    then have "other = no_on_disk_state" using other_path by (simp add: path_disk_def)
    moreover have "persisted = no_on_disk_state"
      using holds other_path(1) None unfolding recorded_holds_def by auto
    ultimately show ?thesis by simp
  next
    case (Some copy)
    then have other_eq: "other = copy" using other_path by (simp add: path_disk_def)
    from legit[OF Some] have "ahead_any initial_configuration messages persisted copy"
      using rank other_eq by auto
    from ahead_any_tie[OF this boot] rank other_eq
    have tie: "disk_accepted_configuration other = disk_accepted_configuration persisted
               \<and> disk_committed_configuration other = disk_committed_configuration persisted
               \<and> normalized (disk_position other) = normalized (disk_position persisted)
               \<and> (disk_accepted_configuration persisted \<noteq> stale_config
                   \<longrightarrow> other = persisted\<lparr>disk_term := disk_term other\<rparr>)"
      by simp
    then show ?thesis using rank term_eq by auto
  qed
qed

text \<open>
  \<^bold>\<open>The canonical choice for ties.\<close> \<open>derived_disk store paths\<close> is some greatest lower bound of the copies on \<open>paths\<close>, chosen by
  Hilbert's choice, and the empty disk if there is none. A later definition of \<open>java_disk\<close> from the copies can use it
  (with \<open>paths_recorded\<close> for \<open>paths\<close>). By \<open>glb_tie\<close> the result agrees with the stored persisted disk in
  rank, term, configurations and normalized position, and is equal to it unless the disk is stale, in which case \<open>disk_value\<close> and the
  unnormalized position at term zero can differ. Nothing reads these of a stale disk. (Taking the choice by a fixed
  order of the paths would make the result a function of the copies and the order of the paths; Hilbert's choice makes it a
  function of the copies and the set of paths, which is all that the invariants of a node mention.)
\<close>

definition derived_disk :: "path_store \<Rightarrow> data_path set \<Rightarrow> on_disk_state" where
  "derived_disk store paths =
    (if \<exists>disk. glb_of_paths store paths disk then (SOME disk. glb_of_paths store paths disk) else no_on_disk_state)"

lemma derived_disk_glb:
  assumes "glb_of_paths store paths disk"
  shows "glb_of_paths store paths (derived_disk store paths)"
proof -
  have "\<exists>disk. glb_of_paths store paths disk" using assms by blast
  then show ?thesis unfolding derived_disk_def by (simp add: someI_ex)
qed

text \<open>
  \<^bold>\<open>The theorem for the reachable states.\<close> For a node that is running with a role that is not coordinating-only:
  (1) its recorded paths are its active paths, and it has one; (2) with no write pending every active path holds exactly
  the persisted disk (or no copy, if the persisted disk is the empty disk), and with a write pending that is not yet
  complete, some path is remaining, every remaining path is active and holds exactly the persisted disk, and every path of
  the write that is not remaining holds the target of the write (the progress invariant); (3) the persisted disk is a greatest
  lower bound of the recorded copies (\<open>persisted_derived\<close>), and \<open>derived_disk\<close> of them is equal to it up to a stale tie.
\<close>

theorem java_persisted_derived:
  assumes reach: "java_reachable initial_configuration state"
  assumes running: "java_running state node" and role: "node_role (java_memory state node) \<noteq> Coordinating_Only"
  shows "java_recorded state node = java_active state node
         \<and> java_active state node \<noteq> {}
         \<and> (java_pending state node = None \<longrightarrow>
              (\<forall>path\<in>java_active state node. path_disk (java_copies state node) path = java_disk state node))
         \<and> (\<forall>action. java_pending state node = Some action \<longrightarrow>
              java_remaining state node \<noteq> {}
              \<and> java_remaining state node \<subseteq> java_active state node
              \<and> (\<forall>path\<in>java_remaining state node. path_disk (java_copies state node) path = java_disk state node)
              \<and> (\<forall>target. java_target state node = Some target \<longrightarrow>
                   (\<forall>path\<in>writer_paths state action. path \<notin> java_remaining state node \<longrightarrow>
                      java_copies state node path = Some target)))
         \<and> persisted_derived state node
         \<and> (\<forall>other. glb_of_paths (java_copies state node) (java_recorded state node) other \<longrightarrow>
              disk_term other = disk_term (java_disk state node)
              \<and> on_disk_state_order other = on_disk_state_order (java_disk state node)
              \<and> disk_accepted_configuration other = disk_accepted_configuration (java_disk state node)
              \<and> disk_committed_configuration other = disk_committed_configuration (java_disk state node)
              \<and> normalized (disk_position other) = normalized (disk_position (java_disk state node))
              \<and> (disk_accepted_configuration (java_disk state node) \<noteq> stale_config \<longrightarrow> other = java_disk state node))"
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
    "\<forall>path\<in>java_unwritten state node. path_disk (java_copies state node) path = java_disk state node"
    unfolding derived_at_def by blast+
  have started: "java_started state node" using running by simp
  have copy_ok: "\<And>path copy. java_copies state node path = Some copy \<Longrightarrow>
        on_disk_state_order copy < on_disk_state_order (java_disk state node)
        \<or> ahead_any initial_configuration (java_messages state) (java_disk state node) copy"
    using inv(1) unfolding copies_ok_def by blast
  have holds: "recorded_holds
                   (java_copies state node)
                   (java_recorded state node)
                   (java_disk state node)"
    using inv(2) started unfolding recorded_ok_def by blast
  have ties: "\<And>other. glb_of_paths (java_copies state node) (java_recorded state node) other \<Longrightarrow>
        disk_term other = disk_term (java_disk state node)
        \<and> on_disk_state_order other = on_disk_state_order (java_disk state node)
        \<and> disk_accepted_configuration other = disk_accepted_configuration (java_disk state node)
        \<and> disk_committed_configuration other = disk_committed_configuration (java_disk state node)
        \<and> normalized (disk_position other) = normalized (disk_position (java_disk state node))
        \<and> (disk_accepted_configuration (java_disk state node) \<noteq> stale_config \<longrightarrow> other = java_disk state node)"
  proof -
    fix other
    assume g: "glb_of_paths (java_copies state node) (java_recorded state node) other"
    have gp: "glb_of_paths
                  (java_copies state node)
                  (java_recorded state node)
                  (java_disk state node)"
      using glb unfolding persisted_derived_def by blast
    have tie: "on_disk_state_order other = on_disk_state_order (java_disk state node)
               \<and> disk_term other = disk_term (java_disk state node)
               \<and> disk_accepted_configuration other = disk_accepted_configuration (java_disk state node)
               \<and> disk_committed_configuration other = disk_committed_configuration (java_disk state node)
               \<and> normalized (disk_position other) = normalized (disk_position (java_disk state node))
               \<and> (disk_accepted_configuration (java_disk state node) \<noteq> stale_config \<longrightarrow> other = java_disk state node)"
      by (rule glb_tie[where store = "java_copies state node" and recorded = "java_recorded state node"
                        and persisted = "java_disk state node" and messages = "java_messages state"];
          use boot copy_ok holds gp g in blast)
    show "disk_term other = disk_term (java_disk state node)
          \<and> on_disk_state_order other = on_disk_state_order (java_disk state node)
          \<and> disk_accepted_configuration other = disk_accepted_configuration (java_disk state node)
          \<and> disk_committed_configuration other = disk_committed_configuration (java_disk state node)
          \<and> normalized (disk_position other) = normalized (disk_position (java_disk state node))
          \<and> (disk_accepted_configuration (java_disk state node) \<noteq> stale_config \<longrightarrow> other = java_disk state node)"
      using tie by blast
  qed
  have none: "java_pending state node = None \<Longrightarrow>
      \<forall>path\<in>java_active state node. path_disk (java_copies state node) path = java_disk state node"
    using facts(3) by (simp add: java_unwritten_def)
  have some: "\<And>action. java_pending state node = Some action \<Longrightarrow>
      java_remaining state node \<noteq> {}
      \<and> java_remaining state node \<subseteq> java_active state node
      \<and> (\<forall>path\<in>java_remaining state node. path_disk (java_copies state node) path = java_disk state node)
      \<and> (\<forall>target. java_target state node = Some target \<longrightarrow>
           (\<forall>path\<in>writer_paths state action. path \<notin> java_remaining state node \<longrightarrow>
              java_copies state node path = Some target))"
  proof -
    fix action
    assume pending: "java_pending state node = Some action"
    then have unwritten: "java_unwritten state node = java_remaining state node" by (simp add: java_unwritten_def)
    show "java_remaining state node \<noteq> {}
          \<and> java_remaining state node \<subseteq> java_active state node
          \<and> (\<forall>path\<in>java_remaining state node. path_disk (java_copies state node) path = java_disk state node)
          \<and> (\<forall>target. java_target state node = Some target \<longrightarrow>
               (\<forall>path\<in>writer_paths state action. path \<notin> java_remaining state node \<longrightarrow>
                  java_copies state node path = Some target))"
      using facts unwritten inv(3) pending unfolding writer_progress_ok_def writer_progress_at_def by auto
  qed
  show ?thesis using glb none some ties by blast
qed

text \<open>
  \<^bold>\<open>The other started nodes.\<close> A node that is starting up, or that is running with the role of a coordinating-only node, has
  a persisted disk that is a lower bound of every recorded copy (\<open>recorded_ok\<close>), so every greatest lower bound of the recorded
  copies is not below it: the derived disk is at least the persisted one. The persisted disk need not be a copy of a recorded path:
  the recorded paths can hold copies above it. The derived disk is \<^emph>\<open>guaranteed\<close> to be above it when the write of a start, or the
  first commit of a coordinating-only node (which replaces its disk), has reached every recorded path: then every recorded path
  holds the target of the write, and the derived disk is that target. This is the case that a later session simulates as a
  silent catch-up of the abstract node when the stored persisted disk is removed.
\<close>

lemma derived_not_below:
  assumes recorded: "recorded_ok state" and started: "java_started state node"
  assumes glb: "glb_of_paths (java_copies state node) (java_recorded state node) derived"
  shows "disk_below (java_disk state node) derived"
proof -
  from glb obtain path where "path \<in> java_recorded state node" "path_disk (java_copies state node) path = derived"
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
         \<and> disk_below (java_disk state node) target"
proof -
  from java_invariants[OF reach] have inv: "recorded_ok state" "writer_progress_ok state" by blast+
  have holds: "\<And>path. path \<in> java_recorded state node \<Longrightarrow> path_disk (java_copies state node) path = target"
  proof -
    fix path
    assume "path \<in> java_recorded state node"
    then have "path \<in> writer_paths state action" "path \<notin> java_remaining state node" using covered(2) by auto
    then have "java_copies state node path = Some target"
      using inv(2) pending unfolding writer_progress_ok_def writer_progress_at_def by blast
    then show "path_disk (java_copies state node) path = target" by (simp add: path_disk_def)
  qed
  obtain path where path: "path \<in> java_recorded state node" using covered(1) by blast
  have glb: "glb_of_paths (java_copies state node) (java_recorded state node) target"
    unfolding glb_of_paths_def using covered(1) holds path by auto
  show ?thesis using glb derived_not_below[OF inv(1) started glb] by blast
qed

end
