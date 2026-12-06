theory Data_Paths
  imports Node_State
begin

section \<open>What the data paths of a node hold, and what a restart reads\<close>

definition no_on_disk_state :: "on_disk_state" where
  "no_on_disk_state =
    \<lparr>
      disk_term                    = 0,
      disk_position                = position_zero,
      disk_value                   = initial_value,
      disk_accepted_configuration  = {},
      disk_committed_configuration = {}
    \<rparr>"

text \<open>
  \<^bold>\<open>What a restart reads from the data paths.\<close> \<open>load_best_on_disk_state store paths disk\<close> says that a restart that is
  given the paths \<open>paths\<close> reads \<open>disk\<close>. If no path holds anything it reads an empty disk, as a node that starts for the first
  time does. Otherwise it keeps a copy that is greatest in \<open>on_disk_state_order\<close>, and catches its current term up to the
  greatest current term that any of the paths holds. Several copies can be greatest, because the order does not tell
  them apart, and the relation allows each of them: which one the implementation keeps depends on the order of
  the paths. A restart that reads \<open>disk\<close> carries it in the action (\<open>Java_GatewayMetaState_start\<close>), and
  the caller contract says that it is what was read (\<open>restart_contract\<close>).

  \<^bold>\<open>This is a change to Elasticsearch.\<close> \<open>loadBestOnDiskState\<close> throws a \<open>CorruptStateException\<close>, and the node does
  not start, if the current term of the best state is below the greatest current term on any path ("inconsistent
  terms found"). The model has it keep the best state, and use the greater term: \<open>PersistedClusterStateService\<close>
  would return the best \<open>OnDiskState\<close> with its current term replaced by the maximum that it saw, and the
  restart writes that state to every path, as it does today. A greater current term on a path only records a term that
  the node joined, which a node may always join, so nothing is lost. What stays an error is a path that holds a state
  that the model does not follow (see \<open>restart_paths_ok\<close>).
\<close>

text \<open>
  \<^bold>\<open>Java.\<close> \<open>PersistedClusterStateService.loadBestOnDiskState\<close>
  (\<^url>\<open>https://github.com/elastic/elasticsearch/blob/be75010224a4bb68f3ef58f00851d4901fd6db0d/server/src/main/java/org/elasticsearch/gateway/PersistedClusterStateService.java#L459\<close>),
  which ends by throwing the \<open>CorruptStateException\<close> ("inconsistent terms found") that this definition replaces
  (\<^url>\<open>https://github.com/elastic/elasticsearch/blob/be75010224a4bb68f3ef58f00851d4901fd6db0d/server/src/main/java/org/elasticsearch/gateway/PersistedClusterStateService.java#L590\<close>).
\<close>

definition load_best_on_disk_state :: "path_store \<Rightarrow> data_path set \<Rightarrow> on_disk_state \<Rightarrow> bool" where
  "load_best_on_disk_state store paths disk \<longleftrightarrow>
    (path_copies store paths = {} \<and> disk = no_on_disk_state)
    \<or> (\<exists>best\<in>path_copies store paths.
         (\<forall>other\<in>path_copies store paths. on_disk_state_order other \<le> on_disk_state_order best)
         \<and> (\<forall>other\<in>path_copies store paths. disk_term other \<le> disk_term disk)
         \<and> (\<exists>other\<in>path_copies store paths. disk_term other = disk_term disk)
         \<and> disk = best\<lparr>disk_term := disk_term disk\<rparr>)"

text \<open>
  \<^bold>\<open>What the paths of a node can hold.\<close> The operator can remove paths, which keep what they held, and add paths,
  which may hold nothing, or an older copy that the node left behind. A restart is possible at any time, whatever the node
  was doing: it drops the write that the node was making, if any, and reads what is on the paths that it is given. The
  node's own writes leave copies on its paths that are ahead of the disk that it has acknowledged: a write that fails
  leaves some paths and some not, and a restart that follows may read them. Every copy on a path is either
  strictly earlier than the acknowledged disk in the order of copies, or ahead of it in one of the ways below, with any
  term, because a path that was left out while the node joined a later term keeps the term that it had (\<open>ahead_any\<close>).
  That every path of every reachable state is like this is proved (\<open>copies_ok\<close>), so the only contract of a restart is
  \<open>restart_paths_ok\<close>.

  \<open>ahead_ok\<close> says that a copy is a base disk, with a term that is not behind the term of \<open>acked\<close> (the restart catches the
  term up). A base disk is one of the following (\<open>ahead_base\<close>).

  \<^item> \<open>acked\<close> itself, which with a later term is what a vote leaves behind.
  \<^item> The disk that accepting a publish request makes, for a request that was sent, from a position after the position
    of \<open>acked\<close>, in the term of \<open>acked\<close> or an earlier one. A publication of an earlier term is one that the node
    accepted, without responding to it, before it joined the term that it is in now.
  \<^item> The disk that applying a commit makes, for a commit that was sent for the accepted position of \<open>acked\<close>: the
    committed configuration becomes the accepted one.
  \<^item> The disk that bootstrapping makes, for a node that has no state yet: the initial value and configurations.
  \<^item> The stale disk that a write of a node that is not master-eligible makes: a position that is not behind the position
    of \<open>acked\<close>, in a term that \<open>acked\<close> has joined, with a value that a worker could claim at that position
    (\<open>claim_pair\<close>), and the stale marker as both configurations. A worker of a data node writes such a disk when it
    writes the state that it claimed, and a coordinating-only node when it replaces its disk with the empty state. The
    value of a disk with stale configurations is of no consequence: the node can never win an election from it.

  A copy that a restart reads is simulated by the abstract node catching up with it (\<open>Disk\<close>), as it does with the disk of a
  node that is not master-eligible. The caller may not remove every path that holds the acknowledged disk, which loses
  what the node acknowledged.
\<close>

text \<open>
  A value that a node can hold at a position: the initial value at a position of term zero, or the value of a publish
  request that was sent for the position (\<open>published_pair\<close>). A persistence worker claims a value that is
  published, or the initial one at a position that was published (\<open>claim_pair\<close>), because it writes the stale
  configuration with it.
\<close>

definition published_pair :: "message set \<Rightarrow> position \<Rightarrow> cluster_state \<Rightarrow> bool" where
  "published_pair messages position value \<longleftrightarrow>
    (position_term position = 0 \<and> value = initial_value)
    \<or> (\<exists>destination sender request. Publish_Msg sender destination request value \<in> messages
                                    \<and> publication_position request = position)"

text \<open>
  A position that a node can hold: the zero position of a term of zero, or the position of a publish request that was sent.
\<close>

definition published_position :: "message set \<Rightarrow> position \<Rightarrow> bool" where
  "published_position messages position \<longleftrightarrow>
    position_term position = 0
    \<or> (\<exists>destination sender request value. Publish_Msg sender destination request value \<in> messages
                                          \<and> publication_position request = position)"

definition claim_pair :: "message set \<Rightarrow> position \<Rightarrow> cluster_state \<Rightarrow> bool" where
  "claim_pair messages position value \<longleftrightarrow> published_pair messages position value
                                        \<or> (value = initial_value
                                           \<and> published_position messages position)"

lemma published_pair_position: "published_pair messages position value \<Longrightarrow> published_position messages position"
  unfolding published_pair_def published_position_def by blast

lemma claim_pair_position: "claim_pair messages position value \<Longrightarrow> published_position messages position"
  unfolding claim_pair_def using published_pair_position by blast

lemma published_position_mono:
  "published_position messages position \<Longrightarrow> messages \<subseteq> more_messages \<Longrightarrow> published_position more_messages position"
  unfolding published_position_def by blast

definition ahead_base ::
  "config \<Rightarrow> message set \<Rightarrow> on_disk_state \<Rightarrow> on_disk_state \<Rightarrow> bool" where
  "ahead_base initial_configuration messages acked base \<longleftrightarrow>
    base = acked
    \<or> (\<exists>sender destination request payload.
         Publish_Msg sender destination request payload \<in> messages
         \<and> position_term (publication_position request) \<le> disk_term acked
         \<and> disk_position acked < publication_position request
         \<and> base = \<lparr>
           disk_term                    = disk_term acked,
           disk_position                = publication_position request,
           disk_value                   = payload,
           disk_accepted_configuration  = publication_config request,
           disk_committed_configuration = publication_previous_config request
         \<rparr>
         \<and> 0 < position_term (publication_position request)
         \<and> publication_config request \<noteq> stale_config)
    \<or> (\<exists>leader destination commit_position.
         Commit_Msg leader destination commit_position \<in> messages
         \<and> commit_position = disk_position acked
         \<and> position_term commit_position \<le> disk_term acked
         \<and> disk_accepted_configuration acked \<noteq> {}
         \<and> disk_accepted_configuration acked \<noteq> stale_config
         \<and> base = acked\<lparr>disk_committed_configuration := disk_accepted_configuration acked\<rparr>)
    \<or> (disk_accepted_configuration acked = {}
       \<and> position_term (disk_position acked) = 0
       \<and> base = acked\<lparr>
         disk_value                   := initial_value,
         disk_accepted_configuration  := initial_configuration,
         disk_committed_configuration := initial_configuration
       \<rparr>)
    \<or> (\<exists>other_position other_value.
         position_term other_position \<le> disk_term acked
         \<and> normalized (disk_position acked) \<le> normalized other_position
         \<and> claim_pair messages other_position other_value
         \<and> base = acked\<lparr>
           disk_position                := other_position,
           disk_value                   := other_value,
           disk_accepted_configuration  := stale_config,
           disk_committed_configuration := stale_config
         \<rparr>)"

definition ahead_any ::
  "config \<Rightarrow> message set \<Rightarrow> on_disk_state \<Rightarrow> on_disk_state \<Rightarrow> bool" where
  "ahead_any initial_configuration messages acked copy \<longleftrightarrow>
    (\<exists>base later.
       ahead_base initial_configuration messages acked base
       \<and> copy = base\<lparr>disk_term := later\<rparr>)"

definition ahead_ok ::
  "config \<Rightarrow> message set \<Rightarrow> on_disk_state \<Rightarrow> on_disk_state \<Rightarrow> bool" where
  "ahead_ok initial_configuration messages acked copy \<longleftrightarrow>
    (\<exists>base later.
       ahead_base initial_configuration messages acked base
       \<and> disk_term acked \<le> later
       \<and> copy = base\<lparr>disk_term := later\<rparr>)"

text \<open>
  A step that only the node can take, which does not leave anything on the paths that a restart could read: the stale write
  of the worker of a data node, and the replacement of the disk of a coordinating-only node. The new disk has stale
  configurations and a position and a term that are not behind those of the old one. \<open>disk_step\<close> is a step that the
  acknowledged disk of a node can take.
\<close>

definition stale_step :: "on_disk_state \<Rightarrow> on_disk_state \<Rightarrow> bool" where
  "stale_step acked next_disk \<longleftrightarrow>
    disk_accepted_configuration next_disk = stale_config
    \<and> disk_committed_configuration next_disk = stale_config
    \<and> normalized (disk_position acked) \<le> normalized (disk_position next_disk)
    \<and> disk_term acked \<le> disk_term next_disk
    \<and> position_term (disk_position next_disk) \<le> disk_term next_disk"

definition disk_step ::
  "config \<Rightarrow> message set \<Rightarrow> on_disk_state \<Rightarrow> on_disk_state \<Rightarrow> bool" where
  "disk_step initial_configuration messages acked next_disk \<longleftrightarrow>
    ahead_ok initial_configuration messages acked next_disk \<or> stale_step acked next_disk"

text \<open>
  \<^bold>\<open>What every path of a node can hold.\<close> A disk with the stale marker as its accepted configuration has it as its
  committed one (\<open>disk_wf\<close>), and the term of its position is not later than its term: no write makes a disk that does not. \<open>copies_ok initial_configuration state\<close> says that
  every started node has such a disk, and that a coordinating-only node that has not replaced its disk
  remembers a position that was published, and that every copy that a path holds, whether the path is active or was left
  out of a restart, is strictly earlier than the acknowledged disk of the node in the order of copies, or is ahead of
  it in a way that a write of the node could have left (\<open>ahead_any\<close>). It holds in every reachable state
  (\<open>java_invariants\<close> in \<open>Refinement\<close>), so the contract of a restart does not have to ask for it.
\<close>

definition disk_wf :: "on_disk_state \<Rightarrow> bool" where
  "disk_wf disk \<longleftrightarrow>
    (disk_accepted_configuration disk = stale_config \<longrightarrow> disk_committed_configuration disk = stale_config)
    \<and> position_term (disk_position disk) \<le> disk_term disk"

definition copies_ok :: "config \<Rightarrow> java_state \<Rightarrow> bool" where
  "copies_ok initial_configuration state \<longleftrightarrow>
    (\<forall>node. java_started state node \<longrightarrow>
       disk_wf (java_disk state node)
       \<and> (\<forall>startup_term startup_position.
             startup_persisted (java_memory state node) = Some (startup_term, startup_position) \<longrightarrow>
             published_position (java_messages state) startup_position))
    \<and> (\<forall>node path copy. java_copies state node path = Some copy \<longrightarrow>
         on_disk_state_order copy < on_disk_state_order (java_disk state node)
         \<or> ahead_any initial_configuration (java_messages state) (java_disk state node) copy)"

text \<open>
  The contract of a restart, which is what the operator chooses: some path that is given holds the disk that the node
  acknowledged, so a restart does not lose it.
\<close>

text \<open>
  The contract of a restart, which is what the operator chooses: some path that is given holds the disk that the node
  acknowledged, so a restart does not lose it. The exception is the empty disk, which a node that has never started
  acknowledges without having written it to any path, since its start writes nothing (an empty disk is read in the same way
  as no disk): then the restart may be given any paths, provided that no copy on them is below the empty disk in the order
  of copies. (This is a condition on the caller, not something that is proved: a copy below the empty disk would have a committed
  configuration that is not its accepted one, at the zero position with an empty accepted configuration, and no write of the
  model leaves one.)
\<close>

definition restart_paths_ok :: "path_store \<Rightarrow> data_path set \<Rightarrow> on_disk_state \<Rightarrow> bool" where
  "restart_paths_ok store paths acked \<longleftrightarrow>
    (\<exists>path\<in>paths. store path = Some acked)
    \<or> (acked = no_on_disk_state
       \<and> (\<forall>path\<in>paths. \<forall>copy. store path = Some copy \<longrightarrow> \<not> on_disk_state_order copy < on_disk_state_order acked))"

lemma ahead_ok_acked: "ahead_ok initial_configuration messages acked acked"
proof -
  have "ahead_base initial_configuration messages acked acked" unfolding ahead_base_def by simp
  moreover have "acked = acked\<lparr>disk_term := disk_term acked\<rparr>" by simp
  ultimately show ?thesis unfolding ahead_ok_def by blast
qed

lemma restart_paths_ok_read:
  assumes ok: "restart_paths_ok store paths acked"
  assumes copies: "\<forall>path copy. store path = Some copy \<longrightarrow>
                    on_disk_state_order copy < on_disk_state_order acked
                    \<or> ahead_any initial_configuration messages acked copy"
  assumes read: "load_best_on_disk_state store paths disk"
  shows "ahead_ok initial_configuration messages acked disk"
proof (cases "\<exists>home\<in>paths. store home = Some acked")
  case True
  then obtain home where home: "home \<in> paths" "store home = Some acked" by blast
  then have acked_in: "acked \<in> path_copies store paths" unfolding path_copies_def by blast
  from read acked_in obtain best where best_in: "best \<in> path_copies store paths"
    and best_max: "\<And>other. other \<in> path_copies store paths \<Longrightarrow> on_disk_state_order other \<le> on_disk_state_order best"
    and disk_eq: "disk = best\<lparr>disk_term := disk_term disk\<rparr>"
    and term_ge: "\<And>other. other \<in> path_copies store paths \<Longrightarrow> disk_term other \<le> disk_term disk"
    unfolding load_best_on_disk_state_def by auto
  have ge: "on_disk_state_order acked \<le> on_disk_state_order best" by (rule best_max[OF acked_in])
  from best_in obtain path where "path \<in> paths" "store path = Some best" unfolding path_copies_def by blast
  with copies have "on_disk_state_order best < on_disk_state_order acked
                    \<or> ahead_any initial_configuration messages acked best"
    by blast
  with ge have "ahead_any initial_configuration messages acked best" by auto
  then obtain base later where base: "ahead_base initial_configuration messages acked base"
    and best_eq: "best = base\<lparr>disk_term := later\<rparr>"
    unfolding ahead_any_def by blast
  have acked_le: "disk_term acked \<le> disk_term disk" by (rule term_ge[OF acked_in])
  moreover have "disk = base\<lparr>disk_term := disk_term disk\<rparr>" using disk_eq best_eq by simp
  ultimately show ?thesis using base unfolding ahead_ok_def by blast
next
  case no_home: False
  with ok have empty_acked: "acked = no_on_disk_state"
    and not_below: "\<And>path copy. path \<in> paths \<Longrightarrow> store path = Some copy \<Longrightarrow>
                       \<not> on_disk_state_order copy < on_disk_state_order acked"
    unfolding restart_paths_ok_def by blast+
  show ?thesis
  proof (cases "path_copies store paths = {}")
    case True
    with read have "disk = no_on_disk_state" unfolding load_best_on_disk_state_def by simp
    then show ?thesis using empty_acked by (simp add: ahead_ok_acked)
  next
    case nonempty: False
    with read obtain best where best_in: "best \<in> path_copies store paths"
      and best_max: "\<And>other. other \<in> path_copies store paths \<Longrightarrow> on_disk_state_order other \<le> on_disk_state_order best"
      and disk_eq: "disk = best\<lparr>disk_term := disk_term disk\<rparr>"
      unfolding load_best_on_disk_state_def by auto
    from best_in obtain path where path: "path \<in> paths" "store path = Some best" unfolding path_copies_def by blast
    from copies path(2) have "on_disk_state_order best < on_disk_state_order acked
                              \<or> ahead_any initial_configuration messages acked best" by blast
    with not_below[OF path] have "ahead_any initial_configuration messages acked best" by blast
    then obtain base later where base: "ahead_base initial_configuration messages acked base"
      and best_eq: "best = base\<lparr>disk_term := later\<rparr>"
      unfolding ahead_any_def by blast
    have "disk_term acked \<le> disk_term disk" using empty_acked by (simp add: no_on_disk_state_def)
    moreover have "disk = base\<lparr>disk_term := disk_term disk\<rparr>" using disk_eq best_eq by simp
    ultimately show ?thesis using base unfolding ahead_ok_def by blast
  qed
qed

text \<open>
  \<^bold>\<open>The contract of a start.\<close> \<open>restart_contract state node paths disk\<close> is what the operator and the read promise when \<open>node\<close> is
  started with the paths \<open>paths\<close>, having read \<open>disk\<close>: \<open>disk\<close> is what \<open>loadBestOnDiskState\<close> reads from the paths
  (\<open>load_best_on_disk_state\<close>), and some path that is given holds the disk that the node acknowledged
  (\<open>restart_paths_ok\<close>), so the start does not lose it. It is a condition on the state in which the start begins, because
  the writes of the start can overwrite the path that holds the acknowledged disk. What the rest of the model needs of a
  start in every state that the start passes through is \<open>start_target\<close>: the disk that was read is one that a write of
  the node could have left behind (\<open>ahead_ok\<close>), or the empty disk for a node that has nothing on any path. The node does
  not acknowledge anything until the start returns, so \<open>start_target\<close> keeps holding while the start writes the paths.
\<close>

definition restart_contract :: "java_state \<Rightarrow> node \<Rightarrow> data_path set \<Rightarrow> on_disk_state \<Rightarrow> bool" where
  "restart_contract state node paths disk \<longleftrightarrow>
    load_best_on_disk_state (java_copies state node) paths disk
    \<and> (java_started state node \<longrightarrow> restart_paths_ok
                                     (java_copies state node)
                                     paths
                                     (java_disk state node))"

definition start_target :: "config \<Rightarrow> java_state \<Rightarrow> node \<Rightarrow> on_disk_state \<Rightarrow> bool" where
  "start_target initial_configuration state node disk \<longleftrightarrow>
    (java_started state node \<longrightarrow> ahead_ok
                                   initial_configuration
                                   (java_messages state)
                                   (java_disk state node)
                                   disk)
    \<and> (\<not> java_started state node \<longrightarrow> disk = no_on_disk_state)"

lemma start_target_of_restart_contract:
  assumes ok: "restart_contract state node paths disk"
  assumes copies: "copies_ok initial_configuration state"
  shows "start_target initial_configuration state node disk"
  unfolding start_target_def
proof (intro conjI impI)
  assume started: "java_started state node"
  from ok have read: "load_best_on_disk_state (java_copies state node) paths disk"
    and paths_ok: "restart_paths_ok (java_copies state node) paths (java_disk state node)"
    using started unfolding restart_contract_def by blast+
  have all_legit: "\<forall>path copy. java_copies state node path = Some copy \<longrightarrow>
          on_disk_state_order copy < on_disk_state_order (java_disk state node)
          \<or> ahead_any initial_configuration (java_messages state) (java_disk state node) copy"
    using copies unfolding copies_ok_def by blast
  show "ahead_ok initial_configuration (java_messages state) (java_disk state node) disk"
    by (rule restart_paths_ok_read[OF paths_ok all_legit read])
next
  assume unstarted: "\<not> java_started state node"
  then have never: "java_copies state node = (\<lambda>_. None)"
    by (cases "java_node state node") (simp_all add: java_copies_def java_started_def)
  from ok have read: "load_best_on_disk_state (java_copies state node) paths disk"
    unfolding restart_contract_def by blast
  then show "disk = no_on_disk_state"
    using never unfolding load_best_on_disk_state_def path_copies_def by simp
qed

lemma load_best_on_disk_state_exists:
  assumes finite_copies: "finite (path_copies store paths)"
  shows "\<exists>disk. load_best_on_disk_state store paths disk"
proof (cases "path_copies store paths = {}")
  case True
  then show ?thesis unfolding load_best_on_disk_state_def by auto
next
  case nonempty: False
  obtain best where best_in: "best \<in> path_copies store paths"
    and best_max: "\<And>other. other \<in> path_copies store paths \<Longrightarrow> on_disk_state_order other \<le> on_disk_state_order best"
    using position_maximum[OF finite_copies nonempty, of on_disk_state_order] by blast
  let ?terms = "disk_term ` path_copies store paths"
  have finite_terms: "finite ?terms" using finite_copies by (rule finite_imageI)
  have terms_nonempty: "?terms \<noteq> {}" using nonempty by simp
  let ?top = "Max ?terms"
  have top_in: "?top \<in> ?terms" using Max_in[OF finite_terms terms_nonempty] .
  have top_ge: "\<And>other. other \<in> path_copies store paths \<Longrightarrow> disk_term other \<le> ?top"
    using Max_ge[OF finite_terms] by blast
  show ?thesis unfolding load_best_on_disk_state_def
    by (rule exI[of _ "best\<lparr>disk_term := ?top\<rparr>"], rule disjI2, rule bexI[OF _ best_in])
       (use top_in top_ge best_max in auto)
qed

text \<open>
  A node starts with nothing on its paths, and every call writes at most one disk to some of them. So the paths of a
  node hold finitely many different copies in every reachable state, however many paths the operator gives it. This
  is what lets a restart read any paths that it is given (\<open>load_best_on_disk_state_exists\<close>): the copies that the
  paths hold are among those of the node. \<open>copies_finite\<close> is preserved by every call, whether or not it respects the
  caller contract (\<open>copies_finite_call\<close> in \<open>Copies\<close>), because every change to the paths of a node is one of the steps below.
\<close>

definition copies_finite :: "java_state \<Rightarrow> bool" where
  "copies_finite state \<longleftrightarrow> (\<forall>node. finite (ran (java_copies state node)))"

lemma ran_write_paths: "ran (write_paths store paths disk) \<subseteq> insert disk (ran store)"
  unfolding write_paths_def ran_def by auto

lemma ran_update_some: "ran (store(path := Some disk)) \<subseteq> insert disk (ran store)"
  unfolding ran_def by auto

lemma finite_ran_write_paths:
  "finite (ran store) \<Longrightarrow> finite (ran (write_paths store paths disk))"
  by (rule finite_subset[OF ran_write_paths]) simp

lemma finite_ran_update_some:
  "finite (ran store) \<Longrightarrow> finite (ran (store(path := Some disk)))"
  by (rule finite_subset[OF ran_update_some]) simp

lemma copies_finite_set:
  assumes "copies_finite state"
  shows "copies_finite (java_set state node disk memory)"
  unfolding copies_finite_def
proof
  fix other
  show "finite (ran (java_copies (java_set state node disk memory) other))"
  proof (cases "other = node")
    case True
    then show ?thesis using assms finite_ran_write_paths unfolding copies_finite_def by auto
  next
    case False
    then show ?thesis using assms unfolding copies_finite_def by simp
  qed
qed

lemma copies_finite_start:
  assumes "copies_finite state"
  shows "copies_finite (java_start state node disk memory paths)"
  unfolding copies_finite_def
proof
  fix other
  show "finite (ran (java_copies (java_start state node disk memory paths) other))"
  proof (cases "other = node")
    case True
    then show ?thesis using assms finite_ran_write_paths unfolding copies_finite_def by auto
  next
    case False
    then show ?thesis using assms unfolding copies_finite_def by simp
  qed
qed

lemma copies_finite_with_copies:
  assumes "copies_finite state" "finite (ran new_store)"
  shows "copies_finite (java_with_copies state node new_store)"
  unfolding copies_finite_def
proof
  fix other
  show "finite (ran (java_copies (java_with_copies state node new_store) other))"
  proof (cases "other = node")
    case other: False
    then show ?thesis using assms(1) unfolding copies_finite_def by simp
  next
    case True
    show ?thesis
    proof (cases "java_started state node")
      case True
      with \<open>other = node\<close> assms(2) show ?thesis by simp
    next
      case False
      with \<open>other = node\<close> assms(1) show ?thesis
        by (cases "java_node state node")
           (simp_all add: copies_finite_def java_node_with_copies java_copies_def java_started_def)
    qed
  qed
qed

lemma copies_finite_with_write:
  "copies_finite state \<Longrightarrow> copies_finite (java_with_write state node pending remaining failed)"
  by (simp add: copies_finite_def)

lemma copies_finite_messages:
  "copies_finite state \<Longrightarrow> copies_finite (state\<lparr>java_messages := new_messages\<rparr>)"
  by (simp add: copies_finite_def)

lemma copies_finite_decommission:
  assumes "copies_finite state"
  shows "copies_finite (state\<lparr>java_node := (java_node state)(node := Decommissioned)\<rparr>)"
  unfolding copies_finite_def
proof
  fix other
  show "finite (ran (java_copies (state\<lparr>java_node := (java_node state)(node := Decommissioned)\<rparr>) other))"
    using assms unfolding copies_finite_def by (cases "other = node") (simp_all add: java_copies_def)
qed

lemma copies_finite_update_path:
  assumes "copies_finite state" "copies_finite other_state"
  shows "copies_finite (java_with_copies
                            state
                            node
                            ((java_copies other_state node)(path := Some target)))"
proof (rule copies_finite_with_copies[OF assms(1)])
  show "finite (ran ((java_copies other_state node)(path := Some target)))"
    using assms(2) unfolding copies_finite_def by (blast intro: finite_ran_update_some)
qed

lemma load_best_on_disk_state_exists_of_copies_finite:
  assumes "copies_finite state"
  shows "\<exists>disk. load_best_on_disk_state (java_copies state node) paths disk"
proof (rule load_best_on_disk_state_exists)
  have "path_copies (java_copies state node) paths \<subseteq> ran (java_copies state node)"
    unfolding path_copies_def ran_def by auto
  moreover have "finite (ran (java_copies state node))" using assms unfolding copies_finite_def by blast
  ultimately show "finite (path_copies (java_copies state node) paths)" by (rule finite_subset)
qed

end
