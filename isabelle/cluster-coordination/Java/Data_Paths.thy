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
  that the model does not follow (every copy is one that a write of the node could have left, \<open>copies_ok\<close>).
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
  node's own writes leave copies on its paths that are ahead of the disk that it has persisted: a write that fails
  leaves some paths and some not, and a restart that follows may read them. Every copy on a path is either
  strictly earlier than the persisted disk in the order of copies, or ahead of it in one of the ways below, with any
  term, because a path that was left out while the node joined a later term keeps the term that it had (\<open>ahead_any\<close>).
  That every path of every reachable state is like this is proved (\<open>copies_ok\<close>), so the only contract of a restart is
  that it is given one of the paths that the node recorded (\<open>restart_paths_ok\<close>, \<open>recorded_ok\<close>).

  \<open>ahead_ok\<close> says that a copy is a base disk, with a term that is not behind the term of \<open>persisted\<close> (the restart catches the
  term up). A base disk is one of the following (\<open>ahead_base\<close>).

  \<^item> \<open>persisted\<close> itself, which with a later term is what a vote leaves behind.
  \<^item> The disk that accepting a publish request makes, for a request that was sent, from a position after the position
    of \<open>persisted\<close>, in the term of \<open>persisted\<close> or an earlier one. A publication of an earlier term is one that the node
    accepted, without responding to it, before it joined the term that it is in now.
  \<^item> The disk that applying a commit makes, for a commit that was sent for the accepted position of \<open>persisted\<close>: the
    committed configuration becomes the accepted one.
  \<^item> The disk that bootstrapping makes, for a node that has no state yet: the initial value and configurations.
  \<^item> The stale disk that a write of a node that is not master-eligible makes: a position that is not behind the position
    of \<open>persisted\<close>, in a term that \<open>persisted\<close> has joined, with a value that a worker could claim at that position
    (\<open>claim_pair\<close>), and the stale marker as both configurations. A worker of a data node writes such a disk when it
    writes the state that it claimed, and a coordinating-only node when it replaces its disk with the empty state. The
    value of a disk with stale configurations is of no consequence: the node can never win an election from it.

  A copy that a restart reads is simulated by the abstract node catching up with it (\<open>Disk\<close>), as it does with the disk of a
  node that is not master-eligible. The caller may not remove every recorded path, which could lose what the node
  persisted.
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
  "ahead_base initial_configuration messages persisted base \<longleftrightarrow>
    base = persisted
    \<or> (\<exists>sender destination request payload.
         Publish_Msg sender destination request payload \<in> messages
         \<and> position_term (publication_position request) \<le> disk_term persisted
         \<and> disk_position persisted < publication_position request
         \<and> base = \<lparr>
           disk_term                    = disk_term persisted,
           disk_position                = publication_position request,
           disk_value                   = payload,
           disk_accepted_configuration  = publication_config request,
           disk_committed_configuration = publication_previous_config request
         \<rparr>
         \<and> 0 < position_term (publication_position request)
         \<and> publication_config request \<noteq> stale_config)
    \<or> (\<exists>leader destination commit_position.
         Commit_Msg leader destination commit_position \<in> messages
         \<and> commit_position = disk_position persisted
         \<and> position_term commit_position \<le> disk_term persisted
         \<and> disk_accepted_configuration persisted \<noteq> {}
         \<and> disk_accepted_configuration persisted \<noteq> stale_config
         \<and> base = persisted\<lparr>disk_committed_configuration := disk_accepted_configuration persisted\<rparr>)
    \<or> (disk_accepted_configuration persisted = {}
       \<and> position_term (disk_position persisted) = 0
       \<and> base = persisted\<lparr>
         disk_value                   := initial_value,
         disk_accepted_configuration  := initial_configuration,
         disk_committed_configuration := initial_configuration
       \<rparr>)
    \<or> (\<exists>other_position other_value.
         position_term other_position \<le> disk_term persisted
         \<and> normalized (disk_position persisted) \<le> normalized other_position
         \<and> claim_pair messages other_position other_value
         \<and> base = persisted\<lparr>
           disk_position                := other_position,
           disk_value                   := other_value,
           disk_accepted_configuration  := stale_config,
           disk_committed_configuration := stale_config
         \<rparr>)"

definition ahead_any ::
  "config \<Rightarrow> message set \<Rightarrow> on_disk_state \<Rightarrow> on_disk_state \<Rightarrow> bool" where
  "ahead_any initial_configuration messages persisted copy \<longleftrightarrow>
    (\<exists>base later.
       ahead_base initial_configuration messages persisted base
       \<and> copy = base\<lparr>disk_term := later\<rparr>)"

definition ahead_ok ::
  "config \<Rightarrow> message set \<Rightarrow> on_disk_state \<Rightarrow> on_disk_state \<Rightarrow> bool" where
  "ahead_ok initial_configuration messages persisted copy \<longleftrightarrow>
    (\<exists>base later.
       ahead_base initial_configuration messages persisted base
       \<and> disk_term persisted \<le> later
       \<and> copy = base\<lparr>disk_term := later\<rparr>)"

text \<open>
  \<^bold>\<open>Copies that are ahead of a disk are not below it.\<close> The order of copies of \<open>ahead_base\<close> disks:
  a disk that is ahead of \<open>persisted\<close> in any of the ways of \<open>ahead_base\<close> ranks at least as high as \<open>persisted\<close>
  (\<open>ahead_base_rank_le\<close>), and the term is not in the order (\<open>on_disk_state_order_term\<close>), so a copy that is
  \<open>ahead_any\<close> of \<open>persisted\<close> is not below it (\<open>ahead_any_rank_le\<close>).
\<close>

lemma on_disk_state_order_term[simp]: "on_disk_state_order (disk\<lparr>disk_term := new_term\<rparr>) = on_disk_state_order disk"
  by (simp add: on_disk_state_order_def)

lemma on_disk_state_order_less:
  assumes "normalized (disk_position first) < normalized (disk_position second)"
  shows "on_disk_state_order first < on_disk_state_order second"
  using assms unfolding on_disk_state_order_def by simp

lemma normalized_less_positive:
  assumes "first < second" "0 < position_term second"
  shows "normalized first < normalized second"
  using assms by (cases first; cases second) (auto simp: normalized_def position_less_iff)


lemma on_disk_state_order_le_stale:
  assumes "normalized (disk_position first) \<le> normalized (disk_position second)"
    "disk_accepted_configuration second = stale_config" "disk_committed_configuration second = stale_config"
  shows "on_disk_state_order first \<le> on_disk_state_order second"
proof (cases "normalized (disk_position first) < normalized (disk_position second)")
  case True
  then show ?thesis by (intro less_imp_le on_disk_state_order_less)
next
  case False
  with assms(1) have "normalized (disk_position first) = normalized (disk_position second)" by simp
  then show ?thesis using assms(2,3) unfolding on_disk_state_order_def by (auto simp: less_eq_prod_def less_le)
qed

lemma ahead_base_cases:
  assumes "ahead_base initial_configuration messages persisted base"
  obtains
    (same) "base = persisted"
  | (publish) sender destination request payload where
      "Publish_Msg sender destination request payload \<in> messages"
      "position_term (publication_position request) \<le> disk_term persisted"
      "disk_position persisted < publication_position request"
      "base = \<lparr>
        disk_term                    = disk_term persisted,
        disk_position                = publication_position request,
        disk_value                   = payload,
        disk_accepted_configuration  = publication_config request,
        disk_committed_configuration = publication_previous_config request
      \<rparr>"
      "0 < position_term (publication_position request)"
      "publication_config request \<noteq> stale_config"
  | (commit) leader destination commit_position where
      "Commit_Msg leader destination commit_position \<in> messages"
      "commit_position = disk_position persisted"
      "position_term commit_position \<le> disk_term persisted"
      "disk_accepted_configuration persisted \<noteq> {}"
      "disk_accepted_configuration persisted \<noteq> stale_config"
      "base = persisted\<lparr>disk_committed_configuration := disk_accepted_configuration persisted\<rparr>"
  | (bootstrap) "disk_accepted_configuration persisted = {}" "position_term (disk_position persisted) = 0"
      "base = persisted\<lparr>
        disk_value                   := initial_value,
        disk_accepted_configuration  := initial_configuration,
        disk_committed_configuration := initial_configuration
      \<rparr>"
  | (stale_write) other_position other_value where
      "position_term other_position \<le> disk_term persisted"
      "normalized (disk_position persisted) \<le> normalized other_position"
      "claim_pair messages other_position other_value"
      "base = persisted\<lparr>
        disk_position                := other_position,
        disk_value                   := other_value,
        disk_accepted_configuration  := stale_config,
        disk_committed_configuration := stale_config
      \<rparr>"
  using assms unfolding ahead_base_def by (elim disjE exE conjE) (blast intro: that)


lemma ahead_base_rank_le:
  assumes "ahead_base initial_configuration messages persisted base"
  shows "on_disk_state_order persisted \<le> on_disk_state_order base"
  using assms
proof (cases rule: ahead_base_cases)
  case same
  then show ?thesis by simp
next
  case (publish sender destination request payload)
  then show ?thesis
    by (intro less_imp_le on_disk_state_order_less)
       (use normalized_less_positive[of "disk_position persisted" "publication_position request"] in simp)
next
  case (commit leader destination commit_position)
  show ?thesis
  proof (cases "disk_committed_configuration persisted = disk_accepted_configuration persisted")
    case True
    then have "base = persisted" using commit(6) by simp
    then show ?thesis by simp
  next
    case False
    then show ?thesis using commit(6) unfolding on_disk_state_order_def by simp
  qed
next
  case bootstrap
  then show ?thesis unfolding on_disk_state_order_def by (auto simp: less_eq_prod_def stale_config_def)
next
  case (stale_write other_position other_value)
  then show ?thesis by (intro on_disk_state_order_le_stale) simp_all
qed


lemma ahead_any_rank_le:
  assumes "ahead_any initial_configuration messages persisted copy"
  shows "on_disk_state_order persisted \<le> on_disk_state_order copy"
proof -
  from assms obtain base later where "ahead_base initial_configuration messages persisted base"
    and "copy = base\<lparr>disk_term := later\<rparr>"
    unfolding ahead_any_def by blast
  then show ?thesis using ahead_base_rank_le by simp
qed

text \<open>
  A step that only the node can take, which does not leave anything on the paths that a restart could read: the stale write
  of the worker of a data node, and the replacement of the disk of a coordinating-only node. The new disk has stale
  configurations and a position and a term that are not behind those of the old one. \<open>disk_step\<close> is a step that the
  persisted disk of a node can take.
\<close>

definition stale_step :: "on_disk_state \<Rightarrow> on_disk_state \<Rightarrow> bool" where
  "stale_step persisted next_disk \<longleftrightarrow>
    disk_accepted_configuration next_disk = stale_config
    \<and> disk_committed_configuration next_disk = stale_config
    \<and> normalized (disk_position persisted) \<le> normalized (disk_position next_disk)
    \<and> disk_term persisted \<le> disk_term next_disk
    \<and> position_term (disk_position next_disk) \<le> disk_term next_disk"

definition disk_step ::
  "config \<Rightarrow> message set \<Rightarrow> on_disk_state \<Rightarrow> on_disk_state \<Rightarrow> bool" where
  "disk_step initial_configuration messages persisted next_disk \<longleftrightarrow>
    ahead_ok initial_configuration messages persisted next_disk \<or> stale_step persisted next_disk"

text \<open>
  \<^bold>\<open>What every path of a node can hold.\<close> A disk with the stale marker as its accepted configuration has it as its
  committed one (\<open>disk_wf\<close>), and the term of its position is not later than its term: no write makes a disk that does not. \<open>copies_ok initial_configuration state\<close> says that
  every started node has such a disk, and that a coordinating-only node that has not replaced its disk
  remembers a position that was published, and that every copy that a path holds, whether the path is active or was left
  out of a restart, is strictly earlier than the persisted disk of the node (the disk that it last wrote to every active path, or
  that it read at a start that writes nothing) in the order of copies, or is ahead of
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
  \<^bold>\<open>The recorded paths, and the contract of a restart.\<close> The paths that held the disk of the node when its last write completed
  are its \<^emph>\<open>recorded\<close> paths (\<open>paths_recorded\<close>). A node writes its paths one at a time, so when a write fails some of its
  paths are ahead of the disk that the node has persisted and the rest are not; but every path that it wrote
  successfully holds a copy that is not below the disk that it persisted. The contract of a restart is therefore that the
  paths that it is given include one of the recorded paths (\<open>restart_paths_ok\<close>), which is weaker than asking for a path that
  holds the persisted disk exactly: another path may hold a later copy, and the restart reads that. A node that has
  recorded nothing, because it has never written any path, may be given any paths: what it persisted is the empty disk,
  which every copy is at least as good as (\<open>recorded_ok\<close>).

  \<open>recorded_holds store recorded persisted\<close> says what every recorded path holds: a copy that is not below \<open>persisted\<close> in the order
  of copies and whose term is not below its term, or nothing, if \<open>persisted\<close> is the empty disk; and if no path is recorded, \<open>persisted\<close>
  is the empty disk. \<open>recorded_ok\<close> says that it holds of every node that has started, that every copy of its paths
  is at least as good as the empty disk (no write leaves one that is not), and that it has an active path (a node has at
  least one data path). It holds in every reachable state: this is proved with \<open>copies_ok\<close> in \<open>Copies\<close>.
\<close>

definition recorded_holds :: "path_store \<Rightarrow> data_path set \<Rightarrow> on_disk_state \<Rightarrow> bool" where
  "recorded_holds store recorded persisted \<longleftrightarrow>
    (recorded = {} \<longrightarrow> persisted = no_on_disk_state)
    \<and> (\<forall>path\<in>recorded.
         (\<exists>copy. store path = Some copy
                 \<and> \<not> on_disk_state_order copy < on_disk_state_order persisted
                 \<and> disk_term persisted \<le> disk_term copy)
         \<or> (store path = None \<and> persisted = no_on_disk_state))"

definition recorded_ok :: "java_state \<Rightarrow> bool" where
  "recorded_ok state \<longleftrightarrow>
    (\<forall>node. java_started state node \<longrightarrow>
       java_active state node \<noteq> {}
       \<and> recorded_holds (java_copies state node) (java_recorded state node) (java_disk state node)
       \<and> \<not> on_disk_state_order (java_disk state node) < on_disk_state_order no_on_disk_state
       \<and> (\<forall>path copy. java_copies state node path = Some copy \<longrightarrow>
            \<not> on_disk_state_order copy < on_disk_state_order no_on_disk_state))"

text \<open>
  The contract of a restart, which is what the operator chooses: the paths that it is given include one of the recorded
  paths of the node, so a restart does not lose what the node persisted, or the node has recorded nothing.
\<close>

definition restart_paths_ok :: "data_path set \<Rightarrow> data_path set \<Rightarrow> bool" where
  "restart_paths_ok recorded paths \<longleftrightarrow> recorded = {} \<or> recorded \<inter> paths \<noteq> {}"

lemma ahead_ok_persisted: "ahead_ok initial_configuration messages persisted persisted"
proof -
  have "ahead_base initial_configuration messages persisted persisted" unfolding ahead_base_def by simp
  moreover have "persisted = persisted\<lparr>disk_term := disk_term persisted\<rparr>" by simp
  ultimately show ?thesis unfolding ahead_ok_def by blast
qed

text \<open>
  A restart that is given paths that meet the recorded paths reads a disk that is ahead of the persisted one
  (\<open>ahead_ok\<close>), whatever the other paths hold, as long as every copy is legitimate and none is below the empty disk. The
  best copy that it reads is at least as good as the copy on the recorded path, which is not below the persisted
  disk, so it is not strictly below it, so it is ahead of it; and the restart raises its term to the greatest that a path
  holds, which is not below that of the persisted disk.
\<close>

lemma restart_paths_ok_read:
  assumes ok: "restart_paths_ok recorded paths"
  assumes holds: "recorded_holds store recorded persisted"
  assumes above: "\<forall>path copy. store path = Some copy \<longrightarrow>
                    \<not> on_disk_state_order copy < on_disk_state_order no_on_disk_state"
  assumes copies: "\<forall>path copy. store path = Some copy \<longrightarrow>
                    on_disk_state_order copy < on_disk_state_order persisted
                    \<or> ahead_any initial_configuration messages persisted copy"
  assumes read: "load_best_on_disk_state store paths disk"
  shows "ahead_ok initial_configuration messages persisted disk"
proof -
  have home: "(\<exists>path\<in>paths. \<exists>copy. store path = Some copy
                                   \<and> \<not> on_disk_state_order copy < on_disk_state_order persisted
                                   \<and> disk_term persisted \<le> disk_term copy)
              \<or> persisted = no_on_disk_state"
  proof (cases "recorded = {}")
    case True
    then show ?thesis using holds unfolding recorded_holds_def by blast
  next
    case False
    with ok obtain path where in_both: "path \<in> recorded" "path \<in> paths" unfolding restart_paths_ok_def by blast
    from holds in_both(1) show ?thesis unfolding recorded_holds_def using in_both(2) by blast
  qed
  show ?thesis
  proof (cases "path_copies store paths = {}")
    case True
    with read have disk_empty: "disk = no_on_disk_state" unfolding load_best_on_disk_state_def by simp
    have "persisted = no_on_disk_state"
      using home True unfolding path_copies_def by blast
    then show ?thesis using disk_empty by (simp add: ahead_ok_persisted)
  next
    case nonempty: False
    with read obtain best where best_in: "best \<in> path_copies store paths"
      and best_max: "\<And>other. other \<in> path_copies store paths \<Longrightarrow> on_disk_state_order other \<le> on_disk_state_order best"
      and term_ge: "\<And>other. other \<in> path_copies store paths \<Longrightarrow> disk_term other \<le> disk_term disk"
      and disk_eq: "disk = best\<lparr>disk_term := disk_term disk\<rparr>"
      unfolding load_best_on_disk_state_def by auto
    from best_in obtain best_path where best_path: "best_path \<in> paths" "store best_path = Some best"
      unfolding path_copies_def by blast
    have not_below: "\<not> on_disk_state_order best < on_disk_state_order persisted"
      using home
    proof
      assume "\<exists>path\<in>paths. \<exists>copy. store path = Some copy
                                  \<and> \<not> on_disk_state_order copy < on_disk_state_order persisted
                                  \<and> disk_term persisted \<le> disk_term copy"
      then obtain path copy where copy: "path \<in> paths" "store path = Some copy"
        "\<not> on_disk_state_order copy < on_disk_state_order persisted" by blast
      then have "copy \<in> path_copies store paths" unfolding path_copies_def by blast
      from best_max[OF this] copy(3) show ?thesis by simp
    next
      assume "persisted = no_on_disk_state"
      then show ?thesis using above best_path(2) by blast
    qed
    from copies best_path(2) not_below have "ahead_any initial_configuration messages persisted best" by blast
    then obtain base later where base: "ahead_base initial_configuration messages persisted base"
      and best_eq: "best = base\<lparr>disk_term := later\<rparr>"
      unfolding ahead_any_def by blast
    have persisted_term: "disk_term persisted \<le> disk_term disk"
      using home
    proof
      assume "\<exists>path\<in>paths. \<exists>copy. store path = Some copy
                                  \<and> \<not> on_disk_state_order copy < on_disk_state_order persisted
                                  \<and> disk_term persisted \<le> disk_term copy"
      then obtain path copy where copy: "path \<in> paths" "store path = Some copy" "disk_term persisted \<le> disk_term copy"
        by blast
      then have "copy \<in> path_copies store paths" unfolding path_copies_def by blast
      from term_ge[OF this] copy(3) show ?thesis by simp
    next
      assume "persisted = no_on_disk_state"
      then show ?thesis by (simp add: no_on_disk_state_def)
    qed
    moreover have "disk = base\<lparr>disk_term := disk_term disk\<rparr>" using disk_eq best_eq by simp
    ultimately show ?thesis using base unfolding ahead_ok_def by blast
  qed
qed

text \<open>
  \<^bold>\<open>The contract of a start.\<close> \<open>restart_contract state node paths disk\<close> is what the operator and the read promise when \<open>node\<close> is
  started with the paths \<open>paths\<close>, having read \<open>disk\<close>: \<open>disk\<close> is what \<open>loadBestOnDiskState\<close> reads from the paths
  (\<open>load_best_on_disk_state\<close>), the paths are not empty (\<open>paths \<noteq> {}\<close>: a node has at least one data path, so a start is never
  given none), and they meet the recorded
  paths of the node (\<open>restart_paths_ok\<close>), so the start does not lose what the node persisted. It is a condition on the state in
  which the start begins, because the writes of the start can overwrite the recorded paths. What the rest of the model needs
  of a start in every state that the start passes through is \<open>start_target\<close>: the disk that was read is one that a write of
  the node could have left behind (\<open>ahead_ok\<close>), or the empty disk for a node that has nothing on any path. The node does
  not persist anything until the start returns, so \<open>start_target\<close> keeps holding while the start writes the paths.
\<close>

definition restart_contract :: "java_state \<Rightarrow> node \<Rightarrow> data_path set \<Rightarrow> on_disk_state \<Rightarrow> bool" where
  "restart_contract state node paths disk \<longleftrightarrow>
    load_best_on_disk_state (java_copies state node) paths disk
    \<and> paths \<noteq> {}
    \<and> restart_paths_ok (java_recorded state node) paths"

definition start_target :: "config \<Rightarrow> java_state \<Rightarrow> node \<Rightarrow> on_disk_state \<Rightarrow> bool" where
  "start_target initial_configuration state node disk \<longleftrightarrow>
    (java_started state node \<longrightarrow> ahead_ok
                                   initial_configuration
                                   (java_messages state)
                                   (java_disk state node)
                                   disk)
    \<and> (\<not> java_started state node \<longrightarrow> disk = no_on_disk_state)"

lemma ahead_ok_rank_term:
  assumes "ahead_ok initial_configuration messages persisted copy"
  shows "on_disk_state_order persisted \<le> on_disk_state_order copy" "disk_term persisted \<le> disk_term copy"
proof -
  from assms obtain base later where hb: "ahead_base initial_configuration messages persisted base"
    and le: "disk_term persisted \<le> later" and copy_eq: "copy = base\<lparr>disk_term := later\<rparr>"
    unfolding ahead_ok_def by blast
  show "on_disk_state_order persisted \<le> on_disk_state_order copy"
    using ahead_base_rank_le[OF hb] copy_eq by simp
  show "disk_term persisted \<le> disk_term copy" using le copy_eq by simp
qed

lemma unstarted_disk_eq: "unstarted_disk = no_on_disk_state"
  by (simp add: unstarted_disk_def no_on_disk_state_def)

text \<open>
  A step that leaves the active paths, the recorded paths, the copies and the disk of every node that it leaves started as they
  were keeps \<open>recorded_ok\<close>.
\<close>

lemma recorded_ok_same:
  assumes ok: "recorded_ok state"
  assumes started: "\<And>node. java_started next_state node \<Longrightarrow> java_started state node"
  assumes same: "\<And>node. java_started next_state node \<Longrightarrow>
                    java_active next_state node = java_active state node
                    \<and> java_copies next_state node = java_copies state node
                    \<and> java_recorded next_state node = java_recorded state node
                    \<and> java_disk next_state node = java_disk state node"
  shows "recorded_ok next_state"
  unfolding recorded_ok_def
proof (intro allI impI)
  fix node
  assume next_started: "java_started next_state node"
  from same[OF next_started] have eqs: "java_active next_state node = java_active state node"
    "java_copies next_state node = java_copies state node"
    "java_recorded next_state node = java_recorded state node"
    "java_disk next_state node = java_disk state node" by simp_all
  from ok started[OF next_started] show
    "java_active next_state node \<noteq> {}
     \<and> recorded_holds
           (java_copies next_state node)
           (java_recorded next_state node)
           (java_disk next_state node)
     \<and> \<not> on_disk_state_order (java_disk next_state node) < on_disk_state_order no_on_disk_state
     \<and> (\<forall>path copy. java_copies next_state node path = Some copy \<longrightarrow>
          \<not> on_disk_state_order copy < on_disk_state_order no_on_disk_state)"
    unfolding eqs recorded_ok_def by blast
qed

lemma restart_contract_paths: "restart_contract state node paths disk \<Longrightarrow> paths \<noteq> {}"
  unfolding restart_contract_def by blast

lemma start_target_of_restart_contract:
  assumes ok: "restart_contract state node paths disk"
  assumes copies: "copies_ok initial_configuration state"
  assumes recorded: "recorded_ok state"
  shows "start_target initial_configuration state node disk"
  unfolding start_target_def
proof (intro conjI impI)
  assume started: "java_started state node"
  from ok have read: "load_best_on_disk_state (java_copies state node) paths disk"
    and paths_ok: "restart_paths_ok (java_recorded state node) paths"
    unfolding restart_contract_def by blast+
  have all_legit: "\<forall>path copy. java_copies state node path = Some copy \<longrightarrow>
          on_disk_state_order copy < on_disk_state_order (java_disk state node)
          \<or> ahead_any initial_configuration (java_messages state) (java_disk state node) copy"
    using copies unfolding copies_ok_def by blast
  from recorded started have holds: "recorded_holds
                                         (java_copies state node)
                                         (java_recorded state node)
                                         (java_disk state node)"
    and above: "\<forall>path copy. java_copies state node path = Some copy \<longrightarrow>
                  \<not> on_disk_state_order copy < on_disk_state_order no_on_disk_state"
    unfolding recorded_ok_def by blast+
  show "ahead_ok initial_configuration (java_messages state) (java_disk state node) disk"
    by (rule restart_paths_ok_read[OF paths_ok holds above all_legit read])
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

lemma ran_update_some: "ran (store(path := Some disk)) \<subseteq> insert disk (ran store)"
  unfolding ran_def by auto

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
    using assms unfolding copies_finite_def by (cases "other = node") simp_all
qed

lemma copies_finite_start:
  assumes "copies_finite state"
  shows "copies_finite (java_start state node disk memory paths recorded)"
  unfolding copies_finite_def
proof
  fix other
  show "finite (ran (java_copies (java_start state node disk memory paths recorded) other))"
    using assms unfolding copies_finite_def by (cases "other = node") simp_all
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

lemma copies_finite_to_starting[simp]:
  "copies_finite (java_to_starting state node action remaining) = copies_finite state"
  by (simp add: copies_finite_def)

lemma copies_finite_with_recorded[simp]:
  "copies_finite (java_with_recorded state node recorded) = copies_finite state"
  by (simp add: copies_finite_def)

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

section \<open>The greatest lower bound of the copies on a set of paths\<close>

text \<open>
  \<^bold>\<open>Proof devices, with no Java counterpart.\<close> The definitions in this section say what the paths of a node
  guarantee to a restart. They are used by the invariants that justify deriving the persisted disk from the copies.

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
  Hilbert's choice (\<open>SOME\<close>), and the empty disk if there is none. A later definition of \<open>java_disk\<close> from the copies can use it
  (with \<open>paths_recorded\<close> for \<open>paths\<close>).

  \<^bold>\<open>How it is canonicalised, and why no use depends on the choice.\<close> The choice is not canonical: it is a function of the copies and the \<^emph>\<open>set\<close>
  of paths (not of an order of the paths, which a fixed choice would add), and among the greatest lower bounds it picks an arbitrary one. What
  is canonical is the \<^emph>\<open>class\<close> of the result. Any two greatest lower bounds are a \<open>stale_tie\<close> (\<open>glb_stale_tie\<close>, \<open>derived_disk_stale_tie\<close>, given
  \<open>stale_copies_ok\<close> of the copies): they have the same rank, term, configurations and normalized position, and they are equal unless the
  disk is stale, in which case \<open>disk_value\<close> and the unnormalized position at term zero can differ, and both claim their pair and are
  well-formed. Every use of the persisted disk that the model makes is insensitive to a stale tie: the order of copies, the term,
  \<open>recorded_holds\<close> (\<open>recorded_holds_stale_tie\<close>), the legitimacy of a copy (\<open>copy_legit_stale_tie\<close>, \<open>ahead_any_stale_tie\<close>), the targets of a
  write and of a start (\<open>ahead_ok_stale_tie\<close>, \<open>start_target_stale_tie\<close>), and the steps of a node (\<open>disk_step_stale_tie\<close>); the link reads
  only terms and normalized positions and, for a stale disk, nothing else (the claim and the well-formedness are what the link needs of a stale
  disk, and a tie has them: \<open>stale_tie\<close>). In particular the comparison of the publish case of \<open>ahead_base\<close> is not changed by a tie
  (\<open>position_less_tie\<close>). No statement of the model distinguishes the members of a class, so a proof that depends on the class holds
  for the result of the choice.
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

section \<open>Stale ties: disks that the model cannot tell apart\<close>

text \<open>
  \<^bold>\<open>What a tie is.\<close> Two greatest lower bounds of the copies of a set of paths (\<open>glb_of_paths\<close>) have the same rank and the same term. By
  \<open>glb_tie\<close> they then agree in the configurations and in the normalized position, and they are equal unless the disk is stale. Two stale
  disks can differ in \<open>disk_value\<close> and in the unnormalized position at term zero (a stale write takes the position and the value of a
  claimed state, whose normalized position is all that the order of copies reads). \<open>stale_tie messages first second\<close> says that
  \<open>first\<close> and \<open>second\<close> are such disks: the same rank, term, configurations and normalized position; if they are stale, both are
  well-formed (\<open>disk_wf\<close>) and both hold a position and a value that a worker could claim (\<open>claim_pair\<close>); and if they are not stale,
  they are equal. It is symmetric and reflexive on a disk that is \<open>stale_copy_ok\<close>.

  \<^bold>\<open>The invariant for the copies.\<close> \<open>stale_copy_ok messages copy\<close> says that a copy with the stale marker as its accepted configuration is
  well-formed and claims a pair of position and value. \<open>stale_copies_ok\<close> says it of every copy that any path of any node holds. It is
  proved of every reachable state in \<open>Copies\<close> (\<open>stale_copies_ok_call\<close>), and it is a conjunct of \<open>java_invariants\<close>. It is a separate invariant from
  \<open>copies_ok\<close>, as \<open>recorded_ok\<close> is, because a copy can be below the persisted disk and then \<open>copies_ok\<close> says nothing of it, but a later
  derived disk can be that copy.
\<close>

definition stale_copy_ok :: "message set \<Rightarrow> on_disk_state \<Rightarrow> bool" where
  "stale_copy_ok messages copy \<longleftrightarrow>
    (disk_accepted_configuration copy = stale_config \<longrightarrow>
       claim_pair messages (disk_position copy) (disk_value copy) \<and> disk_wf copy)"

definition stale_copies_ok :: "java_state \<Rightarrow> bool" where
  "stale_copies_ok state \<longleftrightarrow>
    (\<forall>node path copy. java_copies state node path = Some copy \<longrightarrow> stale_copy_ok (java_messages state) copy)"

definition stale_tie :: "message set \<Rightarrow> on_disk_state \<Rightarrow> on_disk_state \<Rightarrow> bool" where
  "stale_tie messages first second \<longleftrightarrow>
    on_disk_state_order first = on_disk_state_order second
    \<and> disk_term first = disk_term second
    \<and> disk_accepted_configuration first = disk_accepted_configuration second
    \<and> disk_committed_configuration first = disk_committed_configuration second
    \<and> normalized (disk_position first) = normalized (disk_position second)
    \<and> (disk_accepted_configuration first = stale_config \<longrightarrow>
         claim_pair messages (disk_position first) (disk_value first)
         \<and> claim_pair messages (disk_position second) (disk_value second)
         \<and> disk_wf first
         \<and> disk_wf second)
    \<and> (disk_accepted_configuration first \<noteq> stale_config \<longrightarrow> first = second)"

lemma stale_tie_refl: "stale_copy_ok messages disk \<Longrightarrow> stale_tie messages disk disk"
  unfolding stale_tie_def stale_copy_ok_def by blast

lemma stale_tie_sym:
  assumes "stale_tie messages first second"
  shows "stale_tie messages second first"
  using assms unfolding stale_tie_def by metis

lemma stale_copy_ok_mono:
  assumes "stale_copy_ok messages copy" "messages \<subseteq> more_messages"
  shows "stale_copy_ok more_messages copy"
  using assms unfolding stale_copy_ok_def claim_pair_def published_pair_def published_position_def by blast

text \<open>
  \<^bold>\<open>The position comparison of a publication.\<close> The publish case of \<open>ahead_base\<close> compares the \<^emph>\<open>unnormalized\<close> position of the
  persisted disk with the position of a publish request: \<open>disk_position persisted < publication_position request\<close>. A tie does not
  change the result. The request has a term above zero (\<open>ahead_base\<close> requires it). A position at term zero is below every such
  position, whatever its version, and normalized positions that are equal are equal positions unless the term is zero.
\<close>

lemma position_less_tie:
  fixes first second :: position
  assumes "normalized first = normalized second" "first < request_position" "0 < position_term request_position"
  shows "second < request_position"
  using assms by (cases first; cases second; cases request_position) (auto simp: normalized_def position_less_iff split: if_splits)

text \<open>
  \<^bold>\<open>Ahead of a stale tie.\<close> A disk that is ahead of \<open>first\<close> is ahead of \<open>second\<close> in the same way, when \<open>first\<close> and \<open>second\<close> are a stale tie,
  and it is the same disk. The \<open>same\<close> case is the one where the disk differs from \<open>second\<close>: it is then the stale write of the position and
  the value of \<open>first\<close>, which \<open>second\<close> may do because \<open>first\<close> claims them. The publish case reads the persisted disk only through its
  term and the comparison of positions (\<open>position_less_tie\<close>). The commit and the bootstrap case need a disk that is not stale, so for a stale tie
  they do not occur.
\<close>

lemma ahead_base_stale_tie:
  assumes tie: "stale_tie messages first second"
  assumes base: "ahead_base initial_configuration messages first base"
  shows "ahead_base initial_configuration messages second base"
proof (cases "disk_accepted_configuration first = stale_config")
  case False
  then have "first = second" using tie unfolding stale_tie_def by blast
  then show ?thesis using base by simp
next
  case stale: True
  from tie stale have facts:
    "disk_term first = disk_term second"
    "normalized (disk_position first) = normalized (disk_position second)"
    "disk_accepted_configuration second = stale_config"
    "disk_committed_configuration first = disk_committed_configuration second"
    "claim_pair messages (disk_position first) (disk_value first)"
    "disk_wf first"
    unfolding stale_tie_def by auto
  have comm_first: "disk_committed_configuration first = stale_config" using facts(6) stale unfolding disk_wf_def by simp
  from base show ?thesis
  proof (cases rule: ahead_base_cases)
    case same
    have "base = second\<lparr>
      disk_position                := disk_position first,
      disk_value                   := disk_value first,
      disk_accepted_configuration  := stale_config,
      disk_committed_configuration := stale_config
    \<rparr>"
      using same facts comm_first stale by (cases first; cases second) simp
    moreover have "position_term (disk_position first) \<le> disk_term second"
      using facts(6) facts(1) unfolding disk_wf_def by simp
    ultimately show ?thesis
      unfolding ahead_base_def using facts(2,5) by (auto intro!: exI[where x = "disk_position first"] exI[where x = "disk_value first"])
  next
    case (publish sender destination request payload)
    have less: "disk_position second < publication_position request"
      using position_less_tie[OF facts(2) publish(3) publish(5)] .
    show ?thesis
      unfolding ahead_base_def
      by (intro disjI2 disjI1 exI[of _ sender] exI[of _ destination] exI[of _ request] exI[of _ payload] conjI)
         (use publish less facts(1) in simp_all)
  next
    case (commit leader destination commit_position)
    then show ?thesis using stale by simp
  next
    case bootstrap
    then show ?thesis using stale by simp
  next
    case (stale_write other_position other_value)
    have base_eq: "base = second\<lparr>
      disk_position                := other_position,
      disk_value                   := other_value,
      disk_accepted_configuration  := stale_config,
      disk_committed_configuration := stale_config
    \<rparr>"
      using stale_write(4) facts comm_first stale by (cases first; cases second) simp
    show ?thesis
      unfolding ahead_base_def
      by (intro disjI2 exI[of _ other_position] exI[of _ other_value] conjI)
         (use stale_write base_eq facts(1,2) in simp_all)
  qed
qed

lemma ahead_any_stale_tie:
  assumes "stale_tie messages first second" "ahead_any initial_configuration messages first copy"
  shows "ahead_any initial_configuration messages second copy"
  using assms ahead_base_stale_tie unfolding ahead_any_def by blast

lemma ahead_ok_stale_tie:
  assumes "stale_tie messages first second" "ahead_ok initial_configuration messages first copy"
  shows "ahead_ok initial_configuration messages second copy"
proof -
  from assms(2) obtain base later where "ahead_base initial_configuration messages first base"
    "disk_term first \<le> later" "copy = base\<lparr>disk_term := later\<rparr>" unfolding ahead_ok_def by blast
  moreover have "disk_term second = disk_term first" using assms(1) unfolding stale_tie_def by simp
  ultimately show ?thesis using ahead_base_stale_tie[OF assms(1)] unfolding ahead_ok_def by auto
qed

text \<open>
  The other statements that use the persisted disk read it through its rank, its term and its normalized position, so a tie does not
  change them: a copy that ranks below the persisted disk, a step of the persisted disk (\<open>disk_step\<close>, \<open>stale_step\<close>), the legitimacy of a copy
  (the disjunction of \<open>copies_ok\<close>), and the target of a start.
\<close>

lemma stale_step_stale_tie:
  assumes "stale_tie messages first second" "stale_step first next_disk"
  shows "stale_step second next_disk"
  using assms unfolding stale_step_def stale_tie_def by simp

lemma disk_step_stale_tie:
  assumes "stale_tie messages first second" "disk_step
                                                 initial_configuration
                                                 messages
                                                 first
                                                 next_disk"
  shows "disk_step initial_configuration messages second next_disk"
  using assms ahead_ok_stale_tie stale_step_stale_tie unfolding disk_step_def by blast

lemma copy_legit_stale_tie:
  assumes "stale_tie messages first second"
  assumes "on_disk_state_order copy < on_disk_state_order first
           \<or> ahead_any initial_configuration messages first copy"
  shows "on_disk_state_order copy < on_disk_state_order second
         \<or> ahead_any initial_configuration messages second copy"
proof -
  have rank: "on_disk_state_order second = on_disk_state_order first"
    using assms(1) unfolding stale_tie_def by simp
  show ?thesis using assms(2) ahead_any_stale_tie[OF assms(1)] rank by auto
qed

lemma start_target_stale_tie:
  assumes "start_target initial_configuration state node disk" "java_started state node"
  assumes "stale_tie (java_messages state) (java_disk state node) other"
  shows "ahead_ok initial_configuration (java_messages state) other disk"
  using assms ahead_ok_stale_tie unfolding start_target_def by blast

lemma recorded_holds_stale_tie:
  assumes "stale_tie messages first second" "recorded_holds store recorded first"
  shows "recorded_holds store recorded second"
proof -
  have order: "on_disk_state_order first = on_disk_state_order second" "disk_term first = disk_term second"
    using assms(1) unfolding stale_tie_def by simp_all
  have empty: "first = no_on_disk_state \<Longrightarrow> second = no_on_disk_state"
    using assms(1) unfolding stale_tie_def by (simp add: no_on_disk_state_def)
  have empty_back: "second = no_on_disk_state \<Longrightarrow> first = no_on_disk_state"
    using assms(1) unfolding stale_tie_def by (simp add: no_on_disk_state_def)
  show ?thesis using assms(2) unfolding recorded_holds_def by (auto simp: order dest: empty_back empty)
qed

text \<open>
  \<^bold>\<open>The greatest lower bounds are stale ties.\<close> If every copy that a path holds is \<open>stale_copy_ok\<close>, then every greatest lower bound of the copies is
  \<open>stale_copy_ok\<close> (it is the copy of a path, or the empty disk, which is not stale), and two greatest lower bounds are a stale tie. This is
  what makes \<open>derived_disk\<close> a function of the copies up to a tie.
\<close>

lemma glb_stale_copy_ok:
  assumes glb: "glb_of_paths store paths disk"
  assumes stale: "\<And>path copy. store path = Some copy \<Longrightarrow> stale_copy_ok messages copy"
  shows "stale_copy_ok messages disk"
proof -
  from glb obtain path where path: "path_disk store path = disk" unfolding glb_of_paths_def by blast
  show ?thesis
  proof (cases "store path")
    case None
    then have "disk = no_on_disk_state" using path by (simp add: path_disk_def)
    then show ?thesis by (simp add: no_on_disk_state_def stale_copy_ok_def)
  next
    case (Some copy)
    then show ?thesis using path stale by (simp add: path_disk_def)
  qed
qed

lemma glb_stale_tie:
  assumes boot: "initial_configuration \<noteq> {}"
  assumes legit: "\<And>path copy. store path = Some copy \<Longrightarrow>
                    on_disk_state_order copy < on_disk_state_order persisted
                    \<or> ahead_any initial_configuration messages persisted copy"
  assumes holds: "recorded_holds store recorded persisted"
  assumes stale: "\<And>path copy. store path = Some copy \<Longrightarrow> stale_copy_ok messages copy"
  assumes glb_persisted: "glb_of_paths store recorded persisted"
  assumes glb_other: "glb_of_paths store recorded other"
  shows "stale_tie messages persisted other"
proof -
  have ties: "on_disk_state_order other = on_disk_state_order persisted
              \<and> disk_term other = disk_term persisted
              \<and> disk_accepted_configuration other = disk_accepted_configuration persisted
              \<and> disk_committed_configuration other = disk_committed_configuration persisted
              \<and> normalized (disk_position other) = normalized (disk_position persisted)
              \<and> (disk_accepted_configuration persisted \<noteq> stale_config \<longrightarrow> other = persisted)"
    by (rule glb_tie[OF boot legit holds glb_persisted glb_other])
  have ok_persisted: "stale_copy_ok messages persisted" by (rule glb_stale_copy_ok[OF glb_persisted stale])
  have ok_other: "stale_copy_ok messages other" by (rule glb_stale_copy_ok[OF glb_other stale])
  show ?thesis
    using ties ok_persisted ok_other unfolding stale_tie_def stale_copy_ok_def by auto
qed

lemma derived_disk_stale_tie:
  assumes boot: "initial_configuration \<noteq> {}"
  assumes legit: "\<And>path copy. store path = Some copy \<Longrightarrow>
                    on_disk_state_order copy < on_disk_state_order persisted
                    \<or> ahead_any initial_configuration messages persisted copy"
  assumes holds: "recorded_holds store recorded persisted"
  assumes stale: "\<And>path copy. store path = Some copy \<Longrightarrow> stale_copy_ok messages copy"
  assumes glb_persisted: "glb_of_paths store recorded persisted"
  shows "stale_tie messages persisted (derived_disk store recorded)"
  by (rule glb_stale_tie[OF boot legit holds stale glb_persisted derived_disk_glb[OF glb_persisted]])

text \<open>
  \<^bold>\<open>A stale copy that a write leaves is a claim.\<close> A disk that is ahead of \<open>persisted\<close> and stale is either \<open>persisted\<close> itself (with another term) or a
  stale write, whose position and value are claimed by construction; the other ways of being ahead need a disk that is not stale, or give one.
  So it claims a pair of position and value if \<open>persisted\<close> does, when it is stale. This is what keeps \<open>stale_copies_ok\<close> when a node writes
  the disk that it persists to a path.
\<close>

lemma ahead_any_stale_claim:
  assumes boot: "initial_configuration \<noteq> stale_config"
  assumes ahead: "ahead_any initial_configuration messages persisted copy"
  assumes stale: "disk_accepted_configuration copy = stale_config"
  assumes persisted: "disk_accepted_configuration persisted = stale_config \<Longrightarrow>
                        claim_pair messages (disk_position persisted) (disk_value persisted)"
  shows "claim_pair messages (disk_position copy) (disk_value copy)"
proof -
  from ahead obtain base later where hb: "ahead_base initial_configuration messages persisted base"
    and copy_eq: "copy = base\<lparr>disk_term := later\<rparr>" unfolding ahead_any_def by blast
  from hb show ?thesis
  proof (cases rule: ahead_base_cases)
    case same
    then have "disk_accepted_configuration persisted = stale_config" using stale copy_eq by simp
    then show ?thesis using persisted same copy_eq by simp
  next
    case (publish sender destination request payload)
    then show ?thesis using stale copy_eq by simp
  next
    case (commit leader destination commit_position)
    then show ?thesis using stale copy_eq by simp
  next
    case bootstrap
    then show ?thesis using stale copy_eq boot by simp
  next
    case (stale_write other_position other_value)
    then show ?thesis using copy_eq by simp
  qed
qed

end
