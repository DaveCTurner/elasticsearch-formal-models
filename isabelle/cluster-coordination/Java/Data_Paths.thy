theory Data_Paths
  imports Node_State
begin

section \<open>What the data paths of a node hold, and what a restart reads\<close>


text \<open>
  \<^bold>\<open>What a restart reads from the data paths.\<close> \<open>load_best_on_disk_state store paths read_state\<close> says that a restart that is
  given the paths \<open>paths\<close> reads \<open>read_state\<close>. If no path holds anything it reads an empty on-disk state, as a node that starts for the first
  time does. Otherwise it keeps a copy that is greatest in \<open>on_disk_state_order\<close>, and catches its current term up to the
  greatest current term that any of the paths holds. Several copies can be greatest, because the order does not tell
  them apart, and the relation allows each of them: which one the implementation keeps depends on the order of
  the paths. A restart that reads \<open>read_state\<close> carries it in the action (\<open>Java_GatewayMetaState_start\<close>), and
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
  "load_best_on_disk_state store paths read_state \<longleftrightarrow>
    (path_copies store paths = {} \<and> read_state = no_on_disk_state)
    \<or> (\<exists>best\<in>path_copies store paths.
         (\<forall>other\<in>path_copies store paths. on_disk_state_order other \<le> on_disk_state_order best)
         \<and> (\<forall>other\<in>path_copies store paths. on_disk_term other \<le> on_disk_term read_state)
         \<and> (\<exists>other\<in>path_copies store paths. on_disk_term other = on_disk_term read_state)
         \<and> read_state = best\<lparr>on_disk_term := on_disk_term read_state\<rparr>)"

text \<open>
  \<^bold>\<open>What the paths of a node can hold.\<close> The operator can remove paths, which keep what they held, and add paths,
  which may hold nothing, or an older copy that the node left behind. A restart is possible at any time, whatever the node
  was doing: it drops the write that the node was making, if any, and reads what is on the paths that it is given. The
  node's own writes leave copies on its paths that are ahead of the persisted state: a write that fails
  leaves some paths and some not, and a restart that follows may read them. Every copy on a path is either
  strictly earlier than the persisted state in the order of copies, or ahead of it in one of the ways below, with any
  term, because a path that was left out while the node joined a later term keeps the term that it had (\<open>ahead_any\<close>).
  That every path of every reachable state is like this is proved (\<open>copies_ok\<close>), so the only contract of a restart is
  that it is given one of the paths that the node recorded (\<open>restart_paths_ok\<close>, \<open>recorded_ok\<close>).

  \<open>ahead_ok\<close> says that a copy is a base on-disk state, with a term that is not behind the term of \<open>persisted_state\<close> (the restart catches the
  term up). A base persisted state is one of the following (\<open>ahead_base\<close>).

  \<^item> \<open>persisted_state\<close> itself, which with a later term is what a vote leaves behind.
  \<^item> The persisted state that accepting a publish request makes, for a request that was sent, from a position after the position
    of \<open>persisted_state\<close>, in the term of \<open>persisted_state\<close> or an earlier one. A publication of an earlier term is one that the node
    accepted, without responding to it, before it joined the term that it is in now.
  \<^item> The persisted state that applying a commit makes, for a commit that was sent for the accepted position of \<open>persisted_state\<close>: the
    committed configuration becomes the accepted one.
  \<^item> The persisted state that bootstrapping makes, for a node that has no state yet: the initial value and configurations.
  \<^item> The stale persisted state that a write of a node that is not master-eligible makes: a position that is not behind the position
    of \<open>persisted_state\<close>, in a term that \<open>persisted_state\<close> has joined, with a value that a worker could claim at that position
    (\<open>claim_pair\<close>), and the stale marker as both configurations. A worker of a data node writes such a persisted state when it
    writes the state that it claimed, and a coordinating-only node when it replaces its persisted state with the empty state. The
    value of a persisted state with stale configurations is of no consequence: the node can never win an election from it.

  A copy that a restart reads is simulated by the abstract node catching up with it (\<open>Disk\<close>), as it does with the persisted state of a
  node that is not master-eligible. The caller may not remove every recorded path, which could lose what the node
  persisted.
\<close>

text \<open>
  A value that a node can hold at a position: the initial value at the zero position (the position of term zero, whose version is
  always zero), or the value of a publish
  request that was sent for the position (\<open>published_pair\<close>). A persistence worker claims a value that is
  published, or the initial one at a position that was published (\<open>claim_pair\<close>), because it writes the stale
  configuration with it.
\<close>

definition published_pair :: "message set \<Rightarrow> position \<Rightarrow> cluster_state \<Rightarrow> bool" where
  "published_pair messages position value \<longleftrightarrow>
    (position = position_zero \<and> value = initial_value)
    \<or> (\<exists>destination sender request. Publish_Msg sender destination request value \<in> messages
                                    \<and> publication_position request = position)"

text \<open>
  A position that a node can hold: the zero position (at term zero the position is always the zero position), or the position of a publish request that was sent.
\<close>

definition published_position :: "message set \<Rightarrow> position \<Rightarrow> bool" where
  "published_position messages position \<longleftrightarrow>
    position = position_zero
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
  "ahead_base initial_configuration messages persisted_state base \<longleftrightarrow>
    base = persisted_state
    \<or> (\<exists>sender destination request payload.
         Publish_Msg sender destination request payload \<in> messages
         \<and> position_term (publication_position request) \<le> on_disk_term persisted_state
         \<and> on_disk_position persisted_state < publication_position request
         \<and> base = \<lparr>
           on_disk_term                    = on_disk_term persisted_state,
           on_disk_position                = publication_position request,
           on_disk_value                   = payload,
           on_disk_accepted_configuration  = publication_config request,
           on_disk_committed_configuration = publication_previous_config request
         \<rparr>
         \<and> 0 < position_term (publication_position request)
         \<and> publication_config request \<noteq> stale_config)
    \<or> (\<exists>leader destination commit_position.
         Commit_Msg leader destination commit_position \<in> messages
         \<and> commit_position = on_disk_position persisted_state
         \<and> position_term commit_position \<le> on_disk_term persisted_state
         \<and> on_disk_accepted_configuration persisted_state \<noteq> {}
         \<and> on_disk_accepted_configuration persisted_state \<noteq> stale_config
         \<and> base = persisted_state\<lparr>on_disk_committed_configuration := on_disk_accepted_configuration persisted_state\<rparr>)
    \<or> (on_disk_accepted_configuration persisted_state = {}
       \<and> on_disk_position persisted_state = position_zero
       \<and> base = persisted_state\<lparr>
         on_disk_value                   := initial_value,
         on_disk_accepted_configuration  := initial_configuration,
         on_disk_committed_configuration := initial_configuration
       \<rparr>)
    \<or> (\<exists>other_position other_value.
         position_term other_position \<le> on_disk_term persisted_state
         \<and> on_disk_position persisted_state \<le> other_position
         \<and> claim_pair messages other_position other_value
         \<and> base = persisted_state\<lparr>
           on_disk_position                := other_position,
           on_disk_value                   := other_value,
           on_disk_accepted_configuration  := stale_config,
           on_disk_committed_configuration := stale_config
         \<rparr>)"

definition ahead_any ::
  "config \<Rightarrow> message set \<Rightarrow> on_disk_state \<Rightarrow> on_disk_state \<Rightarrow> bool" where
  "ahead_any initial_configuration messages persisted_state copy \<longleftrightarrow>
    (\<exists>base later.
       ahead_base initial_configuration messages persisted_state base
       \<and> copy = base\<lparr>on_disk_term := later\<rparr>)"

definition ahead_ok ::
  "config \<Rightarrow> message set \<Rightarrow> on_disk_state \<Rightarrow> on_disk_state \<Rightarrow> bool" where
  "ahead_ok initial_configuration messages persisted_state copy \<longleftrightarrow>
    (\<exists>base later.
       ahead_base initial_configuration messages persisted_state base
       \<and> on_disk_term persisted_state \<le> later
       \<and> copy = base\<lparr>on_disk_term := later\<rparr>)"

text \<open>
  \<^bold>\<open>Copies that are ahead of an on-disk state are not below it.\<close> The order of copies of \<open>ahead_base\<close> persisted states:
  a persisted state that is ahead of \<open>persisted_state\<close> in any of the ways of \<open>ahead_base\<close> ranks at least as high as \<open>persisted_state\<close>
  (\<open>ahead_base_rank_le\<close>), and the term is not in the order (\<open>on_disk_state_order_term\<close>), so a copy that is
  \<open>ahead_any\<close> of \<open>persisted_state\<close> is not below it (\<open>ahead_any_rank_le\<close>).
\<close>

lemma on_disk_state_order_term[simp]: "on_disk_state_order (on_disk_state\<lparr>on_disk_term := new_term\<rparr>) = on_disk_state_order on_disk_state"
  by (simp add: on_disk_state_order_def)

lemma on_disk_state_order_less:
  assumes "on_disk_position first < on_disk_position second"
  shows "on_disk_state_order first < on_disk_state_order second"
  using assms unfolding on_disk_state_order_def by simp

lemma on_disk_state_order_le_stale:
  assumes "on_disk_position first \<le> on_disk_position second"
    "on_disk_accepted_configuration second = stale_config" "on_disk_committed_configuration second = stale_config"
  shows "on_disk_state_order first \<le> on_disk_state_order second"
proof (cases "on_disk_position first < on_disk_position second")
  case True
  then show ?thesis by (intro less_imp_le on_disk_state_order_less)
next
  case False
  with assms(1) have "on_disk_position first = on_disk_position second" by simp
  then show ?thesis using assms(2,3) unfolding on_disk_state_order_def by (auto simp: less_eq_prod_def less_le)
qed

lemma ahead_base_cases:
  assumes "ahead_base initial_configuration messages persisted_state base"
  obtains
    (same) "base = persisted_state"
  | (publish) sender destination request payload where
      "Publish_Msg sender destination request payload \<in> messages"
      "position_term (publication_position request) \<le> on_disk_term persisted_state"
      "on_disk_position persisted_state < publication_position request"
      "base = \<lparr>
        on_disk_term                    = on_disk_term persisted_state,
        on_disk_position                = publication_position request,
        on_disk_value                   = payload,
        on_disk_accepted_configuration  = publication_config request,
        on_disk_committed_configuration = publication_previous_config request
      \<rparr>"
      "0 < position_term (publication_position request)"
      "publication_config request \<noteq> stale_config"
  | (commit) leader destination commit_position where
      "Commit_Msg leader destination commit_position \<in> messages"
      "commit_position = on_disk_position persisted_state"
      "position_term commit_position \<le> on_disk_term persisted_state"
      "on_disk_accepted_configuration persisted_state \<noteq> {}"
      "on_disk_accepted_configuration persisted_state \<noteq> stale_config"
      "base = persisted_state\<lparr>on_disk_committed_configuration := on_disk_accepted_configuration persisted_state\<rparr>"
  | (bootstrap) "on_disk_accepted_configuration persisted_state = {}" "on_disk_position persisted_state = position_zero"
      "base = persisted_state\<lparr>
        on_disk_value                   := initial_value,
        on_disk_accepted_configuration  := initial_configuration,
        on_disk_committed_configuration := initial_configuration
      \<rparr>"
  | (stale_write) other_position other_value where
      "position_term other_position \<le> on_disk_term persisted_state"
      "on_disk_position persisted_state \<le> other_position"
      "claim_pair messages other_position other_value"
      "base = persisted_state\<lparr>
        on_disk_position                := other_position,
        on_disk_value                   := other_value,
        on_disk_accepted_configuration  := stale_config,
        on_disk_committed_configuration := stale_config
      \<rparr>"
  using assms unfolding ahead_base_def by (elim disjE exE conjE) (blast intro: that)


lemma ahead_base_rank_le:
  assumes "ahead_base initial_configuration messages persisted_state base"
  shows "on_disk_state_order persisted_state \<le> on_disk_state_order base"
  using assms
proof (cases rule: ahead_base_cases)
  case same
  then show ?thesis by simp
next
  case (publish sender destination request payload)
  then show ?thesis
    by (intro less_imp_le on_disk_state_order_less) (use publish(3) in simp)
next
  case (commit leader destination commit_position)
  show ?thesis
  proof (cases "on_disk_committed_configuration persisted_state = on_disk_accepted_configuration persisted_state")
    case True
    then have "base = persisted_state" using commit(6) by simp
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
  assumes "ahead_any initial_configuration messages persisted_state copy"
  shows "on_disk_state_order persisted_state \<le> on_disk_state_order copy"
proof -
  from assms obtain base later where "ahead_base initial_configuration messages persisted_state base"
    and "copy = base\<lparr>on_disk_term := later\<rparr>"
    unfolding ahead_any_def by blast
  then show ?thesis using ahead_base_rank_le by simp
qed

text \<open>
  A step that only the node can take, which does not leave anything on the paths that a restart could read: the stale write
  of the worker of a data node, and the replacement of the persisted state of a coordinating-only node. The new persisted state has stale
  configurations and a position and a term that are not behind those of the old one. \<open>persisted_state_step\<close> is a step that the
  persisted state of a node can take.
\<close>

definition stale_step :: "on_disk_state \<Rightarrow> on_disk_state \<Rightarrow> bool" where
  "stale_step persisted_state next_persisted_state \<longleftrightarrow>
    on_disk_accepted_configuration next_persisted_state = stale_config
    \<and> on_disk_committed_configuration next_persisted_state = stale_config
    \<and> on_disk_position persisted_state \<le> on_disk_position next_persisted_state
    \<and> on_disk_term persisted_state \<le> on_disk_term next_persisted_state
    \<and> position_term (on_disk_position next_persisted_state) \<le> on_disk_term next_persisted_state"

definition persisted_state_step ::
  "config \<Rightarrow> message set \<Rightarrow> on_disk_state \<Rightarrow> on_disk_state \<Rightarrow> bool" where
  "persisted_state_step initial_configuration messages persisted_state next_persisted_state \<longleftrightarrow>
    ahead_ok initial_configuration messages persisted_state next_persisted_state
    \<or> stale_step persisted_state next_persisted_state"

text \<open>
  \<^bold>\<open>What every path of a node can hold.\<close> A persisted state with the stale marker as its accepted configuration has it as its
  committed one (\<open>on_disk_state_wf\<close>), and the term of its position is not later than its term: no write makes a persisted state that does not. \<open>copies_ok initial_configuration state\<close> says that
  every started node has such an on-disk state, and that a coordinating-only node that has not replaced its on-disk state
  remembers a position that was published, and that every copy that a path holds, whether the path is active or was left
  out of a restart, is strictly earlier than the persisted state of the node (the on-disk state that it last wrote to every active path, or
  that it read at a start that writes nothing) in the order of copies, or is ahead of
  it in a way that a write of the node could have left (\<open>ahead_any\<close>). It holds in every reachable state
  (\<open>java_invariants\<close> in \<open>Refinement\<close>), so the contract of a restart does not have to ask for it.
\<close>

definition on_disk_state_wf :: "on_disk_state \<Rightarrow> bool" where
  "on_disk_state_wf on_disk_state \<longleftrightarrow>
    (on_disk_accepted_configuration on_disk_state = stale_config \<longrightarrow> on_disk_committed_configuration on_disk_state = stale_config)
    \<and> position_term (on_disk_position on_disk_state) \<le> on_disk_term on_disk_state"

definition copies_ok :: "config \<Rightarrow> java_state \<Rightarrow> bool" where
  "copies_ok initial_configuration state \<longleftrightarrow>
    (\<forall>node. java_started state node \<longrightarrow>
       on_disk_state_wf (java_persisted_state state node)
       \<and> (\<forall>startup_term startup_position.
             startup_persisted (java_memory state node) = Some (startup_term, startup_position) \<longrightarrow>
             published_position (java_messages state) startup_position))
    \<and> (\<forall>node path copy. java_copies state node path = Some copy \<longrightarrow>
         on_disk_state_order copy < on_disk_state_order (java_persisted_state state node)
         \<or> ahead_any
               initial_configuration
               (java_messages state)
               (java_persisted_state state node)
               copy)"

text \<open>
  \<^bold>\<open>The recorded paths, and the contract of a restart.\<close> The paths that held the on-disk state of the node when its last write completed
  are its \<^emph>\<open>recorded\<close> paths (\<open>paths_recorded\<close>). A node writes its paths one at a time, so when a write fails some of its
  paths are ahead of the persisted state and the rest are not; but every path that it wrote
  successfully holds a copy that is not below the persisted state. The contract of a restart is therefore that the
  paths that it is given include one of the recorded paths (\<open>restart_paths_ok\<close>), which is weaker than asking for a path that
  holds the persisted state exactly: another path may hold a later copy, and the restart reads that. A node that has
  recorded nothing, because it has never written any path, may be given any paths: what it persisted is the empty on-disk state,
  which every copy is at least as good as (\<open>recorded_ok\<close>).

  \<open>recorded_holds store recorded persisted_state\<close> says what every recorded path holds: a copy that is not below \<open>persisted_state\<close> in the order
  of copies and whose term is not below its term, or nothing, if \<open>persisted_state\<close> is the empty persisted state; and if no path is recorded, \<open>persisted_state\<close>
  is the empty persisted state. \<open>recorded_ok\<close> says that it holds of every node that has started, that every copy of its paths
  is at least as good as the empty on-disk state (no write leaves one that is not), and that it has an active path (a node has at
  least one data path). It holds in every reachable state: this is proved with \<open>copies_ok\<close> in \<open>Copies\<close>.
\<close>

definition recorded_holds :: "path_store \<Rightarrow> data_path set \<Rightarrow> on_disk_state \<Rightarrow> bool" where
  "recorded_holds store recorded persisted_state \<longleftrightarrow>
    (recorded = {} \<longrightarrow> persisted_state = no_on_disk_state)
    \<and> (\<forall>path\<in>recorded.
         (\<exists>copy. store path = Some copy
                 \<and> \<not> on_disk_state_order copy < on_disk_state_order persisted_state
                 \<and> on_disk_term persisted_state \<le> on_disk_term copy)
         \<or> (store path = None \<and> persisted_state = no_on_disk_state))"

definition recorded_ok :: "java_state \<Rightarrow> bool" where
  "recorded_ok state \<longleftrightarrow>
    (\<forall>node. java_started state node \<longrightarrow>
       java_active state node \<noteq> {}
       \<and> recorded_holds
             (java_copies state node)
             (java_recorded state node)
             (java_persisted_state state node)
       \<and> \<not> on_disk_state_order (java_persisted_state state node) < on_disk_state_order no_on_disk_state
       \<and> (\<forall>path copy. java_copies state node path = Some copy \<longrightarrow>
            \<not> on_disk_state_order copy < on_disk_state_order no_on_disk_state))"

text \<open>
  The contract of a restart, which is what the operator chooses: the paths that it is given include one of the recorded
  paths of the node, so a restart does not lose what the node persisted, or the node has recorded nothing.
\<close>

definition restart_paths_ok :: "data_path set \<Rightarrow> data_path set \<Rightarrow> bool" where
  "restart_paths_ok recorded paths \<longleftrightarrow> recorded = {} \<or> recorded \<inter> paths \<noteq> {}"

lemma ahead_ok_persisted_state: "ahead_ok
                                     initial_configuration
                                     messages
                                     persisted_state
                                     persisted_state"
proof -
  have "ahead_base initial_configuration messages persisted_state persisted_state" unfolding ahead_base_def by simp
  moreover have "persisted_state = persisted_state\<lparr>on_disk_term := on_disk_term persisted_state\<rparr>" by simp
  ultimately show ?thesis unfolding ahead_ok_def by blast
qed

text \<open>
  A restart that is given paths that meet the recorded paths reads an on-disk state that is ahead of the persisted one
  (\<open>ahead_ok\<close>), whatever the other paths hold, as long as every copy is legitimate and none is below the empty on-disk state. The
  best copy that it reads is at least as good as the copy on the recorded path, which is not below the persisted
  on-disk state, so it is not strictly below it, so it is ahead of it; and the restart raises its term to the greatest that a path
  holds, which is not below that of the persisted state.
\<close>

lemma restart_paths_ok_read:
  assumes ok: "restart_paths_ok recorded paths"
  assumes holds: "recorded_holds store recorded persisted_state"
  assumes above: "\<forall>path copy. store path = Some copy \<longrightarrow>
                    \<not> on_disk_state_order copy < on_disk_state_order no_on_disk_state"
  assumes copies: "\<forall>path copy. store path = Some copy \<longrightarrow>
                    on_disk_state_order copy < on_disk_state_order persisted_state
                    \<or> ahead_any initial_configuration messages persisted_state copy"
  assumes read: "load_best_on_disk_state store paths read_state"
  shows "ahead_ok initial_configuration messages persisted_state read_state"
proof -
  have home: "(\<exists>path\<in>paths. \<exists>copy. store path = Some copy
                                   \<and> \<not> on_disk_state_order copy < on_disk_state_order persisted_state
                                   \<and> on_disk_term persisted_state \<le> on_disk_term copy)
              \<or> persisted_state = no_on_disk_state"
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
    with read have persisted_state_empty: "read_state = no_on_disk_state" unfolding load_best_on_disk_state_def by simp
    have "persisted_state = no_on_disk_state"
      using home True unfolding path_copies_def by blast
    then show ?thesis using persisted_state_empty by (simp add: ahead_ok_persisted_state)
  next
    case nonempty: False
    with read obtain best where best_in: "best \<in> path_copies store paths"
      and best_max: "\<And>other. other \<in> path_copies store paths \<Longrightarrow> on_disk_state_order other \<le> on_disk_state_order best"
      and term_ge: "\<And>other. other \<in> path_copies store paths \<Longrightarrow> on_disk_term other \<le> on_disk_term read_state"
      and persisted_state_eq: "read_state = best\<lparr>on_disk_term := on_disk_term read_state\<rparr>"
      unfolding load_best_on_disk_state_def by auto
    from best_in obtain best_path where best_path: "best_path \<in> paths" "store best_path = Some best"
      unfolding path_copies_def by blast
    have not_below: "\<not> on_disk_state_order best < on_disk_state_order persisted_state"
      using home
    proof
      assume "\<exists>path\<in>paths. \<exists>copy. store path = Some copy
                                  \<and> \<not> on_disk_state_order copy < on_disk_state_order persisted_state
                                  \<and> on_disk_term persisted_state \<le> on_disk_term copy"
      then obtain path copy where copy: "path \<in> paths" "store path = Some copy"
        "\<not> on_disk_state_order copy < on_disk_state_order persisted_state" by blast
      then have "copy \<in> path_copies store paths" unfolding path_copies_def by blast
      from best_max[OF this] copy(3) show ?thesis by simp
    next
      assume "persisted_state = no_on_disk_state"
      then show ?thesis using above best_path(2) by blast
    qed
    from copies best_path(2) not_below have "ahead_any
                                                 initial_configuration
                                                 messages
                                                 persisted_state
                                                 best" by blast
    then obtain base later where base: "ahead_base
                                            initial_configuration
                                            messages
                                            persisted_state
                                            base"
      and best_eq: "best = base\<lparr>on_disk_term := later\<rparr>"
      unfolding ahead_any_def by blast
    have persisted_state_term: "on_disk_term persisted_state \<le> on_disk_term read_state"
      using home
    proof
      assume "\<exists>path\<in>paths. \<exists>copy. store path = Some copy
                                  \<and> \<not> on_disk_state_order copy < on_disk_state_order persisted_state
                                  \<and> on_disk_term persisted_state \<le> on_disk_term copy"
      then obtain path copy where copy: "path \<in> paths" "store path = Some copy" "on_disk_term persisted_state \<le> on_disk_term copy"
        by blast
      then have "copy \<in> path_copies store paths" unfolding path_copies_def by blast
      from term_ge[OF this] copy(3) show ?thesis by simp
    next
      assume "persisted_state = no_on_disk_state"
      then show ?thesis by (simp add: no_on_disk_state_def)
    qed
    moreover have "read_state = base\<lparr>on_disk_term := on_disk_term read_state\<rparr>" using persisted_state_eq best_eq by simp
    ultimately show ?thesis using base unfolding ahead_ok_def by blast
  qed
qed

text \<open>
  \<^bold>\<open>The contract of a start.\<close> \<open>restart_contract state node paths read_state\<close> is what the operator and the read promise when \<open>node\<close> is
  started with the paths \<open>paths\<close>, having read \<open>read_state\<close>: \<open>read_state\<close> is what \<open>loadBestOnDiskState\<close> reads from the paths
  (\<open>load_best_on_disk_state\<close>), the paths are not empty (\<open>paths \<noteq> {}\<close>: a node has at least one data path, so a start is never
  given none), and they meet the recorded
  paths of the node (\<open>restart_paths_ok\<close>), so the start does not lose what the node persisted. It is a condition on the state in
  which the start begins, because the writes of the start can overwrite the recorded paths. What the rest of the model needs
  of a start in every state that the start passes through is \<open>start_target\<close>: the on-disk state that was read is one that a write of
  the node could have left behind (\<open>ahead_ok\<close>), or the empty on-disk state for a node that has nothing on any path. The node does
  not persist anything until the start returns, so \<open>start_target\<close> keeps holding while the start writes the paths.
\<close>

definition restart_contract :: "java_state \<Rightarrow> node \<Rightarrow> data_path set \<Rightarrow> on_disk_state \<Rightarrow> bool" where
  "restart_contract state node paths read_state \<longleftrightarrow>
    load_best_on_disk_state (java_copies state node) paths read_state
    \<and> paths \<noteq> {}
    \<and> restart_paths_ok (java_recorded state node) paths"

definition start_target :: "config \<Rightarrow> java_state \<Rightarrow> node \<Rightarrow> on_disk_state \<Rightarrow> bool" where
  "start_target initial_configuration state node read_state \<longleftrightarrow>
    (java_started state node \<longrightarrow> ahead_ok
                                   initial_configuration
                                   (java_messages state)
                                   (java_persisted_state state node)
                                   read_state)
    \<and> (\<not> java_started state node \<longrightarrow> read_state = no_on_disk_state)"

text \<open>
  \<open>guarantee_ahead_ok initial_configuration state\<close>: for every node that has started, the guarantee state of its recorded paths (\<open>node_guarantee_state\<close>) is \<open>ahead_ok\<close> of its persisted state, and a restart that
  meets the contract of a restart (\<open>restart_contract\<close>) reads a state that is \<open>ahead_ok\<close> of it. It is what the first step of a start needs to raise the stored persisted state of the node that it makes
  starting up to the guarantee, and what a start of a coordinating-only node needs for the state that it stores (\<open>java_with_guarantee\<close>); it holds in every reachable state (\<open>guarantee_ahead_holds\<close> in \<open>Copies\<close>,
  exported as \<open>java_guarantee_ahead\<close>).
\<close>

definition guarantee_ahead_ok :: "config \<Rightarrow> java_state \<Rightarrow> bool" where
  "guarantee_ahead_ok initial_configuration state \<longleftrightarrow>
    (\<forall>node. java_started state node \<longrightarrow>
       ahead_ok
           initial_configuration
           (java_messages state)
           (java_persisted_state state node)
           (node_guarantee_state state node)
       \<and> (\<forall>paths read_state. restart_contract state node paths read_state \<longrightarrow>
            ahead_ok
                initial_configuration
                (java_messages state)
                (node_guarantee_state state node)
                read_state))"

lemma ahead_ok_rank_term:
  assumes "ahead_ok initial_configuration messages persisted_state copy"
  shows "on_disk_state_order persisted_state \<le> on_disk_state_order copy" "on_disk_term persisted_state \<le> on_disk_term copy"
proof -
  from assms obtain base later where hb: "ahead_base
                                              initial_configuration
                                              messages
                                              persisted_state
                                              base"
    and le: "on_disk_term persisted_state \<le> later" and copy_eq: "copy = base\<lparr>on_disk_term := later\<rparr>"
    unfolding ahead_ok_def by blast
  show "on_disk_state_order persisted_state \<le> on_disk_state_order copy"
    using ahead_base_rank_le[OF hb] copy_eq by simp
  show "on_disk_term persisted_state \<le> on_disk_term copy" using le copy_eq by simp
qed

lemma unstarted_persisted_state_eq: "unstarted_persisted_state = no_on_disk_state"
  by (simp add: unstarted_persisted_state_def no_on_disk_state_def)

text \<open>
  A step that leaves the active paths, the recorded paths, the copies and the on-disk state of every node that it leaves started as they
  were keeps \<open>recorded_ok\<close>.
\<close>

lemma recorded_ok_same:
  assumes ok: "recorded_ok state"
  assumes started: "\<And>node. java_started next_state node \<Longrightarrow> java_started state node"
  assumes same: "\<And>node. java_started next_state node \<Longrightarrow>
                    java_active next_state node = java_active state node
                    \<and> java_copies next_state node = java_copies state node
                    \<and> java_recorded next_state node = java_recorded state node
                    \<and> java_persisted_state next_state node = java_persisted_state state node"
  shows "recorded_ok next_state"
  unfolding recorded_ok_def
proof (intro allI impI)
  fix node
  assume next_started: "java_started next_state node"
  from same[OF next_started] have eqs: "java_active next_state node = java_active state node"
    "java_copies next_state node = java_copies state node"
    "java_recorded next_state node = java_recorded state node"
    "java_persisted_state next_state node = java_persisted_state state node" by simp_all
  from ok started[OF next_started] show
    "java_active next_state node \<noteq> {}
     \<and> recorded_holds
           (java_copies next_state node)
           (java_recorded next_state node)
           (java_persisted_state next_state node)
     \<and> \<not> on_disk_state_order (java_persisted_state next_state node) < on_disk_state_order no_on_disk_state
     \<and> (\<forall>path copy. java_copies next_state node path = Some copy \<longrightarrow>
          \<not> on_disk_state_order copy < on_disk_state_order no_on_disk_state)"
    unfolding eqs recorded_ok_def by blast
qed

lemma restart_contract_paths: "restart_contract state node paths read_state \<Longrightarrow> paths \<noteq> {}"
  unfolding restart_contract_def by blast

lemma start_target_of_restart_contract:
  assumes ok: "restart_contract state node paths read_state"
  assumes copies: "copies_ok initial_configuration state"
  assumes recorded: "recorded_ok state"
  shows "start_target initial_configuration state node read_state"
  unfolding start_target_def
proof (intro conjI impI)
  assume started: "java_started state node"
  from ok have read: "load_best_on_disk_state (java_copies state node) paths read_state"
    and paths_ok: "restart_paths_ok (java_recorded state node) paths"
    unfolding restart_contract_def by blast+
  have all_legit: "\<forall>path copy. java_copies state node path = Some copy \<longrightarrow>
          on_disk_state_order copy < on_disk_state_order (java_persisted_state state node)
          \<or> ahead_any
                initial_configuration
                (java_messages state)
                (java_persisted_state state node)
                copy"
    using copies unfolding copies_ok_def by blast
  from recorded started have holds: "recorded_holds
                                         (java_copies state node)
                                         (java_recorded state node)
                                         (java_persisted_state state node)"
    and above: "\<forall>path copy. java_copies state node path = Some copy \<longrightarrow>
                  \<not> on_disk_state_order copy < on_disk_state_order no_on_disk_state"
    unfolding recorded_ok_def by blast+
  show "ahead_ok
            initial_configuration
            (java_messages state)
            (java_persisted_state state node)
            read_state"
    by (rule restart_paths_ok_read[OF paths_ok holds above all_legit read])
next
  assume unstarted: "\<not> java_started state node"
  then have never: "java_copies state node = (\<lambda>_. None)"
    by (cases "java_node state node") (simp_all add: java_copies_def java_started_def)
  from ok have read: "load_best_on_disk_state (java_copies state node) paths read_state"
    unfolding restart_contract_def by blast
  then show "read_state = no_on_disk_state"
    using never unfolding load_best_on_disk_state_def path_copies_def by simp
qed

lemma load_best_on_disk_state_exists:
  assumes finite_copies: "finite (path_copies store paths)"
  shows "\<exists>read_state. load_best_on_disk_state store paths read_state"
proof (cases "path_copies store paths = {}")
  case True
  then show ?thesis unfolding load_best_on_disk_state_def by auto
next
  case nonempty: False
  obtain best where best_in: "best \<in> path_copies store paths"
    and best_max: "\<And>other. other \<in> path_copies store paths \<Longrightarrow> on_disk_state_order other \<le> on_disk_state_order best"
    using position_maximum[OF finite_copies nonempty, of on_disk_state_order] by blast
  let ?terms = "on_disk_term ` path_copies store paths"
  have finite_terms: "finite ?terms" using finite_copies by (rule finite_imageI)
  have terms_nonempty: "?terms \<noteq> {}" using nonempty by simp
  let ?top = "Max ?terms"
  have top_in: "?top \<in> ?terms" using Max_in[OF finite_terms terms_nonempty] .
  have top_ge: "\<And>other. other \<in> path_copies store paths \<Longrightarrow> on_disk_term other \<le> ?top"
    using Max_ge[OF finite_terms] by blast
  show ?thesis unfolding load_best_on_disk_state_def
    by (rule exI[of _ "best\<lparr>on_disk_term := ?top\<rparr>"], rule disjI2, rule bexI[OF _ best_in])
       (use top_in top_ge best_max in auto)
qed

text \<open>
  A node starts with nothing on its paths, and every call writes at most one on-disk state to some of them. So the paths of a
  node hold finitely many different copies in every reachable state, however many paths the operator gives it. This
  is what lets a restart read any paths that it is given (\<open>load_best_on_disk_state_exists\<close>): the copies that the
  paths hold are among those of the node. \<open>copies_finite\<close> is preserved by every call, whether or not it respects the
  caller contract (\<open>copies_finite_call\<close> in \<open>Copies\<close>), because every change to the paths of a node is one of the steps below.
\<close>

definition copies_finite :: "java_state \<Rightarrow> bool" where
  "copies_finite state \<longleftrightarrow> (\<forall>node. finite (ran (java_copies state node)))"

lemma ran_update_some: "ran (store(path := Some on_disk_state)) \<subseteq> insert on_disk_state (ran store)"
  unfolding ran_def by auto

lemma finite_ran_update_some:
  "finite (ran store) \<Longrightarrow> finite (ran (store(path := Some on_disk_state)))"
  by (rule finite_subset[OF ran_update_some]) simp

lemma copies_finite_set:
  assumes "copies_finite state"
  shows "copies_finite (java_set state node persisted_state memory)"
  unfolding copies_finite_def
proof
  fix other
  show "finite (ran (java_copies (java_set state node persisted_state memory) other))"
    using assms unfolding copies_finite_def by (cases "other = node") simp_all
qed

lemma copies_finite_start:
  assumes "copies_finite state"
  shows "copies_finite (java_start state node persisted_state memory paths recorded)"
  unfolding copies_finite_def
proof
  fix other
  show "finite (ran (java_copies (java_start state node persisted_state memory paths recorded) other))"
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
  shows "\<exists>read_state. load_best_on_disk_state (java_copies state node) paths read_state"
proof (rule load_best_on_disk_state_exists)
  have "path_copies (java_copies state node) paths \<subseteq> ran (java_copies state node)"
    unfolding path_copies_def ran_def by auto
  moreover have "finite (ran (java_copies state node))" using assms unfolding copies_finite_def by blast
  ultimately show "finite (path_copies (java_copies state node) paths)" by (rule finite_subset)
qed

section \<open>The greatest lower bound of the copies on a set of paths\<close>

text \<open>
  \<^bold>\<open>Proof devices, with no Java counterpart.\<close> The definitions in this section say what the paths of a node
  guarantee to a restart. They are used by the invariants that justify deriving the persisted state from the copies.

  \<^bold>\<open>The lower bound.\<close> \<open>path_on_disk_state store path\<close> is what a path holds, where a path that holds no copy counts as the empty on-disk state
  (\<open>no_on_disk_state\<close>, which a restart reads from paths that hold nothing). \<open>on_disk_state_below low on_disk_state\<close> says that \<open>low\<close> is below
  \<open>on_disk_state\<close> in the order of copies (\<open>on_disk_state_order\<close>) and in the term. The two keys are those that a restart keeps (the best
  copy by rank, with the greatest term that any path holds), and the keys of \<open>restart_paths_ok_read\<close>.
  \<open>glb_of_paths store paths on_disk_state\<close> says that \<open>on_disk_state\<close> is a greatest lower bound of the copies on \<open>paths\<close>, a non-empty set:
  it is below every copy, and it \<^emph>\<open>is\<close> the copy (all of it) of some path. So the relation is not a bare minimum of
  two keys: some one path holds a copy that has the least rank and the least term at once.
\<close>

definition on_disk_state_below :: "on_disk_state \<Rightarrow> on_disk_state \<Rightarrow> bool" where
  "on_disk_state_below low on_disk_state \<longleftrightarrow> on_disk_state_order low \<le> on_disk_state_order on_disk_state
                                           \<and> on_disk_term low \<le> on_disk_term on_disk_state"

definition glb_of_paths :: "path_store \<Rightarrow> data_path set \<Rightarrow> on_disk_state \<Rightarrow> bool" where
  "glb_of_paths store paths on_disk_state \<longleftrightarrow>
    paths \<noteq> {}
    \<and> (\<forall>path\<in>paths. on_disk_state_below on_disk_state (path_on_disk_state store path))
    \<and> (\<exists>path\<in>paths. path_on_disk_state store path = on_disk_state)"

lemma on_disk_state_below_refl[simp]: "on_disk_state_below on_disk_state on_disk_state"
  by (simp add: on_disk_state_below_def)

lemma on_disk_state_below_trans: "on_disk_state_below first second \<Longrightarrow> on_disk_state_below second third \<Longrightarrow> on_disk_state_below first third"
  by (auto simp: on_disk_state_below_def)

text \<open>
  \<open>recorded_ok\<close> already says that the persisted state is a lower bound of every recorded copy.
\<close>

lemma recorded_holds_below:
  assumes "recorded_holds store recorded persisted_state" "path \<in> recorded"
  shows "on_disk_state_below persisted_state (path_on_disk_state store path)"
  using assms unfolding recorded_holds_def on_disk_state_below_def path_on_disk_state_def by (auto simp: not_less)

lemma recorded_ok_below:
  assumes "recorded_ok state" "java_started state node" "path \<in> java_recorded state node"
  shows "on_disk_state_below (java_persisted_state state node) (path_on_disk_state (java_copies state node) path)"
  using assms recorded_holds_below unfolding recorded_ok_def by blast

text \<open>
  \<^bold>\<open>Ties.\<close> Two copies that tie in the order of copies (\<open>on_disk_state_order\<close>) and in the term can still differ in what the order
  does not see: the value and the contents of the configurations. A copy that is
  \<open>ahead_any\<close> of the persisted state, and ranks no higher than it, is the persisted state up to its term, with one exception, which
  is a stale persisted state: a stale write keeps the configurations of a persisted state that already has the stale marker, and takes the
  position and the value of a claimed state, so the value can differ. The configurations and the position are the same in every case, because the order sees the position.
\<close>

lemma ahead_any_tie:
  assumes ahead: "ahead_any initial_configuration messages persisted_state copy"
  assumes boot: "initial_configuration \<noteq> {}"
  assumes tie: "on_disk_state_order copy \<le> on_disk_state_order persisted_state"
  shows "on_disk_accepted_configuration copy = on_disk_accepted_configuration persisted_state
         \<and> on_disk_committed_configuration copy = on_disk_committed_configuration persisted_state
         \<and> on_disk_position copy = on_disk_position persisted_state
         \<and> (on_disk_accepted_configuration persisted_state \<noteq> stale_config
            \<longrightarrow> copy = persisted_state\<lparr>on_disk_term := on_disk_term copy\<rparr>)"
proof -
  from ahead obtain base later where hb: "ahead_base
                                              initial_configuration
                                              messages
                                              persisted_state
                                              base"
    and copy_eq: "copy = base\<lparr>on_disk_term := later\<rparr>" unfolding ahead_any_def by blast
  have rank_ge: "on_disk_state_order persisted_state \<le> on_disk_state_order base" by (rule ahead_base_rank_le[OF hb])
  have heq: "on_disk_state_order base = on_disk_state_order persisted_state"
    using tie rank_ge copy_eq by simp
  from hb show ?thesis
  proof (cases rule: ahead_base_cases)
    case same
    then show ?thesis using copy_eq by simp
  next
    case (publish sender destination request payload)
    have "on_disk_position persisted_state < on_disk_position base"
      using publish(3,4) by simp
    then have "on_disk_state_order persisted_state < on_disk_state_order base" by (rule on_disk_state_order_less)
    with heq show ?thesis by simp
  next
    case (commit leader destination commit_position)
    from heq have "(on_disk_committed_configuration persisted_state = on_disk_accepted_configuration persisted_state)
                   = (on_disk_accepted_configuration persisted_state = on_disk_accepted_configuration persisted_state)"
      using commit(6) unfolding on_disk_state_order_def by simp
    then have "on_disk_committed_configuration persisted_state = on_disk_accepted_configuration persisted_state" by simp
    then have "base = persisted_state" using commit(6) by simp
    then show ?thesis using copy_eq by simp
  next
    case bootstrap
    from heq have "(on_disk_accepted_configuration base \<noteq> {}) = (on_disk_accepted_configuration persisted_state \<noteq> {})"
      using bootstrap(3) unfolding on_disk_state_order_def by simp
    then show ?thesis using bootstrap(1,3) boot by simp
  next
    case (stale_write other_position other_value)
    from heq have parts: "on_disk_position base = on_disk_position persisted_state"
      "(on_disk_accepted_configuration base \<noteq> {}) = (on_disk_accepted_configuration persisted_state \<noteq> {})"
      "(on_disk_committed_configuration base = on_disk_accepted_configuration base)
       = (on_disk_committed_configuration persisted_state = on_disk_accepted_configuration persisted_state)"
      "(on_disk_accepted_configuration base = stale_config) = (on_disk_accepted_configuration persisted_state = stale_config)"
      unfolding on_disk_state_order_def by simp_all
    have stale: "on_disk_accepted_configuration persisted_state = stale_config" using parts(4) stale_write(4) by simp
    have committed: "on_disk_committed_configuration persisted_state = on_disk_accepted_configuration persisted_state"
      using parts(3) stale_write(4) by simp
    show ?thesis using stale committed parts(1) stale_write(4) copy_eq by simp
  qed
qed

text \<open>
  \<^bold>\<open>A greatest lower bound is unique up to ties.\<close> If \<open>persisted_state\<close> and \<open>derived\<close> are both greatest lower bounds of the
  recorded copies, and \<open>persisted_state\<close> is the persisted state of a node that has \<open>copies_ok\<close>, they have the same rank and the same term, the
  same configurations and the same position, and if the persisted state is not stale they are equal. A stale persisted state is the one case
  where two greatest lower bounds can differ, and only in \<open>on_disk_value\<close>.
  The model says that the value of a stale on-disk state is of no consequence (the link never reads \<open>on_disk_value\<close> of a stale persisted state), so \<open>derived_persisted_state\<close>
  below, which picks any greatest lower bound, is the persisted state up to this tie.
\<close>

lemma glb_tie:
  assumes boot: "initial_configuration \<noteq> {}"
  assumes legit: "\<And>path copy. store path = Some copy \<Longrightarrow>
                    on_disk_state_order copy < on_disk_state_order persisted_state
                    \<or> ahead_any initial_configuration messages persisted_state copy"
  assumes holds: "recorded_holds store recorded persisted_state"
  assumes glb_persisted_state: "glb_of_paths store recorded persisted_state"
  assumes glb_other: "glb_of_paths store recorded other"
  shows "on_disk_state_order other = on_disk_state_order persisted_state
         \<and> on_disk_term other = on_disk_term persisted_state
         \<and> on_disk_accepted_configuration other = on_disk_accepted_configuration persisted_state
         \<and> on_disk_committed_configuration other = on_disk_committed_configuration persisted_state
         \<and> on_disk_position other = on_disk_position persisted_state
         \<and> (on_disk_accepted_configuration persisted_state \<noteq> stale_config \<longrightarrow> other = persisted_state)"
proof -
  from glb_other obtain other_path where other_path: "other_path \<in> recorded" "path_on_disk_state store other_path = other"
    unfolding glb_of_paths_def by blast
  from glb_persisted_state obtain persisted_state_path where persisted_state_path: "persisted_state_path \<in> recorded"
    "path_on_disk_state store persisted_state_path = persisted_state" unfolding glb_of_paths_def by blast
  have above: "on_disk_state_below persisted_state other"
    using glb_persisted_state other_path unfolding glb_of_paths_def by blast
  have below: "on_disk_state_below other persisted_state"
    using glb_other persisted_state_path unfolding glb_of_paths_def by blast
  have rank: "on_disk_state_order other = on_disk_state_order persisted_state"
    and term_eq: "on_disk_term other = on_disk_term persisted_state"
    using above below unfolding on_disk_state_below_def by auto
  show ?thesis
  proof (cases "store other_path")
    case None
    then have "other = no_on_disk_state" using other_path by (simp add: path_on_disk_state_def)
    moreover have "persisted_state = no_on_disk_state"
      using holds other_path(1) None unfolding recorded_holds_def by auto
    ultimately show ?thesis by simp
  next
    case (Some copy)
    then have other_eq: "other = copy" using other_path by (simp add: path_on_disk_state_def)
    from legit[OF Some] have "ahead_any initial_configuration messages persisted_state copy"
      using rank other_eq by auto
    from ahead_any_tie[OF this boot] rank other_eq
    have tie: "on_disk_accepted_configuration other = on_disk_accepted_configuration persisted_state
               \<and> on_disk_committed_configuration other = on_disk_committed_configuration persisted_state
               \<and> on_disk_position other = on_disk_position persisted_state
               \<and> (on_disk_accepted_configuration persisted_state \<noteq> stale_config
                   \<longrightarrow> other = persisted_state\<lparr>on_disk_term := on_disk_term other\<rparr>)"
      by simp
    then show ?thesis using rank term_eq by auto
  qed
qed

text \<open>
  \<^bold>\<open>The canonical choice for ties.\<close> \<open>derived_persisted_state store paths\<close> is some greatest lower bound of the copies on \<open>paths\<close>, chosen by
  Hilbert's choice (\<open>SOME\<close>), and the empty persisted state if there is none. A later definition of \<open>java_persisted_state\<close> from the copies can use it
  (with \<open>paths_recorded\<close> for \<open>paths\<close>).

  \<^bold>\<open>How it is canonicalised, and why no use depends on the choice.\<close> The choice is not canonical: it is a function of the copies and the \<^emph>\<open>set\<close>
  of paths (not of an order of the paths, which a fixed choice would add), and among the greatest lower bounds it picks an arbitrary one. What
  is canonical is the \<^emph>\<open>class\<close> of the result. Any two greatest lower bounds are a \<open>stale_tie\<close> (\<open>glb_stale_tie\<close>, \<open>derived_persisted_state_stale_tie\<close>, given
  \<open>stale_copies_ok\<close> of the copies): they have the same rank, term, configurations and position, and they are equal unless the
  persisted state is stale, in which case \<open>on_disk_value\<close> can differ, and both claim their pair and are
  well-formed. Every use of the persisted state that the model makes is insensitive to a stale tie: the order of copies, the term,
  \<open>recorded_holds\<close> (\<open>recorded_holds_stale_tie\<close>), the legitimacy of a copy (\<open>copy_legit_stale_tie\<close>, \<open>ahead_any_stale_tie\<close>), the targets of a
  write and of a start (\<open>ahead_ok_stale_tie\<close>, \<open>start_target_stale_tie\<close>), and the steps of a node (\<open>persisted_state_step_stale_tie\<close>); the link reads
  only terms and positions and, for a stale on-disk state, nothing else (the claim and the well-formedness are what the link needs of a stale
  on-disk state, and a tie has them: \<open>stale_tie\<close>). In particular the comparison of the publish case of \<open>ahead_base\<close> is not changed by a tie
  (the tie has the same position). No statement of the model distinguishes the members of a class, so a proof that depends on the class holds
  for the result of the choice.
\<close>

definition derived_persisted_state :: "path_store \<Rightarrow> data_path set \<Rightarrow> on_disk_state" where
  "derived_persisted_state store paths =
    (if \<exists>on_disk_state. glb_of_paths store paths on_disk_state then (SOME
                                                                         on_disk_state.
                                                                         glb_of_paths
                                                                         store
                                                                         paths
                                                                         on_disk_state) else no_on_disk_state)"

lemma derived_persisted_state_glb:
  assumes "glb_of_paths store paths on_disk_state"
  shows "glb_of_paths store paths (derived_persisted_state store paths)"
proof -
  have "\<exists>on_disk_state. glb_of_paths store paths on_disk_state" using assms by blast
  then show ?thesis unfolding derived_persisted_state_def by (simp add: someI_ex)
qed

section \<open>Stale ties: on-disk states that the model cannot tell apart\<close>

text \<open>
  \<^bold>\<open>What a tie is.\<close> Two greatest lower bounds of the copies of a set of paths (\<open>glb_of_paths\<close>) have the same rank and the same term. By
  \<open>glb_tie\<close> they then agree in the configurations and in the position, and they are equal unless the persisted state is stale. Two stale
  persisted states can differ in \<open>on_disk_value\<close> (a stale write takes the position and the value of a
  claimed state, and the order of copies reads only the position). \<open>stale_tie messages first second\<close> says that
  \<open>first\<close> and \<open>second\<close> are such persisted states: the same rank, term, configurations and position; if they are stale, both are
  well-formed (\<open>on_disk_state_wf\<close>) and both hold a position and a value that a worker could claim (\<open>claim_pair\<close>); and if they are not stale,
  they are equal. It is symmetric and reflexive on a persisted state that is \<open>stale_copy_ok\<close>.

  \<^bold>\<open>The invariant for the copies.\<close> \<open>stale_copy_ok messages copy\<close> says that a copy with the stale marker as its accepted configuration is
  well-formed and claims a pair of position and value. \<open>stale_copies_ok\<close> says it of every copy that any path of any node holds. It is
  proved of every reachable state in \<open>Copies\<close> (\<open>stale_copies_ok_call\<close>), and it is a conjunct of \<open>java_invariants\<close>. It is a separate invariant from
  \<open>copies_ok\<close>, as \<open>recorded_ok\<close> is, because a copy can be below the persisted state and then \<open>copies_ok\<close> says nothing of it, but a later
  derived persisted state can be that copy.
\<close>

definition stale_copy_ok :: "message set \<Rightarrow> on_disk_state \<Rightarrow> bool" where
  "stale_copy_ok messages copy \<longleftrightarrow>
    (on_disk_accepted_configuration copy = stale_config \<longrightarrow>
       claim_pair messages (on_disk_position copy) (on_disk_value copy) \<and> on_disk_state_wf copy)"

definition stale_copies_ok :: "java_state \<Rightarrow> bool" where
  "stale_copies_ok state \<longleftrightarrow>
    (\<forall>node path copy. java_copies state node path = Some copy \<longrightarrow> stale_copy_ok (java_messages state) copy)"

definition stale_tie :: "message set \<Rightarrow> on_disk_state \<Rightarrow> on_disk_state \<Rightarrow> bool" where
  "stale_tie messages first second \<longleftrightarrow>
    on_disk_state_order first = on_disk_state_order second
    \<and> on_disk_term first = on_disk_term second
    \<and> on_disk_accepted_configuration first = on_disk_accepted_configuration second
    \<and> on_disk_committed_configuration first = on_disk_committed_configuration second
    \<and> on_disk_position first = on_disk_position second
    \<and> (on_disk_accepted_configuration first = stale_config \<longrightarrow>
         claim_pair messages (on_disk_position first) (on_disk_value first)
         \<and> claim_pair messages (on_disk_position second) (on_disk_value second)
         \<and> on_disk_state_wf first
         \<and> on_disk_state_wf second)
    \<and> (on_disk_accepted_configuration first \<noteq> stale_config \<longrightarrow> first = second)"

lemma stale_tie_refl: "stale_copy_ok messages on_disk_state \<Longrightarrow> stale_tie
                                                                  messages
                                                                  on_disk_state
                                                                  on_disk_state"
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
  \<^bold>\<open>Ahead of a stale tie.\<close> A persisted state that is ahead of \<open>first\<close> is ahead of \<open>second\<close> in the same way, when \<open>first\<close> and \<open>second\<close> are a stale tie,
  and it is the same persisted state. The \<open>same\<close> case is the one where the persisted state differs from \<open>second\<close>: it is then the stale write of the position and
  the value of \<open>first\<close>, which \<open>second\<close> may do because \<open>first\<close> claims them. The publish case reads the persisted state only through its
  term and the comparison of positions (a tie has the same position). The commit and the bootstrap case need a persisted state that is not stale, so for a stale tie
  they do not occur.
\<close>

lemma ahead_base_stale_tie:
  assumes tie: "stale_tie messages first second"
  assumes base: "ahead_base initial_configuration messages first base"
  shows "ahead_base initial_configuration messages second base"
proof (cases "on_disk_accepted_configuration first = stale_config")
  case False
  then have "first = second" using tie unfolding stale_tie_def by blast
  then show ?thesis using base by simp
next
  case stale: True
  from tie stale have facts:
    "on_disk_term first = on_disk_term second"
    "on_disk_position first = on_disk_position second"
    "on_disk_accepted_configuration second = stale_config"
    "on_disk_committed_configuration first = on_disk_committed_configuration second"
    "claim_pair messages (on_disk_position first) (on_disk_value first)"
    "on_disk_state_wf first"
    unfolding stale_tie_def by auto
  have comm_first: "on_disk_committed_configuration first = stale_config" using facts(6) stale unfolding on_disk_state_wf_def by simp
  from base show ?thesis
  proof (cases rule: ahead_base_cases)
    case same
    have base_eq: "base = second\<lparr>
      on_disk_position                := on_disk_position first,
      on_disk_value                   := on_disk_value first,
      on_disk_accepted_configuration  := stale_config,
      on_disk_committed_configuration := stale_config
    \<rparr>"
      by (rule on_disk_state.equality) (use same facts comm_first stale in simp_all)
    have pos_term: "position_term (on_disk_position first) \<le> on_disk_term second"
      using facts(6) facts(1) unfolding on_disk_state_wf_def by simp
    show ?thesis
      unfolding ahead_base_def
      by (rule disjI2, rule disjI2, rule disjI2, rule disjI2, rule exI[of _ "on_disk_position first"],
          rule exI[of _ "on_disk_value first"])
         (use base_eq pos_term facts(2,5) in simp)
  next
    case (publish sender destination request payload)
    have less: "on_disk_position second < publication_position request"
      using facts(2) publish(3) by simp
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
      on_disk_position                := other_position,
      on_disk_value                   := other_value,
      on_disk_accepted_configuration  := stale_config,
      on_disk_committed_configuration := stale_config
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
    "on_disk_term first \<le> later" "copy = base\<lparr>on_disk_term := later\<rparr>" unfolding ahead_ok_def by blast
  moreover have "on_disk_term second = on_disk_term first" using assms(1) unfolding stale_tie_def by simp
  ultimately show ?thesis using ahead_base_stale_tie[OF assms(1)] unfolding ahead_ok_def by auto
qed

text \<open>
  The other statements that use the persisted state read it through its rank, its term and its position, so a tie does not
  change them: a copy that ranks below the persisted state, a step of the persisted state (\<open>persisted_state_step\<close>, \<open>stale_step\<close>), the legitimacy of a copy
  (the disjunction of \<open>copies_ok\<close>), and the target of a start.
\<close>

lemma stale_step_stale_tie:
  assumes "stale_tie messages first second" "stale_step first next_persisted_state"
  shows "stale_step second next_persisted_state"
  using assms unfolding stale_step_def stale_tie_def by simp

lemma persisted_state_step_stale_tie:
  assumes "stale_tie messages first second" "persisted_state_step
                                                 initial_configuration
                                                 messages
                                                 first
                                                 next_persisted_state"
  shows "persisted_state_step initial_configuration messages second next_persisted_state"
  using assms ahead_ok_stale_tie stale_step_stale_tie unfolding persisted_state_step_def by blast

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
  assumes "start_target initial_configuration state node read_state" "java_started state node"
  assumes "stale_tie (java_messages state) (java_persisted_state state node) other"
  shows "ahead_ok initial_configuration (java_messages state) other read_state"
  using assms ahead_ok_stale_tie unfolding start_target_def by blast

lemma recorded_holds_stale_tie:
  assumes "stale_tie messages first second" "recorded_holds store recorded first"
  shows "recorded_holds store recorded second"
proof -
  have order: "on_disk_state_order first = on_disk_state_order second" "on_disk_term first = on_disk_term second"
    using assms(1) unfolding stale_tie_def by simp_all
  have empty: "first = no_on_disk_state \<Longrightarrow> second = no_on_disk_state"
    using assms(1) unfolding stale_tie_def by (auto simp: no_on_disk_state_def)
  have empty_back: "second = no_on_disk_state \<Longrightarrow> first = no_on_disk_state"
    using assms(1) unfolding stale_tie_def by (auto simp: no_on_disk_state_def)
  show ?thesis using assms(2) unfolding recorded_holds_def by (auto simp: order dest: empty_back empty)
qed

text \<open>
  \<^bold>\<open>The greatest lower bounds are stale ties.\<close> If every copy that a path holds is \<open>stale_copy_ok\<close>, then every greatest lower bound of the copies is
  \<open>stale_copy_ok\<close> (it is the copy of a path, or the empty on-disk state, which is not stale), and two greatest lower bounds are a stale tie. This is
  what makes \<open>derived_persisted_state\<close> a function of the copies up to a tie.
\<close>

lemma glb_stale_copy_ok:
  assumes glb: "glb_of_paths store paths on_disk_state"
  assumes stale: "\<And>path copy. store path = Some copy \<Longrightarrow> stale_copy_ok messages copy"
  shows "stale_copy_ok messages on_disk_state"
proof -
  from glb obtain path where path: "path_on_disk_state store path = on_disk_state" unfolding glb_of_paths_def by blast
  show ?thesis
  proof (cases "store path")
    case None
    then have "on_disk_state = no_on_disk_state" using path by (simp add: path_on_disk_state_def)
    then show ?thesis by (simp add: no_on_disk_state_def stale_copy_ok_def)
  next
    case (Some copy)
    then show ?thesis using path stale by (simp add: path_on_disk_state_def)
  qed
qed

lemma glb_stale_tie:
  assumes boot: "initial_configuration \<noteq> {}"
  assumes legit: "\<And>path copy. store path = Some copy \<Longrightarrow>
                    on_disk_state_order copy < on_disk_state_order persisted_state
                    \<or> ahead_any initial_configuration messages persisted_state copy"
  assumes holds: "recorded_holds store recorded persisted_state"
  assumes stale: "\<And>path copy. store path = Some copy \<Longrightarrow> stale_copy_ok messages copy"
  assumes glb_persisted_state: "glb_of_paths store recorded persisted_state"
  assumes glb_other: "glb_of_paths store recorded other"
  shows "stale_tie messages persisted_state other"
proof -
  have ties: "on_disk_state_order other = on_disk_state_order persisted_state
              \<and> on_disk_term other = on_disk_term persisted_state
              \<and> on_disk_accepted_configuration other = on_disk_accepted_configuration persisted_state
              \<and> on_disk_committed_configuration other = on_disk_committed_configuration persisted_state
              \<and> on_disk_position other = on_disk_position persisted_state
              \<and> (on_disk_accepted_configuration persisted_state \<noteq> stale_config \<longrightarrow> other = persisted_state)"
    by (rule glb_tie[OF boot legit holds glb_persisted_state glb_other])
  have ok_persisted_state: "stale_copy_ok messages persisted_state" by (rule glb_stale_copy_ok[OF glb_persisted_state stale])
  have ok_other: "stale_copy_ok messages other" by (rule glb_stale_copy_ok[OF glb_other stale])
  show ?thesis
    using ties ok_persisted_state ok_other unfolding stale_tie_def stale_copy_ok_def by auto
qed

lemma derived_persisted_state_stale_tie:
  assumes boot: "initial_configuration \<noteq> {}"
  assumes legit: "\<And>path copy. store path = Some copy \<Longrightarrow>
                    on_disk_state_order copy < on_disk_state_order persisted_state
                    \<or> ahead_any initial_configuration messages persisted_state copy"
  assumes holds: "recorded_holds store recorded persisted_state"
  assumes stale: "\<And>path copy. store path = Some copy \<Longrightarrow> stale_copy_ok messages copy"
  assumes glb_persisted_state: "glb_of_paths store recorded persisted_state"
  shows "stale_tie messages persisted_state (derived_persisted_state store recorded)"
  by (rule glb_stale_tie[OF boot legit holds stale glb_persisted_state derived_persisted_state_glb[OF glb_persisted_state]])

text \<open>
  \<^bold>\<open>A stale copy that a write leaves is a claim.\<close> A persisted state that is ahead of \<open>persisted_state\<close> and stale is either \<open>persisted_state\<close> itself (with another term) or a
  stale write, whose position and value are claimed by construction; the other ways of being ahead need a persisted state that is not stale, or give one.
  So it claims a pair of position and value if \<open>persisted_state\<close> does, when it is stale. This is what keeps \<open>stale_copies_ok\<close> when a node writes
  the persisted state to a path.
\<close>

lemma ahead_any_stale_claim:
  assumes boot: "initial_configuration \<noteq> stale_config"
  assumes ahead: "ahead_any initial_configuration messages persisted_state copy"
  assumes stale: "on_disk_accepted_configuration copy = stale_config"
  assumes persisted_state: "on_disk_accepted_configuration persisted_state = stale_config \<Longrightarrow>
                        claim_pair
                            messages
                            (on_disk_position persisted_state)
                            (on_disk_value persisted_state)"
  shows "claim_pair messages (on_disk_position copy) (on_disk_value copy)"
proof -
  from ahead obtain base later where hb: "ahead_base
                                              initial_configuration
                                              messages
                                              persisted_state
                                              base"
    and copy_eq: "copy = base\<lparr>on_disk_term := later\<rparr>" unfolding ahead_any_def by blast
  from hb show ?thesis
  proof (cases rule: ahead_base_cases)
    case same
    then have "on_disk_accepted_configuration persisted_state = stale_config" using stale copy_eq by simp
    then show ?thesis using persisted_state same copy_eq by simp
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

text \<open>
  \<^bold>\<open>The update rule.\<close> \<open>java_with_guarantee state node\<close> is \<open>state\<close> in which the stored persisted state of \<open>node\<close> is \<open>node_guarantee_state state node\<close>, if \<open>node\<close>
  reads the stored persisted state (it is starting up, or it is running as a coordinating-only node: \<open>stored_node\<close>); for any other node it is \<open>state\<close>. It
  is applied by every step of a write that is not the last, after the path is written (\<open>Java_Writer_completeCommit\<close> in \<open>Model\<close>), and by the first step of a start (\<open>java_to_starting\<close>: \<open>java_to_starting_eq\<close>) and a start that writes nothing (\<open>java_finish_start_to_starting\<close>): the stored persisted state of such a node
  follows what its paths guarantee a restart. It is bookkeeping of the model: the in-memory persisted state of a running node does not change, and Java does
  not change.
\<close>

definition java_with_guarantee :: "java_state \<Rightarrow> node \<Rightarrow> java_state" where
  "java_with_guarantee state node = java_with_stored state node (node_guarantee_state state node)"

lemma node_guarantee_state_with_write[simp]:
  "node_guarantee_state (java_with_write state node pending remaining failed) other = node_guarantee_state state other"
  by (simp add: node_guarantee_state_def)

lemma node_guarantee_state_with_stored[simp]:
  "node_guarantee_state (java_with_stored state node persisted_state) other = node_guarantee_state state other"
  by (simp add: node_guarantee_state_def)

lemma node_guarantee_with_write[simp]:
  "node_guarantee (java_with_write state node pending remaining failed) other = node_guarantee state other"
  by (simp add: node_guarantee_def)

lemma node_guarantee_with_stored[simp]:
  "node_guarantee (java_with_stored state node persisted_state) other = node_guarantee state other"
  by (simp add: node_guarantee_def)

lemma java_with_guarantee_node_other[simp]:
  "other \<noteq> node \<Longrightarrow> java_node (java_with_guarantee state node) other = java_node state other"
  by (simp add: java_with_guarantee_def)

lemma java_with_guarantee_messages[simp]: "java_messages (java_with_guarantee state node) = java_messages state"
  by (simp add: java_with_guarantee_def)

lemma java_with_guarantee_started[simp]: "java_started (java_with_guarantee state node) other = java_started state other"
  by (simp add: java_with_guarantee_def)

lemma java_with_guarantee_running[simp]: "java_running (java_with_guarantee state node) other = java_running state other"
  by (simp add: java_with_guarantee_def)

lemma java_with_guarantee_starting[simp]: "java_starting (java_with_guarantee state node) other = java_starting state other"
  by (simp add: java_with_guarantee_def)

lemma java_with_guarantee_decommissioned[simp]:
  "java_decommissioned (java_with_guarantee state node) other = java_decommissioned state other"
  by (simp add: java_with_guarantee_def)

lemma java_with_guarantee_active[simp]: "java_active (java_with_guarantee state node) other = java_active state other"
  by (simp add: java_with_guarantee_def)

lemma java_with_guarantee_recorded[simp]: "java_recorded (java_with_guarantee state node) other = java_recorded state other"
  by (simp add: java_with_guarantee_def)

lemma java_with_guarantee_copies[simp]: "java_copies (java_with_guarantee state node) other = java_copies state other"
  by (simp add: java_with_guarantee_def)

lemma java_with_guarantee_pending[simp]: "java_pending (java_with_guarantee state node) other = java_pending state other"
  by (simp add: java_with_guarantee_def)

lemma java_with_guarantee_target[simp]: "java_target (java_with_guarantee state node) other = java_target state other"
  by (simp add: java_with_guarantee_def)

lemma java_with_guarantee_writing[simp]: "java_writing (java_with_guarantee state node) other = java_writing state other"
  by (simp add: java_with_guarantee_def)

lemma java_with_guarantee_remaining[simp]: "java_remaining (java_with_guarantee state node) other = java_remaining state other"
  by (simp add: java_with_guarantee_def)

lemma java_with_guarantee_failed[simp]: "java_failed (java_with_guarantee state node) other = java_failed state other"
  by (simp add: java_with_guarantee_def)

lemma java_with_guarantee_stored_node[simp]: "stored_node (java_with_guarantee state node) other = stored_node state other"
  by (simp add: java_with_guarantee_def)

lemma java_with_guarantee_noop:
  "\<not> stored_node state node \<Longrightarrow> java_with_guarantee state node = state"
  by (simp add: java_with_guarantee_def java_with_stored_noop)

lemma java_with_guarantee_memory_running[simp]:
  "java_running state node \<Longrightarrow> java_memory (java_with_guarantee state node) other = java_memory state other"
  by (simp add: java_with_guarantee_def)

lemma java_with_guarantee_memory_other[simp]:
  "other \<noteq> node \<Longrightarrow> java_memory (java_with_guarantee state node) other = java_memory state other"
  by (simp add: java_with_guarantee_def)

lemma java_with_guarantee_persisted_state_other[simp]:
  "other \<noteq> node \<Longrightarrow> java_persisted_state (java_with_guarantee state node) other = java_persisted_state state other"
  by (simp add: java_with_guarantee_def)

lemma java_with_guarantee_persisted_state:
  "stored_node state node \<Longrightarrow> java_persisted_state (java_with_guarantee state node) node = node_guarantee_state state node"
  by (simp add: java_with_guarantee_def java_with_stored_persisted_state)

lemma java_with_guarantee_memory_starting:
  "java_starting state node \<Longrightarrow> java_memory (java_with_guarantee state node) node
   = (memory_of_persisted_state Coordinating_Only (node_guarantee_state state node))\<lparr>ephemeral_id := ephemeral_id (java_memory state node)\<rparr>"
  by (simp add: java_with_guarantee_def java_with_stored_memory_starting)


lemma guarantee_state_empty[simp]: "guarantee_state store {} = no_on_disk_state"
  by (simp add: guarantee_state_def)

text \<open>
  \<^bold>\<open>The first step of a start.\<close> \<open>java_to_starting\<close> is \<open>java_to_starting_keep\<close> (the step that keeps the stored persisted state) followed by \<open>java_with_guarantee\<close>: the node that it makes starting up stores the
  guarantee state of its recorded paths. A start that writes nothing is both steps of a start at once, and for a coordinating-only start it is the start that keeps the stored persisted state
  followed by the same update.
\<close>

lemma java_to_starting_eq:
  "java_to_starting state node action remaining
   = java_with_guarantee (java_to_starting_keep state node action remaining) node"
proof (cases "java_node state node")
  case Never_Started
  then show ?thesis
    by (simp add: java_to_starting_def java_to_starting_keep_def java_with_guarantee_def java_with_stored_def
          node_guarantee_state_def java_copies_def java_recorded_def unstarted_persisted_state_eq)
next
  case (Started paths memory)
  then show ?thesis
    by (cases paths)
       (simp add: java_to_starting_def java_to_starting_keep_def java_with_guarantee_def java_with_stored_def
          node_guarantee_state_def java_copies_def java_recorded_def)
next
  case (Starting paths ephemeral)
  then show ?thesis
    by (cases paths)
       (simp add: java_to_starting_def java_to_starting_keep_def java_with_guarantee_def java_with_stored_def
          node_guarantee_state_def java_copies_def java_recorded_def)
next
  case Decommissioned
  then show ?thesis
    by (simp add: java_to_starting_def java_to_starting_keep_def java_with_guarantee_def java_with_stored_def
          node_guarantee_state_def java_copies_def java_recorded_def)
qed

lemma node_guarantee_state_to_starting_keep[simp]:
  "node_guarantee_state (java_to_starting_keep state node action remaining) other = node_guarantee_state state other"
  by (simp add: node_guarantee_state_def)

lemma node_guarantee_to_starting_keep[simp]:
  "node_guarantee (java_to_starting_keep state node action remaining) other = node_guarantee state other"
  by (simp add: node_guarantee_def)

lemma node_guarantee_state_to_starting[simp]:
  "node_guarantee_state (java_to_starting state node action remaining) other = node_guarantee_state state other"
  by (simp add: node_guarantee_state_def)

lemma node_guarantee_to_starting[simp]:
  "node_guarantee (java_to_starting state node action remaining) other = node_guarantee state other"
  by (simp add: node_guarantee_def)

text \<open>
  What the first step of a start makes of the node: it is starting up with the pending write, and it stores the guarantee state of its recorded paths, from which its in-memory state is built.
\<close>

lemma java_to_starting_same:
  assumes started: "java_started state node"
  shows "java_memory (java_to_starting state node action remaining) node
         = (memory_of_persisted_state Coordinating_Only (node_guarantee_state state node))\<lparr>ephemeral_id := Suc (ephemeral_id (java_memory state node))\<rparr>
         \<and> java_persisted_state (java_to_starting state node action remaining) node = node_guarantee_state state node
         \<and> java_copies (java_to_starting state node action remaining) node = java_copies state node
         \<and> java_active (java_to_starting state node action remaining) node = java_active state node
         \<and> java_recorded (java_to_starting state node action remaining) node = java_recorded state node
         \<and> java_pending (java_to_starting state node action remaining) node = Some action
         \<and> java_target (java_to_starting state node action remaining) node = Some (start_on_disk_state action)
         \<and> java_remaining (java_to_starting state node action remaining) node = remaining
         \<and> java_failed (java_to_starting state node action remaining) node = False
         \<and> java_started (java_to_starting state node action remaining) node
         \<and> \<not> java_running (java_to_starting state node action remaining) node
         \<and> java_starting (java_to_starting state node action remaining) node
         \<and> \<not> java_decommissioned (java_to_starting state node action remaining) node"
proof -
  note keep = java_to_starting_keep_same[OF started, of action remaining]
  have starting: "java_starting (java_to_starting_keep state node action remaining) node" using keep by blast
  have stored: "stored_node (java_to_starting_keep state node action remaining) node" using starting unfolding stored_node_def by blast
  have eph: "ephemeral_id (java_memory (java_to_starting_keep state node action remaining) node)
             = Suc (ephemeral_id (java_memory state node))" using keep by simp
  show ?thesis
    unfolding java_to_starting_eq
    using keep java_with_guarantee_memory_starting[OF starting] java_with_guarantee_persisted_state[OF stored] eph by simp
qed

text \<open>
  A start that has no write phase goes through both steps at once. Its result is the start that keeps the stored persisted state of a coordinating-only node (a node that is running, that does not write, reads the on-disk
  state, and its in-memory state has the next ephemeral ID), followed by \<open>java_with_guarantee\<close>: for a coordinating-only start the stored persisted state becomes what the recorded paths guarantee, and
  for any other role there is nothing stored, so the update changes nothing.
\<close>

lemma java_finish_start_to_starting[simp]:
  assumes "\<not> java_decommissioned state node"
  shows "java_finish_start
             (java_to_starting state node action remaining)
             node
             new_role
             read_state
             paths
         =
          java_with_guarantee
              (java_start
                   state
                   node
                   (if new_role = Coordinating_Only then java_persisted_state state node else read_state)
                   ((memory_of_persisted_state new_role read_state)\<lparr>ephemeral_id := Suc (java_ephemeral_id state node)\<rparr>)
                   paths
                   (if new_role = Coordinating_Only then java_recorded state node else paths))
              node"
proof (cases "java_node state node")
  case Never_Started
  then show ?thesis
    by (cases new_role)
       (simp_all add: java_finish_start_def java_start_def java_to_starting_def java_with_guarantee_def java_with_stored_def
          node_guarantee_state_def java_memory_def java_copies_def java_persisted_state_def java_recorded_def unstarted_memory_def
          unstarted_persisted_state_eq)
next
  case Started
  then show ?thesis
    by (cases new_role)
       (simp_all add: java_finish_start_def java_start_def java_to_starting_def java_with_guarantee_def java_with_stored_def
          node_guarantee_state_def java_memory_def java_copies_def java_persisted_state_def java_recorded_def)
next
  case Starting
  then show ?thesis
    by (cases new_role)
       (simp_all add: java_finish_start_def java_start_def java_to_starting_def java_with_guarantee_def java_with_stored_def
          node_guarantee_state_def java_memory_def java_copies_def java_persisted_state_def java_recorded_def)
next
  case Decommissioned
  then show ?thesis using assms by (simp add: java_decommissioned_def)
qed

lemma stored_node_start_coordinating[simp]:
  "stored_node
       (java_start
            state
            node
            persisted_state
            ((memory_of_persisted_state Coordinating_Only read_state)\<lparr>ephemeral_id := eph\<rparr>)
            paths
            recorded)
       node"
  by (simp add: stored_node_def java_running_def java_memory_def java_start_def memory_of_persisted_state_def)

lemma java_with_guarantee_start_noncoordinating[simp]:
  assumes "new_role \<noteq> Coordinating_Only"
  shows "java_with_guarantee
             (java_start
                  state
                  node
                  persisted_state
                  ((memory_of_persisted_state new_role read_state)\<lparr>ephemeral_id := eph\<rparr>)
                  paths
                  recorded)
             node
         =
          java_start
              state
              node
              persisted_state
              ((memory_of_persisted_state new_role read_state)\<lparr>ephemeral_id := eph\<rparr>)
              paths
              recorded"
proof (rule java_with_guarantee_noop)
  show "\<not> stored_node
            (java_start
                 state
                 node
                 persisted_state
                 ((memory_of_persisted_state new_role read_state)\<lparr>ephemeral_id := eph\<rparr>)
                 paths
                 recorded)
            node"
    using assms by (cases new_role) (simp_all add: stored_node_def java_running_def java_starting_def java_start_def java_memory_def memory_of_persisted_state_def)
qed

text \<open>
  \<^bold>\<open>The guarantee update after a start that writes nothing.\<close> The result of \<open>java_finish_start (java_to_starting ...)\<close> is the start that keeps the stored persisted state followed by \<open>java_with_guarantee\<close>. The update does nothing
  unless the node has started, and is then a coordinating-only node (the stored persisted state of a node that is not coordinating-only is the unstarted one, and a node that has not started holds no copy and records no path,
  so its guarantee is the empty on-disk state, which is what it stores). Otherwise the node stores the guarantee state of its recorded paths, which is what the update does.
\<close>

lemma java_with_guarantee_start_cases:
  obtains (same) "java_with_guarantee
                      (java_start
                           state
                           node
                           (if new_role = Coordinating_Only then java_persisted_state state node else read_state)
                           ((memory_of_persisted_state new_role read_state)\<lparr>ephemeral_id := eph\<rparr>)
                           paths
                           (if new_role = Coordinating_Only then java_recorded state node else paths))
                      node
                  =
                   java_start
                       state
                       node
                       (if new_role = Coordinating_Only then java_persisted_state state node else read_state)
                       ((memory_of_persisted_state new_role read_state)\<lparr>ephemeral_id := eph\<rparr>)
                       paths
                       (if new_role = Coordinating_Only then java_recorded state node else paths)"
  | (rise) "java_started state node" "new_role = Coordinating_Only"
proof (cases "new_role = Coordinating_Only \<and> java_started state node")
  case True
  then show ?thesis using rise by blast
next
  case False
  show ?thesis
  proof (cases "new_role = Coordinating_Only")
    case nonc: False
    have "\<not> stored_node
            (java_start
                 state
                 node
                 read_state
                 ((memory_of_persisted_state new_role read_state)\<lparr>ephemeral_id := eph\<rparr>)
                 paths
                 paths)
            node"
      using nonc by (cases new_role) (simp_all add: stored_node_def java_running_def java_starting_def java_start_def java_memory_def memory_of_persisted_state_def)
    then show ?thesis using nonc same by (simp add: java_with_guarantee_noop)
  next
    case coordinating: True
    with False have unstarted: "\<not> java_started state node" by blast
    have "java_with_guarantee
              (java_start
                   state
                   node
                   (java_persisted_state state node)
                   ((memory_of_persisted_state Coordinating_Only read_state)\<lparr>ephemeral_id := eph\<rparr>)
                   paths
                   (java_recorded state node))
              node
          =
           java_start
               state
               node
               (java_persisted_state state node)
               ((memory_of_persisted_state Coordinating_Only read_state)\<lparr>ephemeral_id := eph\<rparr>)
               paths
               (java_recorded state node)"
      using unstarted
      by (cases "java_node state node")
         (simp_all add: java_started_def java_with_guarantee_def java_with_stored_def node_guarantee_state_def java_start_def
            java_copies_def java_recorded_def java_persisted_state_def unstarted_persisted_state_eq memory_of_persisted_state_def)
    then show ?thesis using coordinating same by simp
  qed
qed

lemma position_zero_least: "position_zero \<le> (position :: position)"
  by (cases "position_term position = 0") (auto simp: position_le_iff)

lemma on_disk_state_order_position_le:
  assumes "on_disk_state_order first \<le> on_disk_state_order second"
  shows "on_disk_position first \<le> on_disk_position second"
  using assms unfolding on_disk_state_order_def by (auto simp: less_eq_prod_def less_le)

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

end
