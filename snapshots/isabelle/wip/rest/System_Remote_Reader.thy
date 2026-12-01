theory System_Remote_Reader
  imports "System_Zombies" "Remote_Reader_Contract"
begin

section \<open>The remote reader beside the system\<close>

subsection \<open>The safe generation moves at most to the pending generation\<close>

lemma root_step_generation_pending:
  assumes "root_guarantee local shared" and "root_protocol_step local shared event local' shared'"
  shows "generation (root_metadata shared') \<le> pending_generation (root_metadata shared)"
proof (cases "generation (root_metadata shared') = generation (root_metadata shared)")
  case True
  from assms(1) have "generation (root_metadata shared) \<le> pending_generation (root_metadata shared)"
    by (simp add: root_guarantee_def generations_ordered_def)
  with True show ?thesis by simp
next
  case False
  from root_step_generation_change[OF assms False]
  obtain data expected new where
    op: "root_operation local = Some (Commit_root data expected new)"
    and "generation (root_metadata shared') = new" by blast
  from root_guarantee_operation[OF assms(1) op] have "new = pending_generation (root_metadata shared)"
    by simp
  with \<open>generation (root_metadata shared') = new\<close> show ?thesis by simp
qed

lemma root_adopt_step_pending:
  assumes "root_adopt_step local shared local' shared'"
  shows "generation (root_metadata shared') \<le> pending_generation (root_metadata shared)"
proof -
  from root_adopt_step_unfold[OF assms] obtain candidate metadata' where
    eq: "(True, metadata') = resolve_generation_task candidate (root_metadata shared)"
    and sh: "shared' = shared\<lparr>root_metadata := metadata'\<rparr>" by blast
  from eq have "candidate \<le> pending_generation (root_metadata shared)"
    and "metadata' = (root_metadata shared)\<lparr>generation := candidate\<rparr>"
    unfolding resolve_generation_task_def by (auto split: if_splits)
  with sh show ?thesis by simp
qed

lemma system_step_generation_pending:
  assumes "system_guarantee sys" and "system_step participants sys sys'"
  shows "generation (system_metadata (system_common sys'))
           \<le> pending_generation (system_metadata (system_common sys))"
proof -
  from assms(1) have root_g: "root_guarantee (system_root sys) (root_view (system_common sys))"
    by (simp add: system_guarantee_def)
  then have ordered: "generation (system_metadata (system_common sys))
                        \<le> pending_generation (system_metadata (system_common sys))"
    by (simp add: root_guarantee_def generations_ordered_def root_view_def)
  show ?thesis
  proof (cases "Root_component \<in> participants")
    case False
    from system_step_frame_metadata[OF assms(2) False] ordered
    show ?thesis by simp
  next
    case True
    from assms(2) True show ?thesis
    proof (cases rule: system_step.cases)
      case (root_alone root_after shared_after)
      from root_step_generation_pending[OF root_g root_alone(2)] root_alone(3)
      show ?thesis by (auto simp: root_inject_def root_view_def)
    next
      case (root_publish_finalize new_generation root_after shared_after snapshot_id expected existing new_data finalize_after sip_after)
      from root_step_generation_pending[OF root_g root_publish_finalize(2)] root_publish_finalize(6)
      show ?thesis by (auto simp: root_inject_def root_view_def)
    next
      case (root_publish_delete publish_generation root_after shared_after publish_run publish_rewrite publish_data delete_after publish_sip)
      from root_step_generation_pending[OF root_g root_publish_delete(2)] root_publish_delete(6)
      show ?thesis by (auto simp: root_inject_def root_view_def)
    next
      case (root_fault_alone root_after shared_after)
      from root_fault_alone_step_metadata[OF root_fault_alone(2)] root_fault_alone(3) ordered
      show ?thesis by (auto simp: root_inject_def root_view_def)
    next
      case (root_resolve_adopt candidate repository_data root_after shared_after sip_after)
      from root_adopt_step_pending[OF root_fault_step_adopt[OF root_resolve_adopt(2)]] root_resolve_adopt(4)
      show ?thesis by (auto simp: root_inject_def root_view_def)
    qed (auto simp: ordered root_inject_def root_view_def)
  qed
qed

subsection \<open>Roots at or above the safe generation stay\<close>

text \<open>
  A root blob at or above the safe generation is in the protected set of the root protocol, so no step
  removes it, and no step overwrites a blob: it holds the same data after every step.
\<close>

lemma root_data_stays:
  assumes reachable: "system_reachable sys" and step: "system_step participants sys sys'"
    and above: "safe_generation (system_sip sys) \<le> root_generation"
    and at: "repository_data_at (system_store (system_common sys)) root_generation = Some repository_data"
  shows "repository_data_at (system_store (system_common sys')) root_generation = Some repository_data"
proof (cases "root_generation = empty_repo_gen")
  case True
  with at show ?thesis by (simp add: repository_data_at_def)
next
  case False
  from at False obtain content where
    present: "system_store (system_common sys) (Index_generation_blob root_generation) = Some content"
    by (auto simp: repository_data_at_def split: option.splits)
  from system_guarantee_and_live_set[OF reachable]
  have guarantee: "system_guarantee sys" and live: "live_set sys" by blast+
  from live have register: "link_register_safe sys"
    by (simp add: live_set_def live_set_held_def live_set_base_def container_links_def)
  with above have kept: "generation (system_metadata (system_common sys)) \<le> root_generation"
    by (simp add: link_register_safe_def)
  have protected: "Index_generation_blob root_generation \<in> system_protected (removal_shared_of sys)"
    using kept
    by (auto simp: system_protected_def root_protects_def root_kept_roots_def root_footprint_state_def
        removal_shared_of_def protection_view_of_def)
  from system_step_store(1)[OF guarantee step] present protected
  have "system_store (system_common sys') (Index_generation_blob root_generation)
        = system_store (system_common sys) (Index_generation_blob root_generation)" by auto
  with at False show ?thesis by (simp add: repository_data_at_def)
qed

subsection \<open>A snapshot of a root at or above the safe generation lives on\<close>

text \<open>
  @{text lives_on}: the snapshot is in the data of a root at or above the safe generation, with the
  same shards and the same references as in the given data. Such a root is the safe root, or an
  uncommitted root that the resolution may make the safe one (it is intact: RP-G7), so the snapshot
  is restorable.
\<close>

definition lives_on :: "system \<Rightarrow> repository_data \<Rightarrow> snapshot_id \<Rightarrow> bool"
  where "lives_on sys repository_data snapshot_id =
    (\<exists>root_generation root_data.
       safe_generation (system_sip sys) \<le> root_generation
       \<and> repository_data_at (system_store (system_common sys)) root_generation = Some root_data
       \<and> snapshot_id \<in> snapshots root_data
       \<and> snapshot_shards root_data snapshot_id = snapshot_shards repository_data snapshot_id
       \<and> snapshot_references root_data snapshot_id = snapshot_references repository_data snapshot_id)"

lemma lives_on_step:
  assumes reachable: "system_reachable sys" and reachable': "system_reachable sys'"
    and step: "system_step participants sys sys'"
    and lives: "lives_on sys repository_data snapshot_id"
    and not_started: "\<not> delete_started sys snapshot_id"
  shows "lives_on sys' repository_data snapshot_id"
proof -
  from lives obtain root_generation root_data where
    above: "safe_generation (system_sip sys) \<le> root_generation"
    and at: "repository_data_at (system_store (system_common sys)) root_generation = Some root_data"
    and member: "snapshot_id \<in> snapshots root_data"
    and shards: "snapshot_shards root_data snapshot_id = snapshot_shards repository_data snapshot_id"
    and references: "snapshot_references root_data snapshot_id = snapshot_references repository_data snapshot_id"
    by (auto simp: lives_on_def)
  show ?thesis
  proof (cases "safe_generation (system_sip sys') \<le> root_generation")
    case True
    from root_data_stays[OF reachable step above at] True member shards references
    show ?thesis unfolding lives_on_def by blast
  next
    case False
    from system_guarantee_and_live_set[OF reachable]
    have guarantee: "system_guarantee sys" and live: "live_set sys" by blast+
    from live have register: "link_register_safe sys" and roots: "link_unresolved_roots sys"
      by (simp_all add: live_set_def live_set_held_def live_set_base_def container_links_def link_unresolved_def)
    from roots have pending: "pending_generation (system_metadata (system_common sys))
                              \<le> generation (system_metadata (system_common sys)) + 1"
      by (simp add: link_unresolved_roots_def)
    from system_guarantee_and_live_set[OF reachable']
    have "live_set sys'" by blast
    then have register': "link_register_safe sys'"
      by (simp add: live_set_def live_set_held_def live_set_base_def container_links_def)
    from system_step_generation_pending[OF guarantee step] register register' pending
    have bound: "safe_generation (system_sip sys') \<le> safe_generation (system_sip sys) + 1"
      by (simp add: link_register_safe_def)
    from False above bound have same: "root_generation = safe_generation (system_sip sys)" by simp
    with at have finalized: "finalized sys snapshot_id" using member
      by (auto simp: finalized_def)
    from finalized_snapshot_shards_immutable[OF reachable reachable' step finalized not_started]
    obtain data data' where
      at_old: "repository_data_at (system_store (system_common sys)) (safe_generation (system_sip sys)) = Some data"
      and at_new: "repository_data_at (system_store (system_common sys')) (safe_generation (system_sip sys')) = Some data'"
      and member': "snapshot_id \<in> snapshots data'"
      and shards': "snapshot_shards data' snapshot_id = snapshot_shards data snapshot_id"
      and references': "snapshot_references data' snapshot_id = snapshot_references data snapshot_id" by blast
    from at at_old same have "data = root_data" by simp
    with shards' references' shards references have
      "snapshot_shards data' snapshot_id = snapshot_shards repository_data snapshot_id"
      "snapshot_references data' snapshot_id = snapshot_references repository_data snapshot_id" by simp_all
    with at_new member' show ?thesis unfolding lives_on_def by blast
  qed
qed

subsection \<open>The highest root lives on, and what lives on is restorable\<close>

lemma highest_root_lives_on:
  assumes reachable: "system_reachable sys"
    and highest: "highest_root_data
                      (system_store (system_common sys))
                      root_generation
                      repository_data"
    and member: "snapshot_id \<in> snapshots repository_data"
  shows "lives_on sys repository_data snapshot_id"
proof -
  from highest have above_empty: "empty_repo_gen < root_generation"
    and blob: "system_store (system_common sys) (Index_generation_blob root_generation)
                = Some (Repository_data_blob repository_data)"
    and none: "\<forall>above. root_generation < above
                 \<longrightarrow> system_store (system_common sys) (Index_generation_blob above) = None"
    by (simp_all add: highest_root_data_def)
  from repository_never_corrupted[OF reachable]
  obtain safe_data where safe_at: "repository_data_at (system_store (system_common sys))
                                      (safe_generation (system_sip sys)) = Some safe_data"
    by (auto simp: intact_def)
  have "safe_generation (system_sip sys) \<le> root_generation"
  proof (rule ccontr)
    assume "\<not> safe_generation (system_sip sys) \<le> root_generation"
    then have lt: "root_generation < safe_generation (system_sip sys)" by simp
    with above_empty have "safe_generation (system_sip sys) \<noteq> empty_repo_gen"
      by (simp add: empty_repo_gen_def)
    with safe_at have "system_store (system_common sys) (Index_generation_blob (safe_generation (system_sip sys))) \<noteq> None"
      by (auto simp: repository_data_at_def split: option.splits)
    with none lt show False by simp
  qed
  moreover from above_empty blob have "repository_data_at (system_store (system_common sys)) root_generation
                                         = Some repository_data"
    by (simp add: repository_data_at_def empty_repo_gen_def)
  ultimately show ?thesis using member unfolding lives_on_def by blast
qed

lemma restorable_data_same:
  assumes "restorable_data repository_store root_data snapshot_id"
    and "snapshot_id \<in> snapshots repository_data"
    and "snapshot_shards root_data snapshot_id = snapshot_shards repository_data snapshot_id"
    and "snapshot_references root_data snapshot_id = snapshot_references repository_data snapshot_id"
  shows "restorable_data repository_store repository_data snapshot_id"
  using assms by (simp add: restorable_data_def)

text \<open>
  Every root blob at or above the safe generation is intact: the safe root, and every root above it
  (a root of a write in flight or an unresolved root, which the resolution may make the safe
  generation). This is what an outside reader may find at the top of the listing.
\<close>

lemma root_at_or_above_safe_intact:
  assumes reachable: "system_reachable sys"
    and above: "safe_generation (system_sip sys) \<le> root_generation"
    and at: "repository_data_at (system_store (system_common sys)) root_generation = Some root_data"
  shows "intact (system_store (system_common sys)) root_generation"
proof (cases "root_generation = safe_generation (system_sip sys)")
  case True
  with repository_never_corrupted[OF reachable] show ?thesis by simp
next
  case False
  from system_guarantee_and_live_set[OF reachable]
  have guarantee: "system_guarantee sys" and live: "live_set sys" by blast+
  from live have register: "link_register_safe sys"
    by (simp add: live_set_def live_set_held_def live_set_base_def container_links_def)
  from False above register have gt: "generation (system_metadata (system_common sys)) < root_generation"
    by (simp add: link_register_safe_def)
  from guarantee have root_g: "root_guarantee (system_root sys) (root_view (system_common sys))"
    and clauses: "root_fault_clauses (system_root sys) (root_view (system_common sys))"
    by (simp_all add: system_guarantee_def)
  from gt above have not_empty: "root_generation \<noteq> empty_repo_gen"
    using root_g by (auto simp: root_guarantee_def generations_ordered_def root_view_def)
  with at obtain content where
    present: "system_store (system_common sys) (Index_generation_blob root_generation) = Some content"
    by (auto simp: repository_data_at_def split: option.splits)
  from root_g present have le: "root_generation \<le> pending_generation (system_metadata (system_common sys))"
    by (auto simp: root_guarantee_def roots_not_above_pending_def root_view_def)
  from clauses gt le present show ?thesis
    by (auto simp: root_fault_clauses_def unresolved_intact_def root_view_def)
qed

lemma lives_on_restorable:
  assumes reachable: "system_reachable sys"
    and lives: "lives_on sys repository_data snapshot_id"
    and member: "snapshot_id \<in> snapshots repository_data"
  shows "restorable_data (system_store (system_common sys)) repository_data snapshot_id"
proof -
  from lives obtain root_generation root_data where
    above: "safe_generation (system_sip sys) \<le> root_generation"
    and at: "repository_data_at (system_store (system_common sys)) root_generation = Some root_data"
    and root_member: "snapshot_id \<in> snapshots root_data"
    and shards: "snapshot_shards root_data snapshot_id = snapshot_shards repository_data snapshot_id"
    and references: "snapshot_references root_data snapshot_id = snapshot_references repository_data snapshot_id"
    by (auto simp: lives_on_def)
  from system_guarantee_and_live_set[OF reachable]
  have guarantee: "system_guarantee sys" and live: "live_set sys" by blast+
  from live have typed: "link_store_typed sys"
    by (simp add: live_set_def live_set_held_def live_set_base_def)
  from typed have typed': "\<forall>blob_name content. system_store (system_common sys) blob_name = Some content
                             \<longrightarrow> content_fits blob_name content"
    by (simp add: link_store_typed_def store_typed_def)
  have intact_root: "intact (system_store (system_common sys)) root_generation"
    by (rule root_at_or_above_safe_intact[OF reachable above at])
  from intact_restorable[OF intact_root at root_member typed'] at
  have "restorable_data (system_store (system_common sys)) root_data snapshot_id"
    by (auto simp: restorable_def)
  from restorable_data_same[OF this member shards references]
  show ?thesis .
qed

subsection \<open>The world: the system, the history of the listings and the reader\<close>

text \<open>
  The reader is not a participant of @{const system_step}: its steps change no shared state, so
  beside the system it is a stutter of every component. The world pairs the system with the reader
  and two ghosts derived from the states, not maintained by the rules of the system:

  \<^item> @{text world_history}: the highest root blob (generation and data) of the listing of every state
    of the execution so far. A stale listing is the listing of an earlier state, so the reader takes
    its listing from this set. The highest root of a state is never a stale root that a late landing
    created: the root of the safe generation is above it and is never removed.
  \<^item> @{text world_deleted}: every snapshot for which a delete has started in some state of the
    execution so far (@{const delete_started}). The state-based @{const delete_started} is false again
    once the delete has finished, and then the data of an older root still names the snapshot.
\<close>

record remote_world =
  world_system :: system
  world_history :: "(generation \<times> repository_data) set"
  world_deleted :: "snapshot_id set"
  world_rewritten :: "snapshot_id set"
  world_reader :: reader_local

definition state_history :: "system \<Rightarrow> (generation \<times> repository_data) set"
  where "state_history sys =
    {(root_generation, repository_data).
       highest_root_data (system_store (system_common sys)) root_generation repository_data}"

definition state_deleted :: "system \<Rightarrow> snapshot_id set"
  where "state_deleted sys = {snapshot_id. delete_started sys snapshot_id}"

text \<open>
  The snapshots whose metadata a finalize is rewriting in a state: the finalize is at the position
  where it writes the metadata blobs of the snapshot (@{const Write_snapshot_metadata}). On the file
  store a rewrite of a blob that exists is a delete and a write, so a read of the snapshot's blobs
  that overlaps it fails (the window of A9). A finalize writes a metadata blob that exists only for a
  snapshot it has run for before (the same content, @{const metadata_clear}), after a change of master.
\<close>

definition state_rewritten :: "system \<Rightarrow> snapshot_id set"
  where "state_rewritten sys =
    {snapshot_id. \<exists>results expected existing metas outstanding.
       system_finalize sys = Some (Write_snapshot_metadata
                                       snapshot_id
                                       results
                                       expected
                                       existing
                                       metas
                                       outstanding)}"

definition world_initial :: "remote_world \<Rightarrow> bool"
  where "world_initial world =
    (system_initial (world_system world)
     \<and> world_history world = state_history (world_system world)
     \<and> world_deleted world = state_deleted (world_system world)
     \<and> world_rewritten world = state_rewritten (world_system world)
     \<and> reader_initial (world_reader world))"

definition world_step :: "remote_world \<Rightarrow> remote_world \<Rightarrow> bool"
  where "world_step world world' =
    ((\<exists>participants. system_step participants (world_system world) (world_system world')
                     \<and> world_history world' = world_history world \<union> state_history (world_system world')
                     \<and> world_deleted world' = world_deleted world \<union> state_deleted (world_system world')
                     \<and> world_rewritten world' = world_rewritten world \<union> state_rewritten (world_system world')
                     \<and> world_reader world' = world_reader world)
     \<or> (world_system world' = world_system world
        \<and> world_history world' = world_history world
        \<and> world_deleted world' = world_deleted world
        \<and> world_rewritten world' = world_rewritten world
        \<and> reader_step
              (world_reader world)
              (system_store (system_common (world_system world)))
              (world_history world)
              (world_rewritten world)
              (world_reader world')))"

interpretation remote: transition_system world_initial world_step .

definition world_ok :: "remote_world \<Rightarrow> bool"
  where "world_ok world =
    (system_reachable (world_system world)
     \<and> (\<forall>snapshot_id. delete_started (world_system world) snapshot_id
            \<longrightarrow> snapshot_id \<in> world_deleted world)
     \<and> (\<forall>root_generation repository_data snapshot_id.
          (root_generation, repository_data) \<in> world_history world
          \<longrightarrow> snapshot_id \<in> snapshots repository_data
          \<longrightarrow> snapshot_id \<notin> world_deleted world
          \<longrightarrow> lives_on (world_system world) repository_data snapshot_id)
     \<and> reader_guarantee (world_reader world) (world_history world)
     \<and> (\<forall>snapshot_id. (snapshot_id, False) \<in> reader_restores (world_reader world)
            \<longrightarrow> snapshot_id \<in> world_deleted world \<or> snapshot_id \<in> world_rewritten world))"

lemma world_ok_initial:
  assumes "world_initial world" shows "world_ok world"
proof -
  from assms have initial: "system_initial (world_system world)"
    and history: "world_history world = state_history (world_system world)"
    and deleted: "world_deleted world = state_deleted (world_system world)"
    and reader: "reader_initial (world_reader world)" by (simp_all add: world_initial_def)
  from initial have reachable: "system_reachable (world_system world)"
    by (rule system.reachable_initial)
  show ?thesis
    unfolding world_ok_def
  proof (intro conjI allI impI)
    show "system_reachable (world_system world)" by fact
  next
    fix snapshot_id assume "delete_started (world_system world) snapshot_id"
    with deleted show "snapshot_id \<in> world_deleted world" by (simp add: state_deleted_def)
  next
    fix root_generation repository_data snapshot_id
    assume "(root_generation, repository_data) \<in> world_history world"
      and "snapshot_id \<in> snapshots repository_data"
    with history have "highest_root_data
                           (system_store (system_common (world_system world)))
                           root_generation
                           repository_data"
      by (simp add: state_history_def)
    from highest_root_lives_on[OF reachable this \<open>snapshot_id \<in> snapshots repository_data\<close>]
    show "lives_on (world_system world) repository_data snapshot_id" .
  next
    from reader show "reader_guarantee (world_reader world) (world_history world)"
      by (rule reader_guarantee_initial)
  next
    fix snapshot_id assume "(snapshot_id, False) \<in> reader_restores (world_reader world)"
    with reader show "snapshot_id \<in> world_deleted world \<or> snapshot_id \<in> world_rewritten world"
      by (simp add: reader_initial_def)
  qed
qed

lemma world_ok_step:
  assumes ok: "world_ok world" and step: "world_step world world'"
  shows "world_ok world'"
proof -
  from ok have reachable: "system_reachable (world_system world)"
    and started: "\<And>snapshot_id. delete_started (world_system world) snapshot_id
                    \<Longrightarrow> snapshot_id \<in> world_deleted world"
    and lives: "\<And>root_generation repository_data snapshot_id.
                  (root_generation, repository_data) \<in> world_history world
                  \<Longrightarrow> snapshot_id \<in> snapshots repository_data
                  \<Longrightarrow> snapshot_id \<notin> world_deleted world
                  \<Longrightarrow> lives_on (world_system world) repository_data snapshot_id"
    and reader: "reader_guarantee (world_reader world) (world_history world)"
    and failed: "\<And>snapshot_id. (snapshot_id, False) \<in> reader_restores (world_reader world)
                    \<Longrightarrow> snapshot_id \<in> world_deleted world \<or> snapshot_id \<in> world_rewritten world"
    by (auto simp: world_ok_def)
  from step show ?thesis unfolding world_step_def
  proof (elim disjE exE conjE)
    fix participants
    assume sys_step: "system_step participants (world_system world) (world_system world')"
      and history': "world_history world' = world_history world \<union> state_history (world_system world')"
      and deleted': "world_deleted world' = world_deleted world \<union> state_deleted (world_system world')"
      and rewritten': "world_rewritten world' = world_rewritten world \<union> state_rewritten (world_system world')"
      and reader': "world_reader world' = world_reader world"
    from sys_step have any_step: "system_any_step (world_system world) (world_system world')"
      by (auto simp: system_any_step_def)
    from system.reachable_step[OF reachable any_step]
    have reachable': "system_reachable (world_system world')" .
    show ?thesis
      unfolding world_ok_def
    proof (intro conjI allI impI)
      show "system_reachable (world_system world')" by fact
    next
      fix snapshot_id assume "delete_started (world_system world') snapshot_id"
      then show "snapshot_id \<in> world_deleted world'" by (simp add: deleted' state_deleted_def)
    next
      fix root_generation repository_data snapshot_id
      assume pair: "(root_generation, repository_data) \<in> world_history world'"
        and member: "snapshot_id \<in> snapshots repository_data"
        and not_deleted: "snapshot_id \<notin> world_deleted world'"
      from pair history' have "(root_generation, repository_data) \<in> world_history world
                               \<or> (root_generation, repository_data) \<in> state_history (world_system world')"
        by blast
      then show "lives_on (world_system world') repository_data snapshot_id"
      proof
        assume old: "(root_generation, repository_data) \<in> world_history world"
        from not_deleted deleted' have not_old: "snapshot_id \<notin> world_deleted world" by blast
        with started have not_started: "\<not> delete_started (world_system world) snapshot_id" by blast
        from lives_on_step[OF reachable reachable' sys_step lives[OF old member not_old] not_started]
        show ?thesis .
      next
        assume "(root_generation, repository_data) \<in> state_history (world_system world')"
        then have "highest_root_data
                       (system_store (system_common (world_system world')))
                       root_generation
                       repository_data"
          by (simp add: state_history_def)
        from highest_root_lives_on[OF reachable' this member]
        show ?thesis .
      qed
    next
      show "reader_guarantee (world_reader world') (world_history world')"
        using reader reader' history' by (auto intro: reader_guarantee_history)
    next
      fix snapshot_id assume "(snapshot_id, False) \<in> reader_restores (world_reader world')"
      with reader' failed show "snapshot_id \<in> world_deleted world'
                                \<or> snapshot_id \<in> world_rewritten world'"
        using deleted' rewritten' by auto
    qed
  next
    assume same: "world_system world' = world_system world"
      and history': "world_history world' = world_history world"
      and deleted': "world_deleted world' = world_deleted world"
      and rewritten': "world_rewritten world' = world_rewritten world"
      and reader_move: "reader_step
                            (world_reader world)
                            (system_store (system_common (world_system world)))
                            (world_history world)
                            (world_rewritten world)
                            (world_reader world')"
    show ?thesis
      unfolding world_ok_def
    proof (intro conjI allI impI)
      show "system_reachable (world_system world')" using reachable same by simp
    next
      fix snapshot_id assume "delete_started (world_system world') snapshot_id"
      with same deleted' started show "snapshot_id \<in> world_deleted world'" by simp
    next
      fix root_generation repository_data snapshot_id
      assume "(root_generation, repository_data) \<in> world_history world'"
        and "snapshot_id \<in> snapshots repository_data" and "snapshot_id \<notin> world_deleted world'"
      with history' deleted' same lives show "lives_on
                                                  (world_system world')
                                                  repository_data
                                                  snapshot_id"
        by simp
    next
      show "reader_guarantee (world_reader world') (world_history world')"
        using reader_step_guarantee[OF reader reader_move] history' by simp
    next
      fix snapshot_id assume failed': "(snapshot_id, False) \<in> reader_restores (world_reader world')"
      show "snapshot_id \<in> world_deleted world' \<or> snapshot_id \<in> world_rewritten world'"
      proof (cases "(snapshot_id, False) \<in> reader_restores (world_reader world)")
        case True
        with failed deleted' rewritten' show ?thesis by auto
      next
        case False
        from reader_step_restore_result[OF reader_move failed' False]
        obtain root_generation repository_data where
          data: "reader_data (world_reader world) = Some (root_generation, repository_data)"
          and member: "snapshot_id \<in> snapshots repository_data"
          and outcome: "False = restorable_data
                                    (system_store (system_common (world_system world)))
                                    repository_data
                                    snapshot_id
                        \<or> snapshot_id \<in> world_rewritten world" by blast
        from reader data have in_history: "(root_generation, repository_data) \<in> world_history world"
          by (auto simp: reader_guarantee_def)
        show ?thesis
        proof (cases "snapshot_id \<in> world_rewritten world")
          case True
          with rewritten' show ?thesis by simp
        next
          case False
          with outcome have outcome: "False = restorable_data
                                                  (system_store (system_common (world_system world)))
                                                  repository_data
                                                  snapshot_id" by blast
          show ?thesis
          proof (rule ccontr)
            assume "\<not> (snapshot_id \<in> world_deleted world' \<or> snapshot_id \<in> world_rewritten world')"
            with deleted' have "snapshot_id \<notin> world_deleted world" by simp
            from lives_on_restorable[OF reachable lives[OF in_history member this] member] outcome
            show False by simp
          qed
        qed
      qed
    qed
  qed
qed

lemma world_reachable_ok: "remote.reachable world \<Longrightarrow> world_ok world"
  by (induction rule: remote.reachable.induct) (auto intro: world_ok_initial world_ok_step)

subsection \<open>The theorems\<close>

text \<open>
  RR-G2 and RR-G4. A snapshot of the data that the reader read from the root it listed stays
  restorable until a delete of it starts: every blob that a restore of it reads, in the data it read,
  is present and complete. The generation it listed may be any highest root of an earlier state: the
  safe generation of an earlier time, or a root above it that was written and not committed (an
  unresolved root, the root of a write in flight).
\<close>

theorem remote_observed_snapshot_restorable:
  assumes "remote.reachable world"
    and "reader_data (world_reader world) = Some (root_generation, repository_data)"
    and "snapshot_id \<in> snapshots repository_data"
    and "snapshot_id \<notin> world_deleted world"
  shows "restorable_data
             (system_store (system_common (world_system world)))
             repository_data
             snapshot_id"
proof -
  from world_reachable_ok[OF assms(1)] have ok: "world_ok world" .
  then have reachable: "system_reachable (world_system world)"
    and reader: "reader_guarantee (world_reader world) (world_history world)"
    and lives: "\<And>root_generation repository_data snapshot_id.
                  (root_generation, repository_data) \<in> world_history world
                  \<Longrightarrow> snapshot_id \<in> snapshots repository_data
                  \<Longrightarrow> snapshot_id \<notin> world_deleted world
                  \<Longrightarrow> lives_on (world_system world) repository_data snapshot_id"
    by (auto simp: world_ok_def)
  from reader assms(2) have "(root_generation, repository_data) \<in> world_history world"
    by (auto simp: reader_guarantee_def)
  from lives_on_restorable[OF reachable lives[OF this assms(3,4)] assms(3)]
  show ?thesis .
qed

text \<open>
  RR-G2 for the restore the reader attempts: it fails only for a snapshot whose delete has started, or
  whose metadata a finalize has been rewriting (the window of the file store's overwrite, A9: a read
  that overlaps it fails cleanly; the snapshot is restorable again afterwards, and by
  @{thm remote_observed_snapshot_restorable} the store never loses what the rewrite replaces).
\<close>

theorem remote_restore_fails_only_after_delete_or_rewrite:
  assumes "remote.reachable world"
    and "(snapshot_id, False) \<in> reader_restores (world_reader world)"
  shows "snapshot_id \<in> world_deleted world \<or> snapshot_id \<in> world_rewritten world"
  using world_reachable_ok[OF assms(1)] assms(2) by (auto simp: world_ok_def)

text \<open>
  RP-G8 restated. Every generation an outside reader can find at the top of a listing is intact:
  the highest root of any state is at or above the safe generation, so it is the safe root or an
  uncommitted root, and its data has every blob it references present. The roots below the safe
  generation are not claimed: their data may reference blobs that a delete has removed since.
\<close>

theorem highest_root_intact:
  assumes "system_reachable sys"
    and "highest_root_data (system_store (system_common sys)) root_generation repository_data"
  shows "intact (system_store (system_common sys)) root_generation"
proof -
  from assms(2) have "empty_repo_gen < root_generation"
    and "system_store (system_common sys) (Index_generation_blob root_generation)
         = Some (Repository_data_blob repository_data)"
    by (simp_all add: highest_root_data_def)
  then have at: "repository_data_at (system_store (system_common sys)) root_generation = Some repository_data"
    by (simp add: repository_data_at_def empty_repo_gen_def)
  show ?thesis
  proof (cases "safe_generation (system_sip sys) \<le> root_generation")
    case True
    from root_at_or_above_safe_intact[OF assms(1) True at]
    show ?thesis .
  next
    case False
    from assms(2) have none: "\<forall>above. root_generation < above
                 \<longrightarrow> system_store (system_common sys) (Index_generation_blob above) = None"
      by (simp add: highest_root_data_def)
    from repository_never_corrupted[OF assms(1)]
    obtain safe_data where safe_at: "repository_data_at (system_store (system_common sys))
                                      (safe_generation (system_sip sys)) = Some safe_data"
      by (auto simp: intact_def)
    from False \<open>empty_repo_gen < root_generation\<close> have "safe_generation (system_sip sys) \<noteq> empty_repo_gen"
      by (simp add: empty_repo_gen_def)
    with safe_at have "system_store (system_common sys) (Index_generation_blob (safe_generation (system_sip sys))) \<noteq> None"
      by (auto simp: repository_data_at_def split: option.splits)
    with none False show ?thesis by simp
  qed
qed

end
