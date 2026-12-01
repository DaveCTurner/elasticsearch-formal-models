theory System_Repository_View
  imports System_Remote_Reader Repository_View
begin

section \<open>The repository object's view beside the system\<close>

subsection \<open>The world: the system, the roots it has had, and one view\<close>

text \<open>
  The view is local state of one node's repository object. It is not a participant of
  @{const system_step}: its steps change no shared state and the steps of the system change nothing
  in it, so beside the system each is a stutter of the other (as for the remote reader). The world
  adds one ghost, derived from the states and not maintained by the rules of the system:
  @{text view_roots}, the root blobs (generation and data) of every state of the execution so far.
  The view never holds data that is not in this set (it is never ahead of the store).
\<close>

record view_world =
  view_system :: system
  view_roots :: "(generation \<times> repository_data) set"
  view_local :: repository_view

definition state_roots :: "system \<Rightarrow> (generation \<times> repository_data) set"
  where "state_roots sys =
    {(root_generation, repository_data).
       repository_data_at (system_store (system_common sys)) root_generation = Some repository_data}"

definition view_register :: "view_world \<Rightarrow> repository_metadata"
  where "view_register world = system_metadata (system_common (view_system world))"

definition view_world_initial :: "view_world \<Rightarrow> bool"
  where "view_world_initial world =
    (system_initial (view_system world)
     \<and> view_roots world = state_roots (view_system world)
     \<and> view_local world = view_start (view_register world) (view_read_only (view_local world)))"

definition view_world_step :: "view_world \<Rightarrow> view_world \<Rightarrow> bool"
  where "view_world_step world world' =
    ((\<exists>participants. system_step participants (view_system world) (view_system world')
                     \<and> view_roots world' = view_roots world \<union> state_roots (view_system world')
                     \<and> view_local world' = view_local world)
     \<or> (view_system world' = view_system world
        \<and> view_roots world' = view_roots world
        \<and> view_step
              (view_register world)
              (system_store (system_common (view_system world)))
              (view_local world)
              (view_local world')))"

interpretation view: transition_system view_world_initial view_world_step .

subsection \<open>What stays true of the roots\<close>

text \<open>
  A root seen earlier whose generation is at or above the safe generation is still there with the
  same data: a root at or above the safe generation is protected and never overwritten
  (@{thm root_data_stays}), and the safe generation only grows.
\<close>

definition roots_consistent ::
  "system \<Rightarrow> (generation \<times> repository_data) set \<Rightarrow> bool"
  where "roots_consistent sys roots =
    (\<forall>root_generation repository_data. (root_generation, repository_data) \<in> roots
       \<longrightarrow> safe_generation (system_sip sys) \<le> root_generation
       \<longrightarrow> repository_data_at (system_store (system_common sys)) root_generation
             = Some repository_data)"

definition view_world_ok :: "view_world \<Rightarrow> bool"
  where "view_world_ok world =
    (system_reachable (view_system world)
     \<and> state_roots (view_system world) \<subseteq> view_roots world
     \<and> roots_consistent (view_system world) (view_roots world)
     \<and> (\<forall>cached_generation cached.
          view_cache (view_local world) = Some (cached_generation, cached)
          \<longrightarrow> (cached_generation, cached) \<in> view_roots world))"

lemma view_world_ok_initial:
  assumes "view_world_initial world" shows "view_world_ok world"
proof -
  from assms have initial: "system_initial (view_system world)"
    and roots: "view_roots world = state_roots (view_system world)"
    and local: "view_local world = view_start (view_register world) (view_read_only (view_local world))"
    by (simp_all add: view_world_initial_def)
  from initial have reachable: "system_reachable (view_system world)"
    by (rule system.reachable_initial)
  show ?thesis
    unfolding view_world_ok_def
  proof (intro conjI allI impI)
    show "system_reachable (view_system world)" by fact
  next
    show "state_roots (view_system world) \<subseteq> view_roots world" using roots by simp
  next
    show "roots_consistent (view_system world) (view_roots world)"
      using roots by (auto simp: roots_consistent_def state_roots_def)
  next
    fix cached_generation cached
    assume cached: "view_cache (view_local world) = Some (cached_generation, cached)"
    from arg_cong[where f = view_cache, OF local] have "view_cache (view_local world) = None"
      by (simp add: view_start_def)
    with cached show "(cached_generation, cached) \<in> view_roots world" by simp
  qed
qed

lemma view_world_ok_system_step:
  assumes ok: "view_world_ok world"
    and step: "system_step participants (view_system world) sys'"
  shows "roots_consistent sys' (view_roots world \<union> state_roots sys')"
proof -
  let ?sys = "view_system world"
  from ok have reachable: "system_reachable ?sys"
    and consistent: "roots_consistent ?sys (view_roots world)"
    by (simp_all add: view_world_ok_def)
  from system_guarantee_and_live_set[OF reachable]
  have guarantee: "system_guarantee ?sys" by blast
  from system_step_safe_generation[OF guarantee step]
  have grows: "safe_generation (system_sip ?sys) \<le> safe_generation (system_sip sys')" .
  show ?thesis
    unfolding roots_consistent_def
  proof (intro allI impI)
    fix root_generation repository_data
    assume member: "(root_generation, repository_data) \<in> view_roots world \<union> state_roots sys'"
      and above: "safe_generation (system_sip sys') \<le> root_generation"
    from member show "repository_data_at (system_store (system_common sys')) root_generation
                        = Some repository_data"
    proof
      assume old: "(root_generation, repository_data) \<in> view_roots world"
      from consistent old grows above
      have at: "repository_data_at (system_store (system_common ?sys)) root_generation
                  = Some repository_data"
        by (auto simp: roots_consistent_def)
      from root_data_stays[OF reachable step _ at] grows above
      show ?thesis by simp
    next
      assume "(root_generation, repository_data) \<in> state_roots sys'"
      then show ?thesis by (simp add: state_roots_def)
    qed
  qed
qed

lemma view_world_ok_step:
  assumes ok: "view_world_ok world" and step: "view_world_step world world'"
  shows "view_world_ok world'"
proof -
  from ok have reachable: "system_reachable (view_system world)"
    and covers: "state_roots (view_system world) \<subseteq> view_roots world"
    and cache: "\<And>cached_generation cached.
                  view_cache (view_local world) = Some (cached_generation, cached)
                  \<Longrightarrow> (cached_generation, cached) \<in> view_roots world"
    by (auto simp: view_world_ok_def)
  from step show ?thesis unfolding view_world_step_def
  proof (elim disjE exE conjE)
    fix participants
    assume sys_step: "system_step participants (view_system world) (view_system world')"
      and roots': "view_roots world' = view_roots world \<union> state_roots (view_system world')"
      and local': "view_local world' = view_local world"
    from sys_step have any_step: "system_any_step (view_system world) (view_system world')"
      by (auto simp: system_any_step_def)
    from system.reachable_step[OF reachable any_step]
    have reachable': "system_reachable (view_system world')" .
    from view_world_ok_system_step[OF ok sys_step] roots'
    have consistent': "roots_consistent (view_system world') (view_roots world')" by simp
    show ?thesis
      unfolding view_world_ok_def
    proof (intro conjI allI impI)
      show "system_reachable (view_system world')" by fact
    next
      show "state_roots (view_system world') \<subseteq> view_roots world'" using roots' by blast
    next
      show "roots_consistent (view_system world') (view_roots world')" by fact
    next
      fix cached_generation cached
      assume "view_cache (view_local world') = Some (cached_generation, cached)"
      with local' roots' cache show "(cached_generation, cached) \<in> view_roots world'" by auto
    qed
  next
    assume same: "view_system world' = view_system world"
      and roots': "view_roots world' = view_roots world"
      and move: "view_step
                     (view_register world)
                     (system_store (system_common (view_system world)))
                     (view_local world)
                     (view_local world')"
    show ?thesis
      unfolding view_world_ok_def
    proof (intro conjI allI impI)
      show "system_reachable (view_system world')" using reachable same by simp
    next
      show "state_roots (view_system world') \<subseteq> view_roots world'" using covers same roots' by simp
    next
      show "roots_consistent (view_system world') (view_roots world')"
        using ok same roots' by (simp add: view_world_ok_def)
    next
      fix cached_generation cached
      assume cached': "view_cache (view_local world') = Some (cached_generation, cached)"
      from move show "(cached_generation, cached) \<in> view_roots world'"
        unfolding view_step_def
      proof (elim disjE)
        assume "view_apply_metadata (view_register world) (view_local world) (view_local world')"
        with cached' cache roots' show ?thesis by (auto simp: view_apply_metadata_def)
      next
        assume "view_apply_generation (view_local world) (view_local world')"
        with cached' cache roots' show ?thesis
          by (auto simp: view_apply_generation_def split: if_splits)
      next
        assume "view_load
                    (system_store (system_common (view_system world)))
                    (view_local world)
                    (view_local world')"
        then obtain load_generation loaded where
          reads: "view_reads
                      (system_store (system_common (view_system world)))
                      (view_local world)
                      load_generation
                      loaded"
          and eq: "view_local world' = (view_local world)
                      \<lparr>
                        view_known_generation := load_generation,
                        view_cache            := view_cache_after
                                                     (view_cache (view_local world))
                                                     load_generation
                                                     loaded
                      \<rparr>"
          by (auto simp: view_load_def)
        have fresh: "(load_generation, loaded) \<in> view_roots world"
        proof (cases "view_best_effort (view_local world)")
          case True
          with reads covers show ?thesis by (auto simp: view_reads_def state_roots_def)
        next
          case False
          with reads covers cache show ?thesis
            by (auto simp: view_reads_def state_roots_def)
        qed
        from cached' eq have "view_cache_after
                                  (view_cache (view_local world))
                                  load_generation
                                  loaded
                              =
                               Some (cached_generation, cached)" by simp
        with fresh cache roots' show ?thesis
          by (auto simp: view_cache_after_def split: option.splits if_splits)
      next
        assume "view_reset_after_failed_load
                    (system_store (system_common (view_system world)))
                    (view_local world)
                    (view_local world')"
        with cached' cache roots' show ?thesis by (auto simp: view_reset_after_failed_load_def)
      next
        assume "view_restart (view_register world) (view_local world) (view_local world')"
        with cached' show ?thesis by (simp add: view_restart_def view_start_def)
      qed
    qed
  qed
qed

lemma view_world_ok_reachable:
  assumes "view.reachable world" shows "view_world_ok world"
  using assms
  by (induction rule: view.reachable.induct)
     (auto intro: view_world_ok_initial view_world_ok_step)

subsection \<open>What a read returns\<close>

text \<open>
  Whatever the view returns is the data of a root blob that was present in some state: the view is
  never ahead of the store, in normal and in best-effort mode, from the cache and from a load.
\<close>

lemma view_read_is_root:
  assumes reachable: "view.reachable world"
    and reads: "view_reads
                    (system_store (system_common (view_system world)))
                    (view_local world)
                    read_generation
                    read_data"
  shows "(read_generation, read_data) \<in> view_roots world"
proof -
  from view_world_ok_reachable[OF reachable] have ok: "view_world_ok world" .
  then have covers: "state_roots (view_system world) \<subseteq> view_roots world"
    and cache: "\<And>cached_generation cached.
                  view_cache (view_local world) = Some (cached_generation, cached)
                  \<Longrightarrow> (cached_generation, cached) \<in> view_roots world"
    by (auto simp: view_world_ok_def)
  show ?thesis
  proof (cases "view_best_effort (view_local world)")
    case True
    with reads covers show ?thesis by (auto simp: view_reads_def state_roots_def)
  next
    case False
    with reads covers cache show ?thesis by (auto simp: view_reads_def state_roots_def)
  qed
qed

text \<open>
  The data of a read at the register's generation is the data of the safe generation (A25). The
  register's generation is the safe generation in every state (@{const link_register_safe}), the
  root of the safe generation is never changed, and the cache holds only data that a root blob had.
  So the staleness of a view is only ever a lower generation: a view whose generation equals the
  register's generation holds the safe data, whether it came from the cache or from a load.
\<close>

theorem view_read_at_register_is_safe_data:
  assumes reachable: "view.reachable world"
    and reads: "view_reads
                    (system_store (system_common (view_system world)))
                    (view_local world)
                    read_generation
                    read_data"
    and at_register: "read_generation = generation (view_register world)"
  shows "repository_data_at (system_store (system_common (view_system world)))
           (safe_generation (system_sip (view_system world))) = Some read_data"
proof -
  from view_world_ok_reachable[OF reachable] have ok: "view_world_ok world" .
  then have reachable_system: "system_reachable (view_system world)"
    and consistent: "roots_consistent (view_system world) (view_roots world)"
    by (simp_all add: view_world_ok_def)
  from system_guarantee_and_live_set[OF reachable_system]
  have live: "live_set (view_system world)" by blast
  then have register: "link_register_safe (view_system world)"
    by (simp add: live_set_def live_set_held_def live_set_base_def container_links_def)
  from register at_register
  have safe: "read_generation = safe_generation (system_sip (view_system world))"
    by (simp add: link_register_safe_def view_register_def)
  from view_read_is_root[OF reachable reads] consistent safe
  show ?thesis by (auto simp: roots_consistent_def)
qed

subsection \<open>The create (A11, A25)\<close>

text \<open>
  The create task captures the repository's metadata and then its data
  (@{text "SnapshotsService.submitCreateSnapshotTask"}, 358-386) and runs only if the register still
  equals the captured metadata (@{text "SnapshotTaskExecutor.execute"}, 2075). The check of the
  generation of the data against the generation of the captured metadata is the maintainer's fix of
  JAVA-12 (assumption A25); without it the data can be one generation behind the register
  (@{text updateState} assigns the metadata before the tracked generation).
\<close>

definition create_task_checks ::
  "repository_metadata \<Rightarrow> repository_metadata \<Rightarrow> generation \<Rightarrow> bool"
  where "create_task_checks captured register data_generation =
    (captured = register \<and> data_generation = generation captured)"

text \<open>
  A create whose indices are resolved against the data that the view returned (an index of that data
  keeps its id, an index of an entry in flight keeps its id, any other index has a fresh id, A3 for
  index ids) satisfies @{const create_indices_ok} when its task passed both checks.
\<close>

theorem view_create_indices_ok:
  assumes reachable: "view.reachable world"
    and reads: "view_reads
                    (system_store (system_common (view_system world)))
                    (view_local world)
                    read_generation
                    read_data"
    and checks: "create_task_checks captured (view_register world) read_generation"
    and resolved: "\<forall>index \<in> event_indices event.
                     index \<in> data_indices read_data
                     \<or> index \<in> entry_indices (system_sip (view_system world))
                     \<or> index \<notin> system_minted_indices (view_system world)"
  shows "create_indices_ok (view_system world) event"
proof -
  from checks have at_register: "read_generation = generation (view_register world)"
    by (simp add: create_task_checks_def)
  from view_read_at_register_is_safe_data[OF reachable reads at_register]
  have safe: "safe_data_indices (system_store (system_common (view_system world)))
                (safe_generation (system_sip (view_system world))) = data_indices read_data"
    by (simp add: safe_data_indices_def)
  with resolved show ?thesis by (simp add: create_indices_ok_def)
qed

subsection \<open>The finalize, the delete and the restore start\<close>

text \<open>
  The finalize and the delete read the view when they have no data of their own
  (@{text "SnapshotsService.beginFinalizeSnapshot, beginDeleteSnapshots"}, 2840-2892) and their
  commit task fails unless the register's generation is the generation they read
  (@{text "BlobStoreRepository.java:3228"}). So a finalize that goes on read the data of the safe
  generation (the theorem above), and the guard of @{const finalize_read_existing_data} is implied
  for the view as for the safe data. A read below the register's generation writes a root that is
  never committed: the model's failed root write (with its resolution), not a new case.
\<close>

theorem view_finalize_guard_implied:
  assumes reachable: "view.reachable world"
    and reads: "view_reads
                    (system_store (system_common (view_system world)))
                    (view_local world)
                    read_generation
                    read_data"
    and at_register: "read_generation = generation (view_register world)"
    and position: "system_finalize (view_system world)
                     = Some (Read_existing_data snapshot_id results read_generation)"
    and member: "snapshot_id \<in> snapshots read_data"
  shows "results_listed read_data results"
proof -
  let ?sys = "view_system world"
  from view_world_ok_reachable[OF reachable] have reachable_system: "system_reachable ?sys"
    by (simp add: view_world_ok_def)
  note facts = agree_facts[OF reachable_system]
  from data_agreement_reachable[OF reachable_system]
  have listed: "agree_listed ?sys"
    by (simp add: data_agreement_def)
  from view_read_at_register_is_safe_data[OF reachable reads at_register]
  have "repository_data_at (system_store (system_common ?sys))
          (safe_generation (system_sip ?sys)) = Some read_data" .
  moreover from system_guarantee_and_live_set[OF reachable_system]
  have "link_register_safe ?sys"
    by (simp add: live_set_def live_set_held_def live_set_base_def container_links_def)
  ultimately have "repository_data_at (system_store (system_common ?sys)) read_generation
                     = Some read_data"
    using at_register by (simp add: link_register_safe_def view_register_def)
  then have play: "read_data \<in> data_play ?sys" by (auto simp: data_play_def)
  from facts(6)[unfolded link_finalize_results_def, rule_format, OF position]
  obtain entry where "entry \<in> set (entries (system_sip ?sys))" "snapshot entry = snapshot_id"
    "entry_shard_results entry = results"
    by (auto simp: finalize_position_results_def)
  with listed play member show ?thesis by (auto simp: agree_listed_def)
qed

text \<open>
  The restore start reads the view on the restoring node (@{text "RestoreService.java:402"}) and
  nothing compares the generation it read with the register when the restore is recorded. The
  task's check @{const restore_task_checks} (A26, the fix of JAVA-9) says that the data of the restore
  is the safe data and that no write is in flight (A13). The view gives the first half exactly when
  the generation it returned is the register's, which the unfixed Java does not check; the second
  half is the register itself.
\<close>

theorem view_restore_start_safe:
  assumes reachable: "view.reachable world"
    and reads: "view_reads
                    (system_store (system_common (view_system world)))
                    (view_local world)
                    read_generation
                    read_data"
    and at_register: "read_generation = generation (view_register world)"
    and clean: "pending_generation (view_register world) = generation (view_register world)"
  shows "repository_data_at (system_store (system_common (view_system world)))
           (safe_generation (system_sip (view_system world))) = Some read_data
         \<and> pending_generation (system_metadata (system_common (view_system world)))
           = generation (system_metadata (system_common (view_system world)))"
  using view_read_at_register_is_safe_data[OF reachable reads at_register] clean
  by (simp add: view_register_def)

end
