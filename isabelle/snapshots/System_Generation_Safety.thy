theory System_Generation_Safety
  imports "Elasticsearch_Snapshots.System_Restore_Safety"
begin

section \<open>The generations are ordered, the safe generation never decreases, and a finalized snapshot is immutable\<close>

text \<open>
  Use-case theorems about the repository generations over the system: the safe generation is never
  the corrupted sentinel and never above the pending generation, it never decreases, and a finalized
  snapshot keeps its shards and its blobs. Each is proved from the unconditional closure.
\<close>

subsection \<open>The order of the generations\<close>

text \<open>
  The safe generation is never the corrupted sentinel, so the corruption detector of the Java
  (@{text markRepoCorrupted}) never fires, and the pending generation is never below it (RP-G5).
\<close>

theorem generations_ordered:
  assumes "system_reachable sys"
  shows "generation (system_metadata (system_common sys)) \<noteq> corrupted_repo_gen"
    and "generation (system_metadata (system_common sys)) \<le> pending_generation (system_metadata (system_common sys))"
proof -
  from system_guarantee_and_live_set[OF assms] have "system_guarantee sys" by blast
  then have "generations_ordered (system_metadata (system_common sys))"
    by (simp add: system_guarantee_def root_guarantee_def root_view_def)
  then show "generation (system_metadata (system_common sys)) \<noteq> corrupted_repo_gen"
    and "generation (system_metadata (system_common sys)) \<le> pending_generation (system_metadata (system_common sys))"
    by (auto simp: generations_ordered_def empty_repo_gen_def corrupted_repo_gen_def)
qed

text \<open>
  Over any run of steps from a reachable state, the safe generation never decreases.
\<close>

theorem safe_generation_never_decreases:
  assumes "system_reachable sys" and "system_any_step\<^sup>*\<^sup>* sys sys'"
  shows "safe_generation (system_sip sys) \<le> safe_generation (system_sip sys')"
  using assms(2,1)
proof (induction rule: rtranclp_induct)
  case base
  then show ?case by simp
next
  case (step middle last)
  from step(4,1) have "system_reachable middle"
    using rtranclp_induct[of system_any_step sys middle "system_reachable"] system.reachable_step by blast
  from step(2) obtain participants where "system_step participants middle last"
    by (auto simp: system_any_step_def)
  from generation_monotonic[OF \<open>system_reachable middle\<close> this] step(3,4)
  show ?case by simp
qed

subsection \<open>A finalized snapshot is immutable while no delete of it has started\<close>

text \<open>
  In a step of the system, a snapshot that is finalized and has no delete started stays finalized
  with the same shards and the same references (a finalize adds another snapshot and keeps the others, a delete keeps every snapshot it does not
  target).
\<close>

theorem finalized_snapshot_shards_immutable:
  assumes reachable: "system_reachable sys" and reachable': "system_reachable sys'"
    and step: "system_step participants sys sys'"
    and "finalized sys snapshot_id" and "\<not> delete_started sys snapshot_id"
  shows "\<exists>data data'.
           repository_data_at (system_store (system_common sys)) (safe_generation (system_sip sys)) = Some data
           \<and> repository_data_at (system_store (system_common sys')) (safe_generation (system_sip sys')) = Some data'
           \<and> snapshot_id \<in> snapshots data'
           \<and> snapshot_shards data' snapshot_id = snapshot_shards data snapshot_id
           \<and> snapshot_references data' snapshot_id = snapshot_references data snapshot_id"
proof -
  from assms(4) obtain data where at: "repository_data_at (system_store (system_common sys))
                                          (safe_generation (system_sip sys)) = Some data"
    and member: "snapshot_id \<in> snapshots data" by (auto simp: finalized_def)
  from system_guarantee_and_live_set[OF reachable]
  have live: "live_set sys" by blast
  from live have data_link: "link_finalize_data sys"
    by (simp add: live_set_def live_set_held_def live_set_base_def container_links_def)
  from safe_data_step[OF reachable reachable' step at]
  show ?thesis
  proof (elim disjE)
    assume "repository_data_at (system_store (system_common sys')) (safe_generation (system_sip sys')) = Some data"
    with at member show ?thesis by blast
  next
    assume "\<exists>snapshot_id expected new_data metas entry.
               system_finalize sys = Some (Finalizer_Contract.Await_publication
                                               snapshot_id
                                               expected
                                               data
                                               new_data)
               \<and> new_data = finalize_add_snapshot snapshot_id (entry_shard_results entry) metas data
               \<and> repository_data_at (system_store (system_common sys')) (safe_generation (system_sip sys')) = Some new_data"
    then obtain other expected new_data metas entry where pos: "system_finalize sys = Some (Finalizer_Contract.Await_publication
                                                                                                other
                                                                                                expected
                                                                                                data
                                                                                                new_data)"
      and built: "new_data = finalize_add_snapshot other (entry_shard_results entry) metas data"
      and at': "repository_data_at (system_store (system_common sys')) (safe_generation (system_sip sys')) = Some new_data"
      by blast
    show ?thesis
    proof (cases "other \<in> snapshots data")
      case True
      with built have "new_data = data" by (simp add: finalize_add_snapshot_def)
      with at at' member show ?thesis by auto
    next
      case False
      with built have built': "new_data = add_snapshot other (entry_shard_results entry) metas data"
        by (simp add: finalize_add_snapshot_def)
      from False member have different: "other \<noteq> snapshot_id" by blast
      with at at' built' member show ?thesis
        by (auto simp: add_snapshot_def snapshot_references_def)
    qed
  next
    assume "\<exists>run rewrite_map new_data.
               system_delete sys = Some (Delete_Snapshots_Contract.Await_publication
                                             run
                                             rewrite_map
                                             new_data)
               \<and> data = run_old run
               \<and> new_data = remove_snapshots (run_targets run) (rewrite_updates rewrite_map) data
               \<and> repository_data_at (system_store (system_common sys')) (safe_generation (system_sip sys')) = Some new_data"
    then obtain run rewrite_map new_data where pos: "system_delete sys = Some (Delete_Snapshots_Contract.Await_publication
                                                                                   run
                                                                                   rewrite_map
                                                                                   new_data)"
      and built: "new_data = remove_snapshots (run_targets run) (rewrite_updates rewrite_map) data"
      and at': "repository_data_at (system_store (system_common sys')) (safe_generation (system_sip sys')) = Some new_data"
      by blast
    from delete_await_not_started[OF live pos assms(5)]
    have kept: "snapshot_id \<notin> run_targets run" .
    have shards: "snapshot_shards new_data snapshot_id = snapshot_shards data snapshot_id"
      using kept by (simp add: built remove_snapshots_def)
    have references: "snapshot_references new_data snapshot_id = snapshot_references data snapshot_id"
      using snapshot_references_remove_snapshots[OF kept] by (simp add: built)
    from at at' member kept built shards references
    show ?thesis by simp
  next
    assume "\<exists>new_data. new_data \<in> system_unresolved sys
                       \<and> ((\<exists>snapshot_id results metas. new_data = finalize_add_snapshot
                                                                      snapshot_id
                                                                      results
                                                                      metas
                                                                      data)
                          \<or> (\<exists>(run :: delete_run) rewrite_map. data = run_old run
                                                               \<and> new_data = remove_snapshots
                                                                                (run_targets run)
                                                                                (rewrite_updates rewrite_map)
                                                                                data))
                       \<and> repository_data_at (system_store (system_common sys')) (safe_generation (system_sip sys')) = Some new_data"
    then obtain new_data where member_new: "new_data \<in> system_unresolved sys"
      and shape: "(\<exists>other results metas. new_data = finalize_add_snapshot other results metas data)
                  \<or> (\<exists>(run :: delete_run) rewrite_map. data = run_old run
                                                       \<and> new_data = remove_snapshots
                                                                        (run_targets run)
                                                                        (rewrite_updates rewrite_map)
                                                                        data)"
      and at': "repository_data_at (system_store (system_common sys')) (safe_generation (system_sip sys')) = Some new_data"
      by blast
    from assms(5) member_new have kept_member: "snapshot_id \<in> snapshots new_data" by (auto simp: delete_started_def)
    from shape show ?thesis
    proof
      assume "\<exists>other results metas. new_data = finalize_add_snapshot other results metas data"
      then obtain other results metas where built: "new_data
                                                    = finalize_add_snapshot other results metas data"
        by blast
      show ?thesis
      proof (cases "other \<in> snapshots data")
        case True
        with built have "new_data = data" by (simp add: finalize_add_snapshot_def)
        with at at' member show ?thesis by auto
      next
        case False
        with built have built': "new_data = add_snapshot other results metas data"
          by (simp add: finalize_add_snapshot_def)
        from False member have different: "other \<noteq> snapshot_id" by blast
        with at at' built' member show ?thesis
          by (auto simp: add_snapshot_def snapshot_references_def)
      qed
    next
      assume "\<exists>(run :: delete_run) rewrite_map. data = run_old run
                                                \<and> new_data = remove_snapshots
                                                                 (run_targets run)
                                                                 (rewrite_updates rewrite_map)
                                                                 data"
      then obtain run rewrite_map where built: "new_data = remove_snapshots
                                                               (run_targets (run :: delete_run))
                                                               (rewrite_updates rewrite_map)
                                                               data"
        by blast
      from kept_member built have kept: "snapshot_id \<notin> run_targets run" by (simp add: remove_snapshots_def)
      have shards: "snapshot_shards new_data snapshot_id = snapshot_shards data snapshot_id"
        using kept by (simp add: built remove_snapshots_def)
      have references: "snapshot_references new_data snapshot_id = snapshot_references data snapshot_id"
        using snapshot_references_remove_snapshots[OF kept] by (simp add: built)
      from at at' member kept_member built shards references
      show ?thesis by simp
    qed
  qed
qed


text \<open>
  The blobs a finalized snapshot names (@{const snapshot_blobs}: its root and index metadata blobs, its
  shard-level @{text "snap-"} blobs and the data blobs those list) are present, and the protected set keeps them against every removal
  (@{thm removal_keeps_safe_data_blobs}).
\<close>

theorem finalized_snapshot_blobs_present:
  assumes "system_reachable sys"
    and "repository_data_at (system_store (system_common sys)) (safe_generation (system_sip sys)) = Some data"
    and "snapshot_id \<in> snapshots data"
  shows "snapshot_blobs (system_store (system_common sys)) data snapshot_id
         \<subseteq> present_blobs (system_store (system_common sys))"
proof -
  from repository_never_corrupted[OF assms(1)] assms(2)
  have "reachable_blobs (system_store (system_common sys)) data \<subseteq> present_blobs (system_store (system_common sys))"
    by (auto simp: intact_def)
  moreover have "snapshot_blobs (system_store (system_common sys)) data snapshot_id
                   \<subseteq> reachable_blobs (system_store (system_common sys)) data"
    unfolding snapshot_blobs_def reachable_blobs_def
    by (rule blob_closure_mono) (use assms(3) in \<open>auto simp: referenced_blobs_def\<close>)
  ultimately show ?thesis by blast
qed

text \<open>
  No step changes a blob a finalized snapshot names, while the snapshot is in the data at the safe
  generation (for one step; a removal
  takes only blobs the protected set does not cover, and that set covers the data at the safe
  generation).
\<close>

theorem finalized_snapshot_blobs_never_change:
  assumes "system_reachable sys" and "system_step participants sys sys'"
    and "repository_data_at (system_store (system_common sys)) (safe_generation (system_sip sys)) = Some data"
    and "snapshot_id \<in> snapshots data"
    and "blob_name \<in> snapshot_blobs (system_store (system_common sys)) data snapshot_id"
  shows "system_store (system_common sys') blob_name = system_store (system_common sys) blob_name"
proof -
  from assms(1,3,4) have "snapshot_blobs (system_store (system_common sys)) data snapshot_id
                   \<subseteq> reachable_blobs (system_store (system_common sys)) data"
    unfolding snapshot_blobs_def reachable_blobs_def
    by (intro blob_closure_mono) (auto simp: referenced_blobs_def)
  with assms(5) have "blob_name \<in> reachable_blobs (system_store (system_common sys)) data" by blast
  from removal_keeps_safe_data_blobs[OF assms(1,2,3) this]
  show ?thesis .
qed

end
