theory Repositories_Headline
  imports Repositories_Service
begin

section \<open>The headline theorems for a world of repositories\<close>

text \<open>
  Isolation (A7 as a theorem of the product): a step of one repository changes only that repository's
  system, hence only its own blob container (@{thm repositories_step_physical_other}). Each headline
  theorem about one repository then holds in every repository of every reachable world, by the
  lifting lemma @{thm repositories_reachable_local} and one instantiation per theorem. What is
  assumed of the object store is the layout hypothesis @{const container_paths_disjoint}.
\<close>

subsection \<open>Worlds of systems\<close>

abbreviation repositories_system_reachable :: "(project_repo \<Rightarrow> system) \<Rightarrow> bool"
  where "repositories_system_reachable \<equiv> repositories_reachable system_initial system_any_step"

lemma repositories_system_reachable_local:
  "repositories_system_reachable world \<Longrightarrow> system_reachable (world key)"
  by (rule repositories_reachable_local)

text \<open>
  A full-cluster restart is a joint step of every repository: each repository's system takes its own
  restart (@{const system_restart}, a step of the system) and the cluster's other state is not
  involved. It is therefore a finite sequence of single steps of single repositories
  (@{thm joint_step_rtranclp}), and every world it reaches is a reachable world of the independent
  product.
\<close>

theorem repositories_restart_reachable:
  assumes "repositories_system_reachable world"
    and "finite {key. world' key \<noteq> world key}"
    and "\<forall>key. world' key = world key \<or> restarted (world key) (world' key)"
  shows "repositories_system_reachable world'"
proof -
  have "repositories_joint_step system_any_step world world'"
    unfolding repositories_joint_step_def
  proof (intro conjI allI)
    show "finite {key. world' key \<noteq> world key}" using assms(2) .
  next
    fix key
    from assms(3)[rule_format, of key] zombie_restart_step[of "world key" "world' key"]
    show "world' key = world key \<or> system_any_step (world key) (world' key)"
      unfolding system_any_step_def by blast
  qed
  from repositories_reachable_rtranclp[OF assms(1) joint_step_rtranclp[OF this]]
  show ?thesis .
qed

theorem repositories_isolation:
  assumes "repositories_step system_any_step world world'"
  shows "\<exists>key_moved. system_any_step (world key_moved) (world' key_moved)
                     \<and> (\<forall>key_other. key_other \<noteq> key_moved \<longrightarrow> world' key_other = world key_other)
                     \<and> (\<forall>key_other. key_other \<noteq> key_moved
                          \<longrightarrow> physical_blob world' key_other = physical_blob world key_other)"
  using repositories_step_frame[OF assms] by (auto simp: physical_blob_def)

theorem repositories_guarantee_holds:
  assumes "repositories_system_reachable world"
  shows "system_guarantee (world key)"
  using system_guarantee_holds_unconditional[OF repositories_system_reachable_local[OF assms]] .

theorem repositories_never_corrupted:
  assumes "repositories_system_reachable world"
  shows "intact (system_store (system_common (world key))) (safe_generation (system_sip (world key)))"
  using repository_never_corrupted[OF repositories_system_reachable_local[OF assms]] .

theorem repositories_written_before_referenced:
  assumes "repositories_system_reachable world"
  shows "\<exists>repository_data.
           repository_data_at (system_store (system_common (world key)))
               (safe_generation (system_sip (world key))) = Some repository_data
           \<and> (\<forall>blob_name \<in> reachable_blobs (system_store (system_common (world key))) repository_data.
                \<exists>content. system_store (system_common (world key)) blob_name = Some content
                          \<and> content \<noteq> Partial_blob_content)"
  using written_before_referenced[OF repositories_system_reachable_local[OF assms]] .

theorem repositories_complete_blobs_stay:
  assumes "repositories_system_reachable world" and "system_step participants (world key) sys'"
    and "blob_name \<in> present_blobs (system_store (system_common (world key)))"
  shows "blob_name \<in> present_blobs (system_store (system_common sys'))
         \<or> system_store (system_common sys') blob_name = None"
  using complete_blobs_stay[OF repositories_system_reachable_local[OF assms(1)] assms(2,3)] .

theorem repositories_created_snapshot_restorable:
  assumes "repositories_system_reachable world" and "finalized (world key) snapshot_id"
  shows "restorable
             (system_store (system_common (world key)))
             (safe_generation (system_sip (world key)))
             snapshot_id"
  using created_snapshot_restorable[OF repositories_system_reachable_local[OF assms(1)] assms(2)] .

theorem repositories_index_blobs_write_once:
  assumes "repositories_system_reachable world"
  shows "\<not> root_index_blob_written_twice (system_root (world key))"
    and "\<not> overwrote_blob (system_common (world key))"
  using index_blobs_write_once[OF repositories_system_reachable_local[OF assms]] by blast+

theorem repositories_delete_is_all_or_nothing:
  assumes "repositories_system_reachable world" and "delete_started (world key) snapshot_id"
  shows "\<not> finalized (world key) snapshot_id
         \<or> restorable
               (system_store (system_common (world key)))
               (safe_generation (system_sip (world key)))
               snapshot_id"
  using delete_is_all_or_nothing[OF repositories_system_reachable_local[OF assms(1)] assms(2)] .

theorem repositories_no_lost_updates:
  assumes "repositories_system_reachable world" and "system_step participants (world key) sys'"
    and "finalized (world key) snapshot_id" and "\<not> delete_started (world key) snapshot_id"
    and "system_store (system_common (world key)) (Index_generation_blob root_generation) = None"
    and "system_store (system_common sys') (Index_generation_blob root_generation)
           = Some (Repository_data_blob written)"
  shows "snapshot_id \<in> snapshots written
         \<or> ((root_generation, written) \<in> root_inflight (system_root (world key))
            \<and> root_generation \<le> generation (system_metadata (system_common (world key))))"
  using no_lost_updates[OF repositories_system_reachable_local[OF assms(1)] assms(2-6)] .

theorem repositories_generation_monotonic:
  assumes "repositories_system_reachable world" and "system_step participants (world key) sys'"
  shows "safe_generation (system_sip (world key)) \<le> safe_generation (system_sip sys')"
  using generation_monotonic[OF repositories_system_reachable_local[OF assms(1)] assms(2)] .

theorem repositories_scheduling_exclusion:
  assumes "repositories_system_reachable world"
  shows "at_most_one_active_shard_snapshot (world key)" and "no_delete_overlap (world key)"
    and "cleanup_exclusive (world key)" and "at_most_one_root_writer (world key)"
  using scheduling_exclusion[OF repositories_system_reachable_local[OF assms]] by blast+

theorem repositories_cleanup_list_unreferenced:
  assumes "repositories_system_reachable world" and "repository_cleanup_ready (world key) old"
    and "repository_cleanup_removals
             (system_store (system_common (world key)))
             old
             (safe_generation (system_sip (world key)))
             (held_indices (system_sip (world key)))
         =
          (blobs, containers)"
  shows "blobs \<inter> reachable_blobs (system_store (system_common (world key))) old = {}"
  using repository_cleanup_list_unreferenced[OF repositories_system_reachable_local[OF assms(1)]
      assms(2,3)] .

theorem repositories_cleanup_containers_unprotected:
  assumes "repositories_system_reachable world" and "repository_cleanup_ready (world key) old"
    and "repository_cleanup_removals
             (system_store (system_common (world key)))
             old
             (safe_generation (system_sip (world key)))
             (held_indices (system_sip (world key)))
         =
          (blobs, containers)"
    and "index \<in> containers" and "blob_index blob_name = Some index"
  shows "blob_name \<notin> system_protected (removal_shared_of (world key))"
  using repository_cleanup_containers_unprotected[OF repositories_system_reachable_local[OF assms(1)]
      assms(2-5)] .

theorem repositories_cleanup_list_keeps_restore_snapshot_blobs:
  assumes "repositories_system_reachable world" and "repository_cleanup_ready (world key) old"
    and "repository_cleanup_removals
             (system_store (system_common (world key)))
             old
             (safe_generation (system_sip (world key)))
             (held_indices (system_sip (world key)))
         =
          (blobs, containers)"
    and "restore_runs (system_restore (world key)) restore_key = Some run"
  shows "Snapshot_info_blob (restore_run_snapshot run) \<notin> blobs"
    and "Global_metadata_blob (restore_run_snapshot run) \<notin> blobs"
  using repository_cleanup_list_keeps_restore_snapshot_blobs[OF
      repositories_system_reachable_local[OF assms(1)] assms(2-4)] by blast+

theorem repositories_restore_started_no_missing_object:
  assumes "repositories_system_reachable world"
    and "restore_runs (system_restore (world key)) restore_key = Some run"
    and "blob_name \<in> restore_run_next_reads run"
  shows "system_store (system_common (world key)) blob_name \<noteq> None"
  using restore_started_no_missing_object[OF repositories_system_reachable_local[OF assms(1)] assms(2,3)] .

theorem repositories_restore_shards_only_after_task_check:
  assumes "system_step participants (world key) sys'"
    and "restore_runs (system_restore sys') restore_key = Some run"
    and "restore_runs (system_restore (world key)) restore_key = None"
  shows "repository_data_at (system_store (system_common (world key))) (safe_generation (system_sip (world key)))
           = Some (restore_run_data run)
         \<and> pending_generation (system_metadata (system_common (world key)))
             = generation (system_metadata (system_common (world key)))
         \<and> restore_run_snapshot run \<in> snapshots (restore_run_data run)"
  using restore_shards_only_after_task_check[OF assms] .

theorem repositories_restore_task_check_restorable:
  assumes "repositories_system_reachable world"
    and "repository_data_at (system_store (system_common (world key)))
           (safe_generation (system_sip (world key))) = Some data"
    and "snapshot_id \<in> snapshots data"
  shows "restorable_data (system_store (system_common (world key))) data snapshot_id"
  using restore_task_check_restorable[OF repositories_system_reachable_local[OF assms(1)] assms(2,3)] .

theorem repositories_cleanup_keeps_restorable_blobs:
  assumes "repositories_system_reachable world" and "system_step participants (world key) sys'"
    and "repository_data_at (system_store (system_common (world key)))
           (safe_generation (system_sip (world key))) = Some data"
    and "blob_name \<in> reachable_blobs (system_store (system_common (world key))) data"
  shows "system_store (system_common sys') blob_name = system_store (system_common (world key)) blob_name"
  using repository_cleanup_keeps_restorable_blobs[OF repositories_system_reachable_local[OF assms(1)]
      assms(2-4)] .

text \<open>
  The joint execution, in which the master change and the departure of a node move every repository
  at once, reaches only worlds of the independent product, so every theorem above holds for it.
\<close>

theorem repositories_joint_never_corrupted:
  assumes "repositories_joint_reachable
               system_initial
               system_any_step
               (world :: project_repo \<Rightarrow> system)"
  shows "intact (system_store (system_common (world key))) (safe_generation (system_sip (world key)))"
proof -
  from joint_reachable_independent[OF assms] have "repositories_system_reachable world" .
  from repositories_never_corrupted[OF this] show ?thesis .
qed

subsection \<open>Worlds with zombie masters\<close>

abbreviation repositories_zombie_reachable :: "(project_repo \<Rightarrow> zombie_world) \<Rightarrow> bool"
  where "repositories_zombie_reachable \<equiv> repositories_reachable zombie_initial zombie_step"

lemma repositories_zombie_reachable_local:
  "repositories_zombie_reachable world \<Longrightarrow> zombie.reachable (world key)"
  by (rule repositories_reachable_local)

theorem repositories_zombie_never_corrupted:
  assumes "repositories_zombie_reachable world"
  shows "intact (system_store (system_common (System_Zombies.world_system (world key))))
           (safe_generation (system_sip (System_Zombies.world_system (world key))))"
  using zombie_repository_never_corrupted[OF repositories_zombie_reachable_local[OF assms]] .

theorem repositories_zombie_created_snapshot_restorable:
  assumes "repositories_zombie_reachable world"
    and "finalized (System_Zombies.world_system (world key)) snapshot_id"
  shows "restorable
             (system_store (system_common (System_Zombies.world_system (world key))))
             (safe_generation (system_sip (System_Zombies.world_system (world key))))
             snapshot_id"
  using zombie_created_snapshot_restorable[OF repositories_zombie_reachable_local[OF assms(1)]
      assms(2)] .

theorem repositories_zombie_delete_is_all_or_nothing:
  assumes "repositories_zombie_reachable world"
    and "delete_started (System_Zombies.world_system (world key)) snapshot_id"
  shows "\<not> finalized (System_Zombies.world_system (world key)) snapshot_id
         \<or> restorable
               (system_store (system_common (System_Zombies.world_system (world key))))
               (safe_generation (system_sip (System_Zombies.world_system (world key))))
               snapshot_id"
  using zombie_delete_is_all_or_nothing[OF repositories_zombie_reachable_local[OF assms(1)]
      assms(2)] .

theorem repositories_zombie_no_lost_updates:
  assumes "repositories_zombie_reachable world" and "zombie_step (world key) world'"
    and "System_Zombies.world_system world' \<noteq> System_Zombies.world_system (world key)"
    and "finalized (System_Zombies.world_system (world key)) snapshot_id"
    and "\<not> delete_started (System_Zombies.world_system (world key)) snapshot_id"
    and "system_store (system_common (System_Zombies.world_system (world key)))
           (Index_generation_blob root_generation) = None"
    and "system_store (system_common (System_Zombies.world_system world'))
           (Index_generation_blob root_generation) = Some (Repository_data_blob written)"
  shows "snapshot_id \<in> snapshots written
         \<or> ((root_generation, written)
              \<in> root_inflight (system_root (System_Zombies.world_system (world key)))
            \<and> root_generation
                \<le> generation (system_metadata (system_common (System_Zombies.world_system (world key)))))"
  using zombie_no_lost_updates[OF repositories_zombie_reachable_local[OF assms(1)] assms(2-7)] .

theorem repositories_zombie_index_blobs_write_once:
  assumes "repositories_zombie_reachable world"
  shows "\<not> root_index_blob_written_twice (system_root (System_Zombies.world_system (world key)))"
    and "\<not> overwrote_blob (system_common (System_Zombies.world_system (world key)))"
  using zombie_index_blobs_write_once[OF repositories_zombie_reachable_local[OF assms]] by blast+

theorem repositories_zombie_scheduling_exclusion:
  assumes "repositories_zombie_reachable world"
  shows "at_most_one_active_shard_snapshot (System_Zombies.world_system (world key))"
    and "no_delete_overlap (System_Zombies.world_system (world key))"
    and "cleanup_exclusive (System_Zombies.world_system (world key))"
    and "at_most_one_root_writer (System_Zombies.world_system (world key))"
  using zombie_scheduling_exclusion[OF repositories_zombie_reachable_local[OF assms]] by blast+

theorem repositories_zombie_generation_monotonic:
  assumes "repositories_zombie_reachable world" and "zombie_step (world key) world'"
  shows "safe_generation (system_sip (System_Zombies.world_system (world key)))
           \<le> safe_generation (system_sip (System_Zombies.world_system world'))"
  using zombie_generation_monotonic[OF repositories_zombie_reachable_local[OF assms(1)] assms(2)] .

theorem repositories_zombie_removal_removes_only_unprotected:
  assumes "repositories_zombie_reachable world" and "zombie_step (world key) world'"
    and "system_store (system_common (System_Zombies.world_system (world key))) blob_name \<noteq> None"
    and "system_store (system_common (System_Zombies.world_system world')) blob_name = None"
  shows "\<exists>participants.
           system_step
               participants
               (System_Zombies.world_system (world key))
               (System_Zombies.world_system world')
           \<and> Removal_component \<in> participants
           \<and> blob_name \<notin> system_protected (removal_shared_of (System_Zombies.world_system (world key)))"
  using zombie_removal_removes_only_unprotected[OF repositories_zombie_reachable_local[OF assms(1)]
      assms(2-4)] .

theorem repositories_zombie_blobs_immutable:
  assumes "repositories_zombie_reachable world" and "zombie_step (world key) world'"
    and "system_store (system_common (System_Zombies.world_system (world key))) blob_name = Some content"
  shows "system_store (system_common (System_Zombies.world_system world')) blob_name = Some content
         \<or> system_store (system_common (System_Zombies.world_system world')) blob_name = None"
  using zombie_blobs_immutable[OF repositories_zombie_reachable_local[OF assms(1)] assms(2,3)] .

subsection \<open>Worlds with a remote reader\<close>

text \<open>
  The remote reader of a repository is a read-only registration of that repository's container by
  another cluster. Its world is the system, the history of the listings and the reader, so the
  product has one reader per repository it observes.
\<close>

abbreviation repositories_remote_reachable :: "(project_repo \<Rightarrow> remote_world) \<Rightarrow> bool"
  where "repositories_remote_reachable \<equiv> repositories_reachable world_initial world_step"

lemma repositories_remote_reachable_local:
  "repositories_remote_reachable world \<Longrightarrow> remote.reachable (world key)"
  by (rule repositories_reachable_local)

theorem repositories_remote_observed_snapshot_restorable:
  assumes "repositories_remote_reachable world"
    and "reader_data (world_reader (world key)) = Some (root_generation, repository_data)"
    and "snapshot_id \<in> snapshots repository_data"
    and "snapshot_id \<notin> world_deleted (world key)"
  shows "restorable_data
             (system_store (system_common (System_Remote_Reader.world_system (world key))))
             repository_data
             snapshot_id"
  using remote_observed_snapshot_restorable[OF repositories_remote_reachable_local[OF assms(1)]
      assms(2-4)] .

theorem repositories_remote_restore_fails_only_after_delete_or_rewrite:
  assumes "repositories_remote_reachable world"
    and "(snapshot_id, False) \<in> reader_restores (world_reader (world key))"
  shows "snapshot_id \<in> world_deleted (world key) \<or> snapshot_id \<in> world_rewritten (world key)"
  using remote_restore_fails_only_after_delete_or_rewrite[OF
      repositories_remote_reachable_local[OF assms(1)] assms(2)] .

theorem repositories_remote_highest_root_intact:
  assumes "repositories_remote_reachable world"
    and "highest_root_data
             (system_store (system_common (System_Remote_Reader.world_system (world key))))
             root_generation
             repository_data"
  shows "intact
           (system_store (system_common (System_Remote_Reader.world_system (world key))))
           root_generation"
proof -
  from world_reachable_ok[OF repositories_remote_reachable_local[OF assms(1)]]
  have "system_reachable (System_Remote_Reader.world_system (world key))"
    by (simp add: world_ok_def)
  from highest_root_intact[OF this assms(2)] show ?thesis .
qed

end
