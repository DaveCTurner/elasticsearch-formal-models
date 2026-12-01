theory System_Snapshot_Safety
  imports "Snapshots.System_Sound_History"
begin

section \<open>The create use case at the system layer: a finalized snapshot is restorable and is never lost\<close>

text \<open>
  A snapshot is @{text finalized} while it is in the data at the safe generation, the data a reader
  or a restore uses; the master's safe generation moves only when the finalize or the delete that
  holds the write slot reports its commit. A delete of the snapshot has started while a deletion
  entry of the master in the state @{const Delete_started} names it, or the data of a delete whose publish
  failed (@{const system_unresolved}) lacks it: the next resolution of the root generation may adopt that
  data, and the snapshot then goes although the delete was answered with a failure (Q3, the delete is
  applied after its failure). Both are defined from the state of the system, with no history ghost.
\<close>

definition finalized :: "system \<Rightarrow> snapshot_id \<Rightarrow> bool"
  where "finalized sys snapshot_id =
    (\<exists>data. repository_data_at (system_store (system_common sys)) (safe_generation (system_sip sys)) = Some data
            \<and> snapshot_id \<in> snapshots data)"

definition delete_started :: "system \<Rightarrow> snapshot_id \<Rightarrow> bool"
  where "delete_started sys snapshot_id =
    ((\<exists>deletion \<in> set (deletions (system_sip sys)).
        deletion_state deletion = Delete_started \<and> snapshot_id \<in> deletion_snapshots deletion)
     \<or> (\<exists>repository_data \<in> system_unresolved sys. snapshot_id \<notin> snapshots repository_data))"

text \<open>
  Every blob a restore of a finalized snapshot reads is present (the statement is about the blobs, not about the success of the
  restore). The system layer needs no premise that no delete has started: the snapshot is in the
  data at the safe generation, which is intact.
\<close>

theorem created_snapshot_restorable:
  assumes "system_reachable sys" and "finalized sys snapshot_id"
  shows "restorable
             (system_store (system_common sys))
             (safe_generation (system_sip sys))
             snapshot_id"
proof -
  from assms(2) obtain data where at: "repository_data_at (system_store (system_common sys))
                                          (safe_generation (system_sip sys)) = Some data"
    and member: "snapshot_id \<in> snapshots data" by (auto simp: finalized_def)
  from system_guarantee_and_live_set[OF assms(1)] have live: "live_set sys" by blast
  then have "link_store_typed sys" by (simp add: live_set_def live_set_held_def live_set_base_def)
  then have typed: "\<forall>blob_name content. system_store (system_common sys) blob_name = Some content
                       \<longrightarrow> content_fits blob_name content"
    by (simp add: link_store_typed_def store_typed_def)
  from intact_restorable[OF repository_never_corrupted[OF assms(1)] at member typed]
  show ?thesis .
qed

subsection \<open>What a step does to the data at the safe generation\<close>

lemma safe_data_step:
  assumes reachable: "system_reachable sys" and reachable': "system_reachable sys'"
    and step: "system_step participants sys sys'"
    and at: "repository_data_at (system_store (system_common sys)) (safe_generation (system_sip sys)) = Some data"
  shows "repository_data_at (system_store (system_common sys')) (safe_generation (system_sip sys')) = Some data
         \<or> (\<exists>snapshot_id expected new_data metas entry.
               system_finalize sys = Some (Finalizer_Contract.Await_publication
                                               snapshot_id
                                               expected
                                               data
                                               new_data)
               \<and> new_data = add_snapshot snapshot_id (entry_shard_results entry) metas data
               \<and> repository_data_at (system_store (system_common sys')) (safe_generation (system_sip sys'))
                   = Some new_data)
         \<or> (\<exists>run rewrite_map new_data.
               system_delete sys = Some (Delete_Snapshots_Contract.Await_publication
                                             run
                                             rewrite_map
                                             new_data)
               \<and> data = run_old run
               \<and> new_data = remove_snapshots (run_targets run) (rewrite_updates rewrite_map) data
               \<and> repository_data_at (system_store (system_common sys')) (safe_generation (system_sip sys'))
                   = Some new_data)
         \<or> (\<exists>new_data. new_data \<in> system_unresolved sys
                       \<and> ((\<exists>snapshot_id results metas. snapshot_id \<notin> snapshots data
                                                       \<and> new_data = add_snapshot
                                                                        snapshot_id
                                                                        results
                                                                        metas
                                                                        data)
                          \<or> (\<exists>(run :: delete_run) rewrite_map. data = run_old run
                                                               \<and> new_data = remove_snapshots
                                                                                (run_targets run)
                                                                                (rewrite_updates rewrite_map)
                                                                                data))
                       \<and> repository_data_at (system_store (system_common sys')) (safe_generation (system_sip sys'))
                           = Some new_data)"
proof -
  from system_guarantee_and_live_set[OF reachable]
  have guarantee: "system_guarantee sys" and live: "live_set sys" by blast+
  from system_guarantee_and_live_set[OF reachable']
  have guarantee': "system_guarantee sys'" and live': "live_set sys'" by blast+
  from live have register: "link_register_safe sys" and old: "link_old_data sys" and data_link: "link_finalize_data sys"
    by (simp_all add: live_set_def live_set_held_def live_set_base_def container_links_def)
  from live' have register': "link_register_safe sys'"
    by (simp add: live_set_def live_set_held_def live_set_base_def container_links_def)
  from guarantee' have root_guarantee': "root_guarantee (system_root sys') (root_view (system_common sys'))"
    by (simp add: system_guarantee_def)
  from system_step_copy_cases[OF step] show ?thesis
  proof (elim disjE)
    assume same: "repository_shard_generations (system_sip sys') = repository_shard_generations (system_sip sys)
                  \<and> safe_generation (system_sip sys') = safe_generation (system_sip sys)"
    from register register' same have gen_eq: "generation (system_metadata (system_common sys'))
                                                 = generation (system_metadata (system_common sys))"
      by (simp add: link_register_safe_def)
    from at register have "register_data sys = Some data" by (simp add: register_data_def link_register_safe_def)
    from register_data_kept[OF guarantee root_guarantee' step gen_eq this] register' same
    show ?thesis by (simp add: register_data_def link_register_safe_def)
  next
    assume "\<exists>snapshot_id sip_after.
               sip_step
                   (system_sip sys)
                   (Some (Receive_finalize_response (Finalize_failed snapshot_id)))
                   sip_after
               \<and> (\<exists>position. system_finalize sys = Some position
                             \<and> \<not> finalize_position_emitting position)
               \<and> system_sip sys' = sip_after
               \<and> system_handed sys' = system_handed sys \<union> failed_finalize_handed (system_sip sys) snapshot_id"
    then obtain snapshot_id sip_after where
      sip: "sip_step
                (system_sip sys)
                (Some (Receive_finalize_response (Finalize_failed snapshot_id)))
                sip_after"
      and sipeq: "system_sip sys' = sip_after" by blast
    from sip_step_finalize_failed_copy[OF sip] sipeq
    have same: "safe_generation (system_sip sys') = safe_generation (system_sip sys)" by auto
    from register register' same have gen_eq: "generation (system_metadata (system_common sys'))
                                                 = generation (system_metadata (system_common sys))"
      by (simp add: link_register_safe_def)
    from at register have "register_data sys = Some data" by (simp add: register_data_def link_register_safe_def)
    from register_data_kept[OF guarantee root_guarantee' step gen_eq this] register' same
    show ?thesis by (simp add: register_data_def link_register_safe_def)
  next
    assume "\<exists>snapshot_id reported expected existing new_data finalize_after sip_after.
               sip_step
                   (system_sip sys)
                   (Some (Receive_finalize_response (Finalize_done snapshot_id reported)))
                   sip_after
               \<and> system_finalize sys = Some (Finalizer_Contract.Await_publication
                                                 snapshot_id
                                                 expected
                                                 existing
                                                 new_data)
               \<and> \<not> root_failing_operation (root_operation (system_root sys))
               \<and> finalizer_step
                     (system_finalize sys)
                     (finalize_view (system_common sys))
                     (Some (Root_published (Published reported)))
                     finalize_after
                     (finalize_view (system_common sys))
               \<and> system_store (system_common sys') = system_store (system_common sys)
               \<and> system_sip sys' = sip_after"
    then obtain snapshot_id reported expected existing new_data finalize_after sip_after where
      sip: "sip_step
                (system_sip sys)
                (Some (Receive_finalize_response (Finalize_done snapshot_id reported)))
                sip_after"
      and pos: "system_finalize sys = Some (Finalizer_Contract.Await_publication
                                                snapshot_id
                                                expected
                                                existing
                                                new_data)"
      and fin: "finalizer_step
                    (system_finalize sys)
                    (finalize_view (system_common sys))
                    (Some (Root_published (Published reported)))
                    finalize_after
                    (finalize_view (system_common sys))"
      and settled: "\<not> root_failing_operation (root_operation (system_root sys))"
      and store: "system_store (system_common sys') = system_store (system_common sys)"
      and sipeq: "system_sip sys' = sip_after" by blast
    from finalizer_step_shape[OF fin] pos
    have rec: "empty_repo_gen < reported
               \<and> system_store (system_common sys) (Index_generation_blob reported) = Some (Repository_data_blob new_data)"
      by (auto simp: finalize_view_def)
    from sip_step_finalize_done[OF sip] have safe: "safe_generation sip_after = reported" .
    from link_old_data_awaiting[OF old settled, unfolded old_data_awaiting_def] pos
    have "register_data sys = Some existing" by auto
    then have "repository_data_at (system_store (system_common sys)) (safe_generation (system_sip sys)) = Some existing"
      using register by (simp add: register_data_def link_register_safe_def)
    with at have existing: "existing = data" by simp
    from link_finalize_data_await[OF data_link pos]
    obtain entry metas where
      new_data: "new_data = add_snapshot snapshot_id (entry_shard_results entry) metas existing"
      by (auto simp: finalize_data_from_entry_def)
    from store sipeq safe rec have "repository_data_at (system_store (system_common sys')) (safe_generation (system_sip sys'))
                                     = Some new_data" by (simp add: repository_data_at_def)
    with pos new_data existing show ?thesis by blast
  next
    assume "\<exists>reported run rewrite_map new_data sip_after.
               sip_step
                   (system_sip sys)
                   (Some (Receive_delete_published reported (delete_done_shard_generations new_data)))
                   sip_after
               \<and> system_delete sys = Some (Delete_Snapshots_Contract.Await_publication
                                               run
                                               rewrite_map
                                               new_data)
               \<and> \<not> root_failing_operation (root_operation (system_root sys))
               \<and> empty_repo_gen < reported
               \<and> system_store (system_common sys) (Index_generation_blob reported) = Some (Repository_data_blob new_data)
               \<and> system_store (system_common sys') = system_store (system_common sys)
               \<and> system_sip sys' = sip_after"
    then obtain reported run rewrite_map new_data sip_after where
      sip: "sip_step
                (system_sip sys)
                (Some (Receive_delete_published reported (delete_done_shard_generations new_data)))
                sip_after"
      and pos: "system_delete sys = Some (Delete_Snapshots_Contract.Await_publication
                                              run
                                              rewrite_map
                                              new_data)"
      and settled: "\<not> root_failing_operation (root_operation (system_root sys))"
      and above: "empty_repo_gen < reported"
      and blob: "system_store (system_common sys) (Index_generation_blob reported) = Some (Repository_data_blob new_data)"
      and store: "system_store (system_common sys') = system_store (system_common sys)"
      and sipeq: "system_sip sys' = sip_after" by blast
    from sip_step_delete_published_copy[OF sip] have safe: "safe_generation sip_after = reported" by simp
    from guarantee have "delete_guarantee (system_delete sys) (delete_view (system_common sys))"
      by (simp add: system_guarantee_def)
    from delete_guarantee_position[OF this pos]
    have built: "new_data
                 = remove_snapshots (run_targets run) (rewrite_updates rewrite_map) (run_old run)"
      by (auto simp only: delete_position_ok.simps delete_view_def delete_shared.simps)
    from link_old_data_awaiting[OF old settled, unfolded old_data_awaiting_def] pos
    have "register_data sys = Some (run_old run)" by auto
    then have "repository_data_at (system_store (system_common sys)) (safe_generation (system_sip sys)) = Some (run_old run)"
      using register by (simp add: register_data_def link_register_safe_def)
    with at have old_data: "data = run_old run" by simp
    from store sipeq safe above blob have "repository_data_at (system_store (system_common sys')) (safe_generation (system_sip sys'))
                                     = Some new_data" by (simp add: repository_data_at_def)
    with pos built old_data show ?thesis by blast
  next
    assume "\<exists>candidate repository_data root_after shared_after sip_after.
               root_fault_step
                   (system_root sys)
                   (root_view (system_common sys))
                   (Some (Root_resolved candidate repository_data))
                   root_after
                   shared_after
               \<and> sip_step (system_sip sys) (Some (Receive_root_resolved candidate)) sip_after
               \<and> system_sip sys' = sip_after
               \<and> system_root sys' = root_after
               \<and> system_common sys' = root_inject shared_after (system_common sys)
               \<and> system_store (system_common sys') = system_store (system_common sys)
               \<and> system_handed sys' = system_handed sys \<union> adopted_handed (system_sip sys) repository_data"
    then obtain candidate adopted root_after shared_after sip_after where
      rstep: "root_fault_step
                  (system_root sys)
                  (root_view (system_common sys))
                  (Some (Root_resolved candidate adopted))
                  root_after
                  shared_after"
      and sip: "sip_step (system_sip sys) (Some (Receive_root_resolved candidate)) sip_after"
      and sipeq: "system_sip sys' = sip_after"
      and common: "system_common sys' = root_inject shared_after (system_common sys)"
      by blast
    from live have unresolved: "link_unresolved sys" by (simp add: live_set_def)
    then have roots: "link_unresolved_roots sys" and shape: "link_unresolved_shape sys"
      by (simp_all add: link_unresolved_def)
    from adoption_register[OF guarantee roots rstep common]
    have reg: "register_data sys' = Some adopted" and adopt: "adoptable_data sys adopted"
      and gen: "generation (system_metadata (system_common sys')) = candidate" by simp_all
    from sip_step_root_resolved[OF sip] sipeq have safe': "safe_generation (system_sip sys') = candidate" by simp
    from reg gen safe' have at': "repository_data_at (system_store (system_common sys'))
                                    (safe_generation (system_sip sys')) = Some adopted"
      by (simp add: register_data_def)
    from at register have reg_old: "register_data sys = Some data"
      by (simp add: register_data_def link_register_safe_def)
    from adopt[unfolded adoptable_data_def] show ?thesis
    proof
      assume "register_data sys = Some adopted"
      with reg_old at' show ?thesis by simp
    next
      assume member: "adopted \<in> system_unresolved sys"
      note sh = shape[unfolded link_unresolved_shape_def, rule_format, OF member reg_old]
      show ?thesis
        by (rule disjI2, rule disjI2, rule disjI2, rule exI[of _ adopted], intro conjI member sh at')
    qed
  qed
qed

lemma delete_await_not_started:
  assumes live: "live_set sys"
    and pos: "system_delete sys = Some (Delete_Snapshots_Contract.Await_publication
                                            run
                                            rewrite_map
                                            new_data)"
    and "\<not> delete_started sys snapshot_id"
  shows "snapshot_id \<notin> run_targets run"
proof -
  from live have "link_delete_targets sys"
    by (simp add: live_set_def live_set_held_def live_set_base_def container_links_def)
  with pos obtain deletion where "deletion \<in> set (deletions (system_sip sys))"
    "deletion_state deletion = Delete_started" "run_targets run \<subseteq> deletion_snapshots deletion"
    by (auto simp: link_delete_targets_def)
  with assms(3) show ?thesis by (auto simp: delete_started_def)
qed

text \<open>
  A finalized snapshot stays finalized in every step, until a delete of it starts: a finalize adds a snapshot, a delete removes only the snapshots of a
  started deletion.
\<close>

theorem finalized_stays:
  assumes "system_reachable sys" and "system_reachable sys'" and "system_step participants sys sys'"
    and "finalized sys snapshot_id" and "\<not> delete_started sys snapshot_id"
  shows "finalized sys' snapshot_id"
proof -
  from assms(4) obtain data where at: "repository_data_at (system_store (system_common sys))
                                          (safe_generation (system_sip sys)) = Some data"
    and member: "snapshot_id \<in> snapshots data" by (auto simp: finalized_def)
  from system_guarantee_and_live_set[OF assms(1)] have live: "live_set sys" by blast
  from safe_data_step[OF assms(1,2,3) at] show ?thesis
  proof (elim disjE)
    assume "repository_data_at (system_store (system_common sys')) (safe_generation (system_sip sys')) = Some data"
    with member show ?thesis by (auto simp: finalized_def)
  next
    assume "\<exists>snapshot_id expected new_data metas entry.
               system_finalize sys = Some (Finalizer_Contract.Await_publication
                                               snapshot_id
                                               expected
                                               data
                                               new_data)
               \<and> new_data = add_snapshot snapshot_id (entry_shard_results entry) metas data
               \<and> repository_data_at (system_store (system_common sys')) (safe_generation (system_sip sys')) = Some new_data"
    then obtain other expected new_data metas entry where
      "new_data = add_snapshot other (entry_shard_results entry) metas data"
      "repository_data_at (system_store (system_common sys')) (safe_generation (system_sip sys')) = Some new_data" by blast
    with member show ?thesis by (auto simp: finalized_def add_snapshot_def)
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
    from delete_await_not_started[OF live pos assms(5)] member built at'
    show ?thesis
      by (auto simp: finalized_def)
  next
    assume "\<exists>new_data. new_data \<in> system_unresolved sys
                       \<and> ((\<exists>snapshot_id results metas. snapshot_id \<notin> snapshots data
                                                       \<and> new_data = add_snapshot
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
      and at': "repository_data_at (system_store (system_common sys')) (safe_generation (system_sip sys')) = Some new_data"
      by blast
    from assms(5) member_new have "snapshot_id \<in> snapshots new_data" by (auto simp: delete_started_def)
    with at' show ?thesis by (auto simp: finalized_def)
  qed
qed

text \<open>
  No lost update: a root generation blob that a step writes holds data that contains every snapshot
  that is finalized when it is written, unless a delete of it has started (the statement is about the write itself, and
  @{thm finalized_stays} gives the rest).
  A writer building on stale data would drop a finalized snapshot while every blob still looked intact.
\<close>

theorem no_lost_updates:
  assumes reachable: "system_reachable sys" and step: "system_step participants sys sys'"
    and "finalized sys snapshot_id" and "\<not> delete_started sys snapshot_id"
    and "system_store (system_common sys) (Index_generation_blob root_generation) = None"
    and "system_store (system_common sys') (Index_generation_blob root_generation) = Some (Repository_data_blob written)"
  shows "snapshot_id \<in> snapshots written
         \<or> ((root_generation, written) \<in> root_inflight (system_root sys)
            \<and> root_generation \<le> generation (system_metadata (system_common sys)))"
proof -
  from assms(3) obtain data where at: "repository_data_at (system_store (system_common sys))
                                          (safe_generation (system_sip sys)) = Some data"
    and member: "snapshot_id \<in> snapshots data" by (auto simp: finalized_def)
  from system_guarantee_and_live_set[OF reachable]
  have guarantee: "system_guarantee sys" and live: "live_set sys" by blast+
  from live have root_data: "link_root_data sys" and old: "link_old_data sys" and register: "link_register_safe sys"
    by (simp_all add: live_set_def live_set_held_def live_set_base_def container_links_def)
  from live have unresolved: "link_unresolved sys" by (simp add: live_set_def live_set_held_def)
  then have roots: "link_unresolved_roots sys" by (simp add: link_unresolved_def)
  have register_data_eq: "register_data sys = Some data"
    using at register by (simp add: register_data_def link_register_safe_def)
  have awaiting_ok: "old_data_awaiting sys \<Longrightarrow> awaiting_data sys written \<Longrightarrow> snapshot_id \<in> snapshots written"
  proof -
    assume oda: "old_data_awaiting sys" and "awaiting_data sys written"
    then consider
      (finalize) snapshot_id' expected existing where
        "system_finalize sys = Some (Finalizer_Contract.Await_publication
                                         snapshot_id'
                                         expected
                                         existing
                                         written)"
      | (delete) run rewrite_map where
        "system_delete sys = Some (Delete_Snapshots_Contract.Await_publication
                                       run
                                       rewrite_map
                                       written)"
      unfolding awaiting_data_def by blast
    then show ?thesis
    proof cases
      case finalize
      from oda finalize have "register_data sys = Some existing" by (auto simp: old_data_awaiting_def)
      with register_data_eq have existing: "existing = data" by simp
      from guarantee have "finalizer_guarantee (system_finalize sys) (finalize_view (system_common sys))"
        by (simp add: system_guarantee_def)
      from finalizer_guarantee_position[OF this finalize]
      have "keeps_snapshots existing written" by simp
      with member existing show ?thesis by (auto simp: keeps_snapshots_def)
    next
      case delete
      from oda delete have "register_data sys = Some (run_old run)" by (auto simp: old_data_awaiting_def)
      with register_data_eq have old_data: "run_old run = data" by simp
      from guarantee have "delete_guarantee (system_delete sys) (delete_view (system_common sys))"
        by (simp add: system_guarantee_def)
      from delete_guarantee_position[OF this delete]
      have built: "written
                   = remove_snapshots (run_targets run) (rewrite_updates rewrite_map) (run_old run)"
        by (auto simp only: delete_position_ok.simps delete_view_def delete_shared.simps)
      from delete_await_not_started[OF live delete assms(4)] member built old_data
      show ?thesis by auto
    qed
  qed
  from system_step_root_blob_written[OF guarantee step assms(5,6)]
  show ?thesis
  proof (elim disjE)
    assume "\<exists>operation data'. root_operation (system_root sys) = Some operation
                              \<and> root_write_data operation = Some data'
                              \<and> Repository_data_blob written = Repository_data_blob data'"
    then obtain operation where operation: "root_operation (system_root sys) = Some operation"
      and written': "root_write_data operation = Some written" by auto
    from operation written' have settled: "\<not> root_failing_operation (root_operation (system_root sys))"
      by (cases operation) (auto simp: root_failing_operation_def root_failing_write_def)
    from root_data[unfolded link_root_data_def, rule_format, OF operation written']
    have "awaiting_data sys written" by (auto simp: awaiting_data_def)
    from awaiting_ok[OF link_old_data_awaiting[OF old settled] this]
    show ?thesis by simp
  next
    assume "\<exists>data'. Repository_data_blob written = Repository_data_blob data'
                    \<and> repository_data_at (system_store (system_common sys))
                         (generation (system_metadata (system_common sys))) = Some data'"
    then obtain data' where same: "written = data'"
      and at': "repository_data_at (system_store (system_common sys))
                  (generation (system_metadata (system_common sys))) = Some data'" by auto
    from register have "generation (system_metadata (system_common sys)) = safe_generation (system_sip sys)"
      by (simp add: link_register_safe_def)
    with at' at have "data' = data" by simp
    with same member show ?thesis by simp
  next
    assume "\<exists>data'. Repository_data_blob written = Repository_data_blob data'
                    \<and> (root_generation, data') \<in> root_inflight (system_root sys)"
    then have flight: "(root_generation, written) \<in> root_inflight (system_root sys)" by auto
    show ?thesis
    proof (cases "root_generation \<le> generation (system_metadata (system_common sys))")
      case True
      with flight show ?thesis by simp
    next
      case False
      then have gt: "generation (system_metadata (system_common sys)) < root_generation" by simp
      from roots[unfolded link_unresolved_roots_def] flight gt
      have "adoptable_data sys written
            \<or> (root_writing_operation (root_operation (system_root sys)) \<and> awaiting_data sys written)"
        by blast
      then show ?thesis
      proof
        assume "adoptable_data sys written"
        then have "register_data sys = Some written \<or> written \<in> system_unresolved sys"
          by (simp add: adoptable_data_def)
        then show ?thesis
        proof
          assume "register_data sys = Some written"
          with register_data_eq member show ?thesis by simp
        next
          assume "written \<in> system_unresolved sys"
          with assms(4) show ?thesis by (auto simp: delete_started_def)
        qed
      next
        assume aw: "root_writing_operation (root_operation (system_root sys))
                    \<and> awaiting_data sys written"
        have oda: "old_data_awaiting sys"
        proof (cases "root_failing_operation (root_operation (system_root sys))")
          case True
          from roots[unfolded link_unresolved_roots_def]
          have r4: "root_failing_operation (root_operation (system_root sys))
                \<longrightarrow> generation (system_metadata (system_common sys))
                      < pending_generation (system_metadata (system_common sys))
                \<longrightarrow> old_data_awaiting sys" by blast
          from guarantee have "inflight_roots_below (system_root sys) (root_view (system_common sys))"
            by (simp add: system_guarantee_def root_fault_clauses_def root_inflight_ok_def)
          with flight have "root_generation \<le> pending_generation (system_metadata (system_common sys))"
            unfolding inflight_roots_below_def root_view_def by auto
          with gt have "generation (system_metadata (system_common sys))
                        < pending_generation (system_metadata (system_common sys))" by simp
          with r4 True show ?thesis by blast
        next
          case False
          from link_old_data_awaiting[OF old False]
          show ?thesis .
        qed
        from awaiting_ok[OF oda] aw show ?thesis by simp
      qed
    qed
  qed
qed


section \<open>The root blobs of a snapshot are absent when its finalize starts, unless a dropped finalize wrote them\<close>

text \<open>
  The last guard of @{const finalize_start} that the state implies (FN-R3, the id is fresh) is that the root
  @{text "snap-"} and @{text "meta-"} blobs of the snapshot are clear (@{const metadata_clear}: absent, or
  holding the content the finalizer writes). When the finalizer is idle and the master offers the finalize of a
  snapshot it has an entry for, each such blob is absent, or it is an orphan of a finalize that a change of
  master dropped (@{const link_store}: such a blob of a snapshot with an entry belongs to a finalize that holds
  the snapshot or to an orphan). That an orphan holds the complete content, not a partial blob, is the
  reason for the guard of the finalize start in the step rule (a failed write reports its failure and removes
  the entry in the same step, so a snapshot with an entry has no partial metadata blob); the model takes it as
  the guard, it does not prove it from the state.
\<close>

theorem finalize_start_blobs_absent:
  assumes reachable: "system_reachable sys" and idle: "system_finalize sys = None"
    and "sip_step
             (system_sip sys)
             (Some (Send_finalize_request (Finalize_start snapshot_id expected request_results)))
             sip_after"
  shows "\<forall>blob_name \<in> {Snapshot_info_blob snapshot_id, Global_metadata_blob snapshot_id}.
           system_store (system_common sys) blob_name = None \<or> blob_name \<in> system_orphans sys"
proof -
  from system_guarantee_and_live_set[OF reachable]
  have live: "live_set sys" by blast
  from live have store: "link_store sys"
    by (simp add: live_set_def live_set_held_def live_set_base_def snapshot_links_def)
  from sip_step_send_finalize_entry[OF assms(3)] obtain entry where
    "entry \<in> set (entries (system_sip sys))" "snapshot entry = snapshot_id" by blast
  then have "snapshot_id \<in> entry_snapshots (system_sip sys)" by (auto simp: entry_snapshots_def)
  with store idle show ?thesis by (auto simp: link_store_def metadata_held_def orphans_held_def)
qed

end
