theory System_Delete_Safety
  imports "System_Snapshot_Safety"
begin

section \<open>The delete use case at the system layer: all or nothing, and shared blobs stay\<close>

text \<open>
  A delete publishes one new root generation whose data is @{const remove_snapshots} of the data it
  read (DC-G5), and removes blobs only afterwards, through the removal tails, and only blobs no
  footprint protects (DC-G2, DC-G6). The theorems here say what that means for the snapshots: in the
  one generation a reader uses, a snapshot a delete has started on is either absent or restorable,
  a snapshot leaves the data only by a started delete and only in the one step that publishes the
  data without it, no other snapshot is touched, and no removal removes a blob the data at the safe
  generation (or the data a root write in flight is about to publish) reaches.
\<close>

subsection \<open>All or nothing\<close>

text \<open>
  After a delete of a snapshot has started, including one whose outcome the master never learned,
  the snapshot is, in the data at the safe generation (the only generation a reader uses), either
  absent or fully restorable. The statement is the one of the README; it holds because the data at
  the safe generation is intact in every reachable state, whatever the delete has done to the blobs.
\<close>

theorem delete_is_all_or_nothing:
  assumes "system_reachable sys" and "delete_started sys snapshot_id"
  shows "\<not> finalized sys snapshot_id
         \<or> restorable
               (system_store (system_common sys))
               (safe_generation (system_sip sys))
               snapshot_id"
  using created_snapshot_restorable[OF assms(1)] by blast

text \<open>
  A snapshot leaves the data at the safe generation only through a delete that has started on it
  and that holds the write slot: the data after the step is @{const remove_snapshots} of the data
  the delete read (the published data is the one the delete built, DC-G5), and the snapshot is one of
  its targets.
\<close>

theorem snapshot_leaves_only_by_delete:
  assumes "system_reachable sys" and "system_reachable sys'" and "system_step participants sys sys'"
    and "finalized sys snapshot_id" and "\<not> finalized sys' snapshot_id"
  shows "delete_started sys snapshot_id
         \<and> ((\<exists>run rewrite_map new_data data.
              system_delete sys = Some (Delete_Snapshots_Contract.Await_publication
                                            run
                                            rewrite_map
                                            new_data)
              \<and> snapshot_id \<in> run_targets run
              \<and> repository_data_at (system_store (system_common sys)) (safe_generation (system_sip sys)) = Some data
              \<and> data = run_old run
              \<and> repository_data_at (system_store (system_common sys')) (safe_generation (system_sip sys'))
                  = Some (remove_snapshots (run_targets run) (rewrite_updates rewrite_map) data))
            \<or> (\<exists>(run :: delete_run) rewrite_map new_data data. new_data \<in> system_unresolved sys
                                                               \<and> snapshot_id \<notin> snapshots new_data
                                                               \<and> repository_data_at (system_store (system_common sys)) (safe_generation (system_sip sys)) = Some data
                                                               \<and> data = run_old run
                                                               \<and> new_data = remove_snapshots
                                                                                (run_targets run)
                                                                                (rewrite_updates rewrite_map)
                                                                                data
                                                               \<and> repository_data_at (system_store (system_common sys')) (safe_generation (system_sip sys'))
                                                                   = Some new_data))"
proof -
  from assms(4) obtain data where at: "repository_data_at (system_store (system_common sys))
                                          (safe_generation (system_sip sys)) = Some data"
    and member: "snapshot_id \<in> snapshots data" by (auto simp: finalized_def)
  from system_guarantee_and_live_set[OF assms(1)] have live: "live_set sys" by blast
  from safe_data_step[OF assms(1,2,3) at] show ?thesis
  proof (elim disjE)
    assume "repository_data_at (system_store (system_common sys')) (safe_generation (system_sip sys')) = Some data"
    with member assms(5) show ?thesis by (auto simp: finalized_def)
  next
    assume "\<exists>snapshot_id expected new_data metas entry.
               system_finalize sys = Some (Finalizer_Contract.Await_publication
                                               snapshot_id
                                               expected
                                               data
                                               new_data)
               \<and> new_data = finalize_add_snapshot snapshot_id (entry_shard_results entry) metas data
               \<and> repository_data_at (system_store (system_common sys')) (safe_generation (system_sip sys')) = Some new_data"
    then obtain other expected new_data metas entry where
      "new_data = finalize_add_snapshot other (entry_shard_results entry) metas data"
      "repository_data_at (system_store (system_common sys')) (safe_generation (system_sip sys')) = Some new_data" by blast
    with member assms(5) show ?thesis by (auto simp: finalized_def finalize_add_snapshot_def add_snapshot_def)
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
      and old: "data = run_old run"
      and built: "new_data = remove_snapshots (run_targets run) (rewrite_updates rewrite_map) data"
      and at': "repository_data_at (system_store (system_common sys')) (safe_generation (system_sip sys')) = Some new_data"
      by blast
    from member built at' assms(5) have target: "snapshot_id \<in> run_targets run"
      by (auto simp: finalized_def)
    from live have "link_delete_targets sys"
      by (simp add: live_set_def live_set_held_def live_set_base_def container_links_def)
    with pos obtain deletion where "deletion \<in> set (deletions (system_sip sys))"
      "deletion_state deletion = Delete_started" "run_targets run \<subseteq> deletion_snapshots deletion"
      by (auto simp: link_delete_targets_def)
    with target have "delete_started sys snapshot_id" by (auto simp: delete_started_def)
    with pos target at old built at' show ?thesis by blast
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
    from member assms(5) at' have gone: "snapshot_id \<notin> snapshots new_data" by (auto simp: finalized_def)
    from gone member_new have started: "delete_started sys snapshot_id" by (auto simp: delete_started_def)
    from shape show ?thesis
    proof
      assume "\<exists>other results metas. new_data = finalize_add_snapshot other results metas data"
      then obtain other results metas where built: "new_data
                                                    = finalize_add_snapshot other results metas data"
        by blast
      from gone member built show ?thesis
        by (cases "other \<in> snapshots data") (auto simp: finalize_add_snapshot_def add_snapshot_def)
    next
      assume "\<exists>(run :: delete_run) rewrite_map. data = run_old run
                                                \<and> new_data = remove_snapshots
                                                                 (run_targets run)
                                                                 (rewrite_updates rewrite_map)
                                                                 data"
      then obtain run rewrite_map where old: "data = run_old (run :: delete_run)"
        and built: "new_data = remove_snapshots (run_targets run) (rewrite_updates rewrite_map) data" by blast
      from started member_new gone at at' old built
      show ?thesis by blast
    qed
  qed
qed

text \<open>
  No other snapshot is affected: a snapshot that is finalized and is not a target of the delete
  that holds the write slot is finalized after the step, and is restorable before and after. So the
  commit of a delete changes the restorable status of no snapshot it did not name.
\<close>

theorem delete_leaves_others:
  assumes "system_reachable sys" and "system_reachable sys'" and "system_step participants sys sys'"
    and "finalized sys snapshot_id"
    and "\<And>run rewrite_map new_data.
           system_delete sys = Some (Delete_Snapshots_Contract.Await_publication
                                         run
                                         rewrite_map
                                         new_data)
           \<Longrightarrow> snapshot_id \<notin> run_targets run"
    and "\<And>repository_data. repository_data \<in> system_unresolved sys \<Longrightarrow> snapshot_id \<in> snapshots repository_data"
  shows "finalized sys' snapshot_id"
    and "restorable
             (system_store (system_common sys'))
             (safe_generation (system_sip sys'))
             snapshot_id"
proof -
  have "finalized sys' snapshot_id"
  proof (rule ccontr)
    assume "\<not> finalized sys' snapshot_id"
    from snapshot_leaves_only_by_delete[OF assms(1,2,3,4) this]
    show False
    proof (elim conjE disjE exE)
      fix run rewrite_map new_data data
      assume "system_delete sys = Some (Delete_Snapshots_Contract.Await_publication
                                            run
                                            rewrite_map
                                            new_data)"
        "snapshot_id \<in> run_targets run"
      with assms(5) show False by blast
    next
      fix run :: delete_run and rewrite_map new_data data
      assume "new_data \<in> system_unresolved sys" "snapshot_id \<notin> snapshots new_data"
      with assms(6) show False by blast
    qed
  qed
  then show "finalized sys' snapshot_id" .
  from created_snapshot_restorable[OF assms(2) \<open>finalized sys' snapshot_id\<close>]
  show "restorable
            (system_store (system_common sys'))
            (safe_generation (system_sip sys'))
            snapshot_id" .
qed

subsection \<open>The data published is the data read, less the targets\<close>

text \<open>
  The delete's all or nothing at the root: the generation a delete writes (the data of its root
  write in flight) is @{const remove_snapshots} of the data the delete read, the data at the safe
  generation, for exactly the snapshots the master asked to delete.
\<close>

theorem delete_publishes_removed_data:
  assumes "system_reachable sys"
    and "system_delete sys = Some (Delete_Snapshots_Contract.Await_publication
                                       run
                                       rewrite_map
                                       new_data)"
  shows "new_data = remove_snapshots (run_targets run) (rewrite_updates rewrite_map) (run_old run)"
    and "\<not> root_failing_operation (root_operation (system_root sys))
         \<Longrightarrow> repository_data_at (system_store (system_common sys)) (safe_generation (system_sip sys))
              = Some (run_old run)"
    and "\<not> root_failing_operation (root_operation (system_root sys))
         \<Longrightarrow> snapshots new_data = snapshots (run_old run) - run_targets run"
proof -
  from system_guarantee_and_live_set[OF assms(1)] have guarantee: "system_guarantee sys" and live: "live_set sys" by blast+
  from guarantee have "delete_guarantee (system_delete sys) (delete_view (system_common sys))"
    by (simp add: system_guarantee_def)
  from delete_guarantee_position[OF this assms(2)]
  show built: "new_data
               = remove_snapshots (run_targets run) (rewrite_updates rewrite_map) (run_old run)"
    by (auto simp only: delete_position_ok.simps delete_view_def delete_shared.simps)
  from live have register: "link_register_safe sys" and old: "link_old_data sys"
    by (simp_all add: live_set_def live_set_held_def live_set_base_def container_links_def)
  assume settled: "\<not> root_failing_operation (root_operation (system_root sys))"
  from link_old_data_awaiting[OF old settled, unfolded old_data_awaiting_def] assms(2)
  have "register_data sys = Some (run_old run)" by auto
  with register show "repository_data_at (system_store (system_common sys)) (safe_generation (system_sip sys)) = Some (run_old run)"
    by (simp add: register_data_def link_register_safe_def)
  from built show "snapshots new_data = snapshots (run_old run) - run_targets run" by simp
qed

subsection \<open>Shared blobs are protected\<close>

text \<open>
  A removal step removes only blobs outside the protected set (DC-G2), a union of the footprints of
  the components and of the blobs of the published snapshot statuses.
\<close>

theorem removal_removes_only_unprotected:
  assumes "system_reachable sys" and "system_step participants sys sys'"
    and "system_store (system_common sys) blob_name \<noteq> None"
    and "system_store (system_common sys') blob_name = None"
  shows "Removal_component \<in> participants \<and> blob_name \<notin> system_protected (removal_shared_of sys)"
proof -
  from system_guarantee_and_live_set[OF assms(1)] have guarantee: "system_guarantee sys" by blast
  from system_step_store(1)[OF guarantee assms(2)] assms(3,4)
  show ?thesis by auto
qed

text \<open>
  The protected set contains every blob reachable from the data at the safe generation (the data
  every snapshot, restore and delete reads) and every blob reachable from the data of the root
  write in flight (which becomes the safe data at the commit).
\<close>

theorem protected_set_covers_safe_data:
  assumes "system_reachable sys"
    and "repository_data_at (system_store (system_common sys)) (safe_generation (system_sip sys)) = Some data"
  shows "reachable_blobs (system_store (system_common sys)) data \<subseteq> system_protected (removal_shared_of sys)"
proof -
  from system_guarantee_and_live_set[OF assms(1)] have live: "live_set sys" by blast
  then have register: "link_register_safe sys"
    by (simp add: live_set_def live_set_held_def live_set_base_def container_links_def)
  with assms(2) have "repository_data_at (system_store (system_common sys)) (generation (system_metadata (system_common sys))) = Some data"
    by (simp add: link_register_safe_def)
  then show ?thesis
    by (auto simp: system_protected_def root_protects_def safe_generation_blobs_def root_footprint_state_def
        removal_shared_of_def protection_view_of_def)
qed

theorem protected_set_covers_root_write:
  assumes "system_reachable sys"
    and "root_operation (system_root sys) = Some operation" and "root_write_data operation = Some data"
  shows "reachable_blobs (system_store (system_common sys)) data \<subseteq> system_protected (removal_shared_of sys)"
  using assms(2,3)
  by (auto simp: system_protected_def root_protects_def root_write_references_def root_footprint_state_def
      removal_shared_of_def protection_view_of_def)

text \<open>
  A removal never removes a blob that the data at the safe generation reaches, so no snapshot in
  that data loses a blob (and so does not stop being restorable) through a removal.
\<close>

theorem removal_keeps_safe_data_blobs:
  assumes "system_reachable sys" and "system_step participants sys sys'"
    and "repository_data_at (system_store (system_common sys)) (safe_generation (system_sip sys)) = Some data"
    and "blob_name \<in> reachable_blobs (system_store (system_common sys)) data"
  shows "system_store (system_common sys') blob_name = system_store (system_common sys) blob_name"
proof -
  from system_guarantee_and_live_set[OF assms(1)] have guarantee: "system_guarantee sys" by blast
  from protected_set_covers_safe_data[OF assms(1,3)] assms(4)
  have protected: "blob_name \<in> system_protected (removal_shared_of sys)" by blast
  from repository_never_corrupted[OF assms(1)] assms(3) assms(4)
  have present: "system_store (system_common sys) blob_name \<noteq> None"
    by (auto simp: intact_def present_blobs_def)
  from system_step_store(1)[OF guarantee assms(2)] present protected
  show ?thesis by auto
qed

end
